//! A validator, a miner, and hosts that keep only their seeds. Notes are delivered through a common mailbox.
use ledger::backend::Backend;
use ledger::bundle::*;
use ledger::device::*;
use ledger::net::Net;
use ledger::node::*;
use ledger::pool::{self, PoolBlock, Section};
use ledger::signer::Signature;
use ledger::synthetic::*;
use ledger::tower::{self, Claim};
use ledger::vars::Witnessed;
use ledger::wallet::*;
use ledger::word::*;

pub const ISSUANCE: u64 = 1_000_000;
pub const FEEMAX: u64 = 1_000;

/// A plan with its approval.
#[derive(Clone)]
pub struct Approved {
    pub plan: Plan,
    pub account: Account,
    pub rows: Vec<ledger::history::Row>,
    pub signatures: Vec<Signature>,
    pub section: Option<pool::Signed>,
}

/// A version in the mempool.
#[derive(Clone)]
pub struct Pending {
    pub body: Body,
    pub anchor: W,
    pub proofs: Vec<Vec<u8>>,
    pub section: Option<pool::Signed>,
    pub reads: usize,
    made: Vec<Note>,
}

pub struct World<'a> {
    pub net: &'a Net,
    pub node: Node,
    pub backend: &'a dyn Backend,
    pub mailbox: Vec<Note>,
    pub coins: Coins,
    /// The last blocks, for reorganizations.
    pub recent: Vec<Taken>,
    pub issued: u64,
    pub last_proof: usize,
    /// Plan takes every input as unspent.
    pub forgetful: bool,
}

pub type Wire = (Header, Vec<u8>, Vec<u8>);

impl World<'_> {
    pub fn height(&self) -> u64 {
        self.node.chain.len()
    }

    pub fn offer(&mut self, x: &Wire) -> Result<(), Refusal> {
        let (net, backend) = (self.net, self.backend);
        let check = |c: &Claim, e: &[u8]| tower::check(net, c, e, |l, t, p| backend.verify(l, t, p));
        let taken = self.node.accept(net, &x.0, &x.1, &x.2, &check)?;
        self.recent.push(taken);
        Ok(())
    }

    /// Empty blocks up to height h.
    pub fn wait(&mut self, h: u64) {
        while self.height() < h {
            let x = self.node.assemble(self.net, vec![], PoolBlock::default());
            self.offer(&x).unwrap();
            if self.recent.len() > 20_000 {
                self.recent.drain(..10_000);
            }
        }
    }

    /// Waits for this offset in the next epoch.
    pub fn next_epoch(&mut self, offset: u64) {
        self.wait((self.height() / self.net.epoch_len() + 1) * self.net.epoch_len() + offset);
    }

    /// A block of other people's payments, whose proofs are taken as passed and which no wallet files.
    pub fn filler(&mut self, actions: u64) {
        let stamps = filler(self.net, &mut self.coins, &self.node.chain, actions);
        let tied = vec![None; stamps.iter().map(|s| s.bodies.len()).sum()];
        let x = self.node.assemble(self.net, stamps, PoolBlock { tied, ..PoolBlock::default() });
        self.node.chain.index = false;
        self.node.accept(self.net, &x.0, &x.1, &x.2, &|_, _| true).unwrap();
        self.node.chain.index = true;
        self.recent.clear();
    }

    pub fn undo(&mut self, blocks: usize) {
        for _ in 0..blocks {
            self.node.undo(self.net, self.recent.pop().unwrap());
        }
    }

    /// A block whose coinbase pays a coin to `key` and mints notes to address 0 of `to`. Returns the coin.
    pub fn coinbase(&mut self, key: W, coin: u64, to: &Owner, mints: &[u64]) -> (W, u64) {
        let pk = to.account.address(self.net, 0).pk(self.net);
        let rcms: Vec<W> = mints.iter().map(|_| self.coins.word()).collect();
        let minted = mints.iter().zip(&rcms).map(|(v, rcm)| (self.net.kappa(*rcm, pk), *v)).collect();
        let section = Section { inputs: vec![], coins: vec![(key, coin)], mints: minted, height: self.height() };
        let digest = section.digest(self.net);
        for (m, rcm) in section.minted(self.net, digest).iter().zip(rcms) {
            self.mailbox.push(Note { pk, psi: Mint::psi(self.net, m.id), rcm, v: m.v });
        }
        let x = self.node.assemble(self.net, vec![], PoolBlock { free: vec![pool::Signed { section, signatures: vec![] }], ..PoolBlock::default() });
        self.offer(&x).unwrap();
        self.issued += coin + mints.iter().sum::<u64>();
        (Section::output_id(self.net, digest, 0), coin)
    }

    /// The notes that an account can spend, found by Accept among all delivered notes.
    pub fn notes(&self, o: &Owner) -> Vec<(u64, Note)> {
        let credit = |n: &Note| (0..2).find(|j| accept(self.net, &self.node.chain, &o.account.address(self.net, *j), n).is_ok()).map(|j| (j, *n));
        self.mailbox.iter().filter_map(credit).filter(|y| y.1.v > 0).collect()
    }

    /// Spends `inputs`, pays `v` to `to`, and returns the rest to address 1.
    pub fn payment(&mut self, from: &Owner, inputs: &[(u64, Note)], to: &Owner, v: u64) -> Payment {
        let own = from.account.address(self.net, 1).pk(self.net);
        let rest = inputs.iter().map(|y| y.1.v).sum::<u64>() - v - FEEMAX;
        let outputs = vec![(to.account.address(self.net, 0).pk(self.net), v, self.coins.word()), (own, rest, self.coins.word())];
        Payment { inputs: inputs.to_vec(), outputs, feemax: FEEMAX, change_pk: own, ..Payment::default() }
    }

    /// Plan, and the approval of the devices at these seats.
    pub fn approve(&mut self, o: &Owner, q: &Payment, section: Option<Section>, seats: &[usize]) -> Option<Approved> {
        let (net, chain) = (self.net, &self.node.chain);
        let plan = plan(net, &o.account, &|mk| self.forgetful || chain.unspent(net, mk), net.ep(chain.len()), q, self.coins.word(), &one_time_avk(net))?;
        let funds = section.as_ref().filter(|x| !x.inputs.is_empty()).map(|_| 0);
        let press = |i: &usize| {
            let (card, tag) = &o.cards[*i];
            Device::new(net, &o.seeds[*i]).press(&empty_protocol(net), card, *tag, funds, &plan.request, section.as_ref(), |_| true).ok()?
        };
        let replies: Vec<Reply> = seats.iter().map(press).collect::<Option<_>>()?;
        let section = section.map(|x| pool::Signed { section: x, signatures: replies[0].transparent.iter().cloned().collect() });
        let (rows, mut signatures) = if plan.request.one_time.is_some() {
            let (key, quorum) = one_time_account(net, plan.one_time_seed);
            (quorum.rows(net, &[0]), vec![key.sign(&plan.request.msg(net))?])
        } else {
            (o.quorum.rows(net, seats), replies.into_iter().map(|r| r.signature).collect::<Option<Vec<_>>>()?)
        };
        signatures.resize(net.p.r, signatures.last()?.clone());
        Some(Approved { plan, account: o.account, rows, signatures, section })
    }

    pub fn version(&self, a: &Approved, anchor: u64, fee: u64) -> Option<Version> {
        let chain = &self.node.chain;
        a.plan.version(self.net, &a.account, chain.anchor(anchor)?, &FromArchive(self.net, chain, anchor), &a.rows, fee)
    }

    /// Runs the provers on these witnesses, true or not.
    pub fn prove(&self, a: &Approved, v: &Version, groups: &[Witnessed]) -> Option<Pending> {
        let made = a.plan.outputs().into_iter().chain(a.plan.change(self.net, v.body.fee)).collect();
        let reads = groups.iter().map(|y| y.v.1.history.reads.len()).sum();
        Some(Pending { body: v.body.clone(), anchor: v.anchor.word, proofs: self.backend.prove_wallet(groups)?, section: a.section.clone(), reads, made })
    }

    /// Prove at the anchor `depth` blocks below the tip.
    pub fn release(&self, a: &Approved, depth: u64, fee: u64) -> Option<Pending> {
        let v = self.version(a, self.height() - depth, fee)?;
        self.prove(a, &v, &v.witnessed(self.net, &a.signatures))
    }

    /// The check of the wallet proofs on arrival.
    pub fn admits(&self, p: &Pending) -> bool {
        let txid = p.body.head.txid(self.net);
        let group = |(j, x): (usize, &Vec<u8>)| {
            self.backend.admit([p.body.v_pub(self.net, p.anchor, j).item(self.net), p.body.head.s_pub(txid, j).item(self.net)], x)
        };
        p.proofs.iter().enumerate().all(group)
    }

    /// The block of these versions under one stamp at the tip's anchor. A miner that cannot prove it sends a string of zeros.
    pub fn block(&mut self, l: &[&Pending]) -> Wire {
        let net = self.net;
        let mut l = l.to_vec();
        l.sort_by(|a, b| cmp(&a.body.head.txid(net), &b.body.head.txid(net)));
        let mut stamp = Stamp { bodies: l.iter().map(|p| p.body.clone()).collect(), anchors: vec![self.height(); l.len()], evidence: vec![1] };
        let claim = Claim::new(net, &self.node.chain.state, &stamp).unwrap();
        let place = |p: &&Pending| claim.table.iter().position(|a| *a == p.anchor).unwrap_or(0) as u64;
        let index: Vec<u64> = l.iter().flat_map(|p| vec![place(p); p.proofs.len()]).collect();
        let proofs: Vec<&[u8]> = l.iter().flat_map(|p| p.proofs.iter().map(|x| &x[..])).collect();
        stamp.evidence.extend(self.backend.prove_block(&claim, &index, &proofs).unwrap_or(vec![0; 64]));
        self.last_proof = stamp.evidence.len();
        let tied = l.iter().map(|p| p.section.clone()).collect();
        self.node.assemble(net, vec![stamp], PoolBlock { tied, ..PoolBlock::default() })
    }

    pub fn mine(&mut self, l: &[&Pending]) -> Result<(), Refusal> {
        let x = self.block(l);
        self.offer(&x)?;
        for n in l.iter().flat_map(|p| &p.made) {
            if !self.mailbox.contains(n) {
                self.mailbox.push(*n);
            }
        }
        Ok(())
    }
}
