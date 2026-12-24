//! A test chain: a validator, an archive, a miner and other parties, and an audit of what was mined.
//! All keys, salts and blinding words come from small fixed seeds.
use crate::archive::{Archive, Target};
use crate::check::{Checked, Refusal};
use crate::coin::{output_id, CoinKey, Policy, Scheme};
use crate::notes::{self, FeeNote, Note};
use crate::params::{epoch, Branch, Params, HOLD};
use crate::proof::{ProofCheck, Prover};
use crate::tx::*;
use crate::validator::{Accepted, Replay, Validator};
use crate::wallet::*;
use crate::word::{distinct, int, to_bytes, Word, ELAST};
use prime_rows::circuits::Key;
use prime_rows::gadgets::Rng;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub const SUBSIDY: u64 = 1_000_000;
pub const NETWORK: u32 = 1;
/// Seconds between blocks.
pub const SPACING: u32 = 75;
pub const START: u32 = 1_800_000_000;
/// The refusal of a payment for which the steps do not run.
pub const UNPROVABLE: Refusal = Refusal("no proof");

/// The first branch: SLH-DSA-SHA2-128f for coins (T1a).
pub fn first_branch(proof_key: Word) -> Branch {
    Branch { from: 0, id: 1, format: 1, hold: HOLD, schemes: vec![Scheme::SlhDsa128f], proof_key }
}

pub fn params(branches: Vec<Branch>) -> Checked<Params> {
    Params::new(NETWORK, |_| SUBSIDY, branches)
}

pub fn coin_key(scheme: Scheme, seed: u64) -> CoinKey {
    let mut r = Rng::new(seed);
    CoinKey::new(scheme, [to_bytes(&r.dg()), to_bytes(&r.dg())].concat()[..48].try_into().unwrap())
}

/// An account, a coin key and an address for it.
#[derive(Clone)]
pub struct Party {
    signer: Arc<Key>,
    pub account: Account,
    vr: Word,
    pub coin_key: CoinKey,
    pub address: Address,
}

impl Party {
    pub fn new(seed: u64) -> Party {
        let mut r = Rng::new(seed);
        let signer = Arc::new(Key::new(&r.dg()));
        let vr = r.dg();
        let account = Account::new(signer.ak, r.dg(), notes::hv(&vr));
        let coin_key = coin_key(Scheme::SlhDsa128f, r.dg()[0]);
        let address = Address { policy: Policy::single(&coin_key), salt: r.dg(), uw: r.dg() };
        Party { signer, account, vr, coin_key, address }
    }

    /// `(beta, nk, pk)` of the shielded address `index`.
    pub fn shielded(&self, index: u64) -> (Word, Word, Word) {
        let (beta, nk) = notes::address_secrets(&self.vr, &int(index));
        (beta, nk, notes::pk(&notes::ak(&self.account.avk(), &beta), &nk))
    }

    pub fn approve(&self, laid: &Laid) -> Vec<u64> {
        self.signer.sign(&laid.message())
    }

    /// A note at the party's first address, published in epoch `e`.
    pub fn own(&self, note: Note, e: u64) -> Owned {
        let (beta, nk, pk) = self.shielded(0);
        assert_eq!(pk, note.pk);
        Owned { note, beta, nk, epoch: e }
    }

    pub fn output(&self, value: u64) -> Output {
        Output { owner: self.address.owner(), value }
    }

    /// Signs every input as a coin of the party's address.
    pub fn sign(&self, mut tx: Tx) -> Tx {
        for i in 0..tx.inputs.len() {
            sign_input(&mut tx, i, &[(0, &self.coin_key)]);
        }
        tx
    }
}

/// An approved payment.
#[derive(Clone)]
pub struct Approved {
    pub laid: Laid,
    pub signature: Vec<u64>,
}

#[derive(Clone)]
pub struct Sim<R> {
    pub chain: Validator<R>,
    pub archive: Archive,
    pub blocks: Vec<Arc<Block>>,
    /// The last block that the validator refused.
    pub refused: Option<Block>,
    pub miner: Party,
    seed: u64,
    next_coin: u32,
    /// The commitment that each planned spend consumes, by its `rk`, and the values of planned notes.
    spends: HashMap<Word, Word>,
    values: HashMap<Word, u64>,
}

impl<R: Prover + ProofCheck + Clone> Sim<R> {
    pub fn new(params: Params, prover: R, prune: bool) -> Sim<R> {
        Sim {
            chain: Validator::genesis(params, prover, prune),
            archive: Archive::default(),
            blocks: vec![],
            refused: None,
            miner: Party::new(1),
            seed: 1000,
            next_coin: 0,
            spends: HashMap::new(),
            values: HashMap::new(),
        }
    }

    pub fn word(&mut self) -> Word {
        self.seed += 1;
        Rng::new(self.seed).dg()
    }

    pub fn height(&self) -> u32 {
        self.chain.height()
    }

    pub fn epoch(&self) -> u64 {
        epoch(self.height())
    }

    /// The next block: a coinbase for the miner, and the transactions.
    pub fn block(&mut self, txs: Vec<Tx>) -> Block {
        let coinbase = self.chain.coinbase(self.miner.address.owner(), &txs);
        self.raw_block(&[vec![coinbase], txs].concat())
    }

    /// The next block, with exactly these transactions.
    pub fn raw_block(&mut self, txs: &[Tx]) -> Block {
        self.chain.assemble(txs, START + SPACING * self.height())
    }

    /// Offers a block. `edit` may change what the archive records of it.
    pub fn offer_with(&mut self, block: Block, edit: impl FnOnce(&mut Accepted)) -> Checked<()> {
        let mut accepted = self.chain.connect(&block).inspect_err(|_| self.refused = Some(block.clone()))?;
        edit(&mut accepted);
        self.archive.add(block.header, accepted);
        self.blocks.push(Arc::new(block));
        Ok(())
    }

    pub fn offer(&mut self, block: Block) -> Checked<()> {
        self.offer_with(block, |_| ())
    }

    pub fn mine(&mut self, txs: Vec<Tx>) -> Checked<()> {
        let block = self.block(txs);
        self.offer(block)
    }

    /// Mines empty blocks up to the height.
    pub fn skip_to(&mut self, height: u32) {
        while self.height() < height {
            self.mine(vec![]).unwrap();
        }
    }

    /// Undoes blocks.
    pub fn undo(&mut self, n: u32) -> Checked<()> {
        self.chain.reorganize(n, &[])?;
        self.archive.truncate(self.height());
        self.blocks.truncate(self.height() as usize);
        Ok(())
    }

    /// The miner's coin from the block at this height, as an unsigned input.
    pub fn coinbase_coin(&self, height: u32) -> Input {
        let coinbase = &self.archive.blocks[height as usize].txs[0];
        self.miner.address.input(output_id(&coinbase.txid, 0), coinbase.tx.outputs[0].value)
    }

    /// The miner's oldest coin that no earlier call gave.
    pub fn coin(&mut self) -> Input {
        self.next_coin += 1;
        self.coinbase_coin(self.next_coin - 1)
    }

    /// A transaction with no bundle, before signing.
    pub fn clear(&self, inputs: Vec<Input>, outputs: Vec<Output>) -> Tx {
        Tx { inputs, outputs, ..self.chain.blank() }
    }

    /// A plan with a fee note of value `w`, all of it under the cap, and no last epoch. What is left over is `vBal`.
    pub fn plan(&mut self, payer: &Party, spends: &[Owned], outputs: &[(&Party, u64)], w: u64, clear: Tx) -> Plan {
        let mut actions = vec![];
        for owned in spends {
            actions.push(Action::Spend { owned: *owned, theta: self.word() });
        }
        for (payee, v) in outputs {
            let note = Note { pk: payee.shielded(0).2, v: *v, rcm: self.word(), ..Note::default() };
            actions.push(Action::Output { note, theta: self.word(), beta: self.word() });
        }
        let fee_note = FeeNote { pk: payer.shielded(0).2, rcm: self.word(), w, feemax: w, emax: ELAST };
        let spent: u64 = spends.iter().map(|o| o.note.v).sum();
        let vbal = spent as i64 - outputs.iter().map(|o| o.1 as i64).sum::<i64>() - w as i64;
        let (account, fee_beta) = (payer.account.clone(), self.word());
        Plan { account, actions, fee_note, fee_beta, vbal, memo: vec![], clear, descending: false }
    }

    /// The payer approves the plan, and the miner signs its transparent inputs.
    pub fn approve(&mut self, payer: &Party, plan: Plan) -> Approved {
        let mut laid = plan.lay();
        if !laid.tx.is_coinbase() {
            laid.tx = self.miner.sign(laid.tx);
        }
        for (a, rk) in laid.plan.actions.iter().zip(&laid.tx.body().unwrap().effects.rks) {
            if let Action::Spend { owned, .. } = a {
                self.spends.insert(*rk, owned.note.cm());
            }
        }
        self.values.extend(laid.outputs().iter().map(|n| (n.cm(), n.v)));
        Approved { signature: payer.approve(&laid), laid }
    }

    /// An approved payment with no transparent part.
    pub fn pay(&mut self, payer: &Party, spends: &[Owned], outputs: &[(&Party, u64)], w: u64) -> Approved {
        let plan = self.plan(payer, spends, outputs, w, self.chain.blank());
        self.approve(payer, plan)
    }

    /// An approved payment that shields the miner's next coin into notes for `payee`. The rest is the miner's fee.
    pub fn shield(&mut self, payee: &Party, values: &[u64]) -> Approved {
        let coin = self.coin();
        let outputs: Vec<_> = values.iter().map(|v| (payee, *v)).collect();
        let plan = self.plan(payee, &[], &outputs, 0, self.clear(vec![coin], vec![]));
        self.approve(payee, plan)
    }

    /// The newest anchor that the next block admits.
    pub fn tip(&self) -> Target {
        self.archive.tip(self.chain.branch().hold)
    }

    /// A released stamp for one version of the payment.
    pub fn prove(&mut self, p: &Approved, target: &Target, fee: u64) -> Checked<Stamped<R::Proof>> {
        let change = p.laid.plan.fee_note.change(fee, target.epoch, &p.laid.txid);
        self.values.insert(change.cm(), change.v);
        p.laid.prove(&self.chain.proofs, &self.archive, target, fee, &p.signature).ok_or(UNPROVABLE)
    }

    /// The stamp wrapped for a block.
    pub fn wrapped(&self, s: &Stamped<R::Proof>) -> Vec<Tx> {
        s.wrap(&self.chain.proofs).unwrap().transactions(&self.chain.proofs)
    }

    /// The version at the target, ready for a block.
    pub fn ready(&mut self, p: &Approved, target: &Target, fee: u64) -> Checked<Vec<Tx>> {
        let s = self.prove(p, target, fee)?;
        Ok(self.wrapped(&s))
    }

    /// Proves the payment at the tip with all of its fee note as the fee, and mines it.
    pub fn send(&mut self, p: &Approved) -> Checked<()> {
        let txs = self.ready(p, &self.tip(), p.laid.plan.fee_note.w)?;
        self.mine(txs)
    }

    pub fn merge(&self, target: &Target, stamps: &[Stamped<R::Proof>]) -> Checked<Stamped<R::Proof>> {
        Stamped::merge(&self.chain.proofs, target, stamps).ok_or(UNPROVABLE)
    }

    /// The coins and the pool counter after the first `height` blocks.
    pub fn replay(&self, height: u32) -> Checked<Replay> {
        let mut r = Replay::default();
        for b in &self.blocks[..height as usize] {
            r.add(b)?;
        }
        Ok(r)
    }

    /// The properties that the mined chain breaks: those of Theorem (ids and single spend), Lemma (supply) and P1.
    pub fn audit(&self) -> Vec<&'static str> {
        let txs = || self.archive.blocks.iter().flat_map(|b| &b.txs);
        let bodies = || txs().filter_map(|t| t.tx.body());
        let spent: Vec<Word> =
            bodies().flat_map(|b| &b.effects.rks).filter_map(|rk| self.spends.get(rk).copied()).collect();
        let published: HashSet<Word> = bodies().flat_map(Body::tachygrams).collect();
        let named = |t: &&crate::validator::Seen| t.tx.actions() + t.tx.inputs.len() + t.tx.outputs.len() > 0;
        let inputs: HashSet<Word> = txs().flat_map(|t| &t.tx.inputs).map(|i| i.id).collect();
        let coins = || self.archive.blocks.iter().flat_map(|b| b.txs.iter().flat_map(|t| t.coins(b.height)));
        let held: i128 = coins().filter(|c| !inputs.contains(&c.0)).map(|c| c.1.value as i128).sum();
        let pool: i128 = -bodies().map(Body::taken).sum::<i128>();
        let value = |cm: &Word| self.values.get(cm).map_or(0, |v| *v as i128);
        let notes: i128 = published.iter().filter(|cm| !spent.contains(cm)).map(value).sum();
        let issued: i128 = (0..self.height()).map(|h| (self.chain.params.subsidy)(h) as i128).sum();
        let tests = [
            ("id used twice", distinct(txs().flat_map(|t| &t.tx.inputs).map(|i| i.id))),
            ("note spent twice", distinct(&spent)),
            ("unmade note spent", spent.iter().all(|cm| published.contains(cm))),
            ("txid repeated", distinct(txs().filter(named).map(|t| t.txid))),
            ("id made twice", distinct(coins().map(|c| c.0))),
            ("word published twice", distinct(bodies().flat_map(Body::tachygrams))),
            ("supply above issuance", held + pool <= issued),
            ("notes above pool", notes <= pool),
        ];
        tests.into_iter().filter(|t| !t.1).map(|t| t.0).collect()
    }
}
