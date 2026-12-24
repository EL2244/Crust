//! A test chain: the ledger's validator, with a prover that tests a payment's witness against the steps S6 to S21
//! directly. Approvals may use any [`Scheme`].
use crate::memo::EPOCH;
use crate::scheme::Scheme;
use prime_ledger::check::{need, Checked, Refusal};
use prime_ledger::coin::Scheme as CoinScheme;
use prime_ledger::history::{epoch_tree, genesis_anchor, next_entry};
use prime_ledger::notes::{self, FeeNote, Kind, Link, Note};
use prime_ledger::params::{epoch, Branch, Params};
use prime_ledger::proof::{Form, ProofCheck, BLOCK_PROOF};
use prime_ledger::tx::{Header, StampPart, Tx};
use prime_ledger::validator::Validator;
use prime_ledger::word::{distinct, sorted, Word, ELAST, MAX, ZERO};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

#[derive(Clone, Debug)]
pub enum Act {
    Spend { note: Note, ak: Word, nk: Word, theta: Word },
    Output { note: Note, theta: Word, au: Word },
}

impl Act {
    /// The two arguments of `rk`.
    pub fn opening(&self) -> (Word, Word) {
        match self {
            Act::Spend { note, ak, theta, .. } => (note.spend_alpha(theta), *ak),
            Act::Output { note, theta, au } => (note.output_alpha(theta), *au),
        }
    }

    pub fn rk(&self) -> Word {
        let (alpha, au) = self.opening();
        notes::rk(&alpha, &au)
    }
}

/// An approved word, opened to its first argument and the `beta` under its approver.
#[derive(Clone, Debug)]
pub struct Approved {
    pub kind: Link,
    pub first: Word,
    pub beta: Word,
}

/// One account's approval.
#[derive(Clone, Debug)]
pub struct Group {
    pub alg: u8,
    pub t: u8,
    pub leaves: Vec<(Word, Word)>,
    pub hv: Word,
    pub links: Vec<Approved>,
    pub signatures: Vec<(u8, Vec<u8>)>,
}

#[derive(Clone, Debug)]
pub struct Witness {
    pub acts: Vec<Act>,
    pub fee_note: FeeNote,
    pub fee_au: Word,
    pub groups: Vec<Group>,
}

/// The statements that were proved.
#[derive(Clone, Default)]
pub struct Proved(Arc<Mutex<HashSet<(Word, Word)>>>);

impl ProofCheck for Proved {
    fn accepts(&self, _: &Word, _: Form, anchor: &Word, y: &Word, proof: &[u8]) -> bool {
        proof.len() == BLOCK_PROOF && self.0.lock().unwrap().contains(&(*anchor, *y))
    }
}

#[derive(Clone)]
pub struct Mined {
    pub tx: Tx,
    pub txid: Word,
    /// The epoch of the anchor of the stamp that covers the bundle.
    pub anchor_epoch: u64,
}

#[derive(Clone)]
pub struct Block {
    pub header: Header,
    pub txs: Vec<Mined>,
}

#[derive(Clone)]
pub struct Net {
    pub validator: Validator<Proved>,
    pub blocks: Vec<Arc<Block>>,
    schemes: Vec<Arc<dyn Scheme>>,
    /// The heights at which each tachygram was published.
    published: HashMap<Word, u32>,
}

pub const SUBSIDY: u64 = 100_000_000;

impl Net {
    /// Each branch is its first height, id, format and hold.
    pub fn new(network: u32, branches: &[(u32, u32, u32, u32)], schemes: Vec<Arc<dyn Scheme>>) -> Net {
        let branch = |&(from, id, format, hold): &(u32, u32, u32, u32)| Branch {
            from,
            id,
            format,
            hold,
            schemes: vec![CoinScheme::SlhDsa128f],
            proof_key: ZERO,
        };
        let params = Params::new(network, |_| SUBSIDY, branches.iter().map(branch).collect()).unwrap();
        Net {
            validator: Validator::genesis(params, Proved::default(), false),
            blocks: vec![],
            schemes,
            published: HashMap::new(),
        }
    }

    pub fn tip(&self) -> u32 {
        self.blocks.len() as u32 - 1
    }

    /// Mines a block whose coinbase pays `miner`.
    pub fn mine(&mut self, miner: &Word, txs: &[Tx]) -> Checked<()> {
        let all = [&[self.validator.coinbase(*miner, txs)], txs].concat();
        let block = self.validator.assemble(&all, self.blocks.len() as u32 * 75 + 1);
        let accepted = self.validator.connect(&block)?;
        let mut txs: Vec<Mined> =
            accepted.txs.into_iter().map(|t| Mined { tx: t.tx, txid: t.txid, anchor_epoch: 0 }).collect();
        for stamp in accepted.stamps {
            for i in stamp.txs {
                txs[i].anchor_epoch = stamp.epoch;
            }
            self.published.extend(stamp.words.into_iter().map(|w| (w, accepted.height)));
        }
        self.blocks.push(Arc::new(Block { header: block.header, txs }));
        Ok(())
    }

    /// Mines blocks that hold only a coinbase.
    pub fn wait(&mut self, blocks: u32) {
        for _ in 0..blocks {
            self.mine(&[1; 4], &[]).unwrap();
        }
    }

    /// Drops the last blocks.
    pub fn undo(&mut self, blocks: u32) {
        for _ in 0..blocks {
            self.validator.disconnect().unwrap();
            self.blocks.pop();
        }
        let next = self.blocks.len() as u32;
        self.published.retain(|_, h| *h < next);
    }

    pub fn hold(&self, height: u32) -> u32 {
        self.validator.params.branch(height).hold
    }

    /// The first anchor of epoch `e`, once the header that carries the last anchor before it exists.
    pub fn entry(&self, e: u64) -> Word {
        (0..e).fold(genesis_anchor(), |entry, i| {
            let end = ((i + 1) * EPOCH) as u32 - 1;
            let carrier = (end..).find(|h| h - self.hold(*h) == end).unwrap();
            let words = self.published.iter().filter(|(_, h)| epoch(**h) == i).map(|(w, _)| *w).collect();
            next_entry(&self.blocks[carrier as usize].header.anchor, i, &epoch_tree(words), &entry)
        })
    }

    pub fn find(&self, txid: &Word) -> Option<(u32, &Mined)> {
        let at = |(h, b): (usize, &'_ Arc<Block>)| b.txs.iter().position(|t| t.txid == *txid).map(|i| (h, i));
        self.blocks.iter().enumerate().rev().find_map(at).map(|(h, i)| (h as u32, &self.blocks[h].txs[i]))
    }

    fn check_group(&self, g: &Group, m: &Word) -> Checked<(Word, Vec<Word>)> {
        if g.leaves.len() > 16 {
            return Err(Refusal("S18.seats"));
        }
        let leaves: Vec<Word> = g.leaves.iter().map(|(key, uw)| notes::key_leaf(key, uw)).collect();
        let avk = notes::avk(g.alg, g.t as u64, &notes::seat_tree(&leaves)[4][0], &g.hv);
        let (mut c, mut words) = (notes::chain_start(), vec![]);
        for l in &g.links {
            let au = notes::ak(&avk, &l.beta);
            let word = if l.kind == Link::Rk { notes::rk(&l.first, &au) } else { notes::fcw(&l.first, &au) };
            c = notes::chain_step(&c, l.kind, &word);
            words.push(notes::approval_root(l.kind, &word, m));
        }
        let message = notes::message(m, &c, &avk);
        let scheme = self.schemes.iter().find(|s| s.alg() == g.alg);
        need("S18.count", 1 <= g.t && g.t <= 16 && g.signatures.len() == g.t as usize)?;
        need("S18.seats", g.signatures.windows(2).all(|s| s[0].0 < s[1].0))?;
        for (seat, signature) in &g.signatures {
            let key = g.leaves.get(*seat as usize);
            need("S18.signature", scheme.zip(key).is_some_and(|(s, key)| s.verify(&key.0, &message, signature)))?;
        }
        Ok((avk, words))
    }

    /// Proves the bundle at the anchor that the tip's header carries, with the given fee, and completes its body.
    pub fn prove(&self, tx: &Tx, w: &Witness, fee: u64) -> Checked<Tx> {
        let mut tx = tx.clone();
        let txid = tx.txid();
        let m = tx.sighash(&txid);
        let height = self.tip() - self.hold(self.tip());
        let (anchor, e) = (self.blocks[self.tip() as usize].header.anchor, epoch(height));
        let bundle = tx.bundle.as_mut().unwrap();
        let (mut roots, mut net) = (vec![], 0i128);
        bundle.body.pairs.clear();
        for act in &w.acts {
            let pair = match act {
                Act::Spend { note, ak, nk, .. } => {
                    let born = self.published.get(&note.cm()).filter(|h| **h <= height);
                    need("S8.published", born.is_some())?;
                    need("S13.key", note.pk == notes::pk(ak, nk) && note.v <= MAX)?;
                    let mk = note.mk(nk);
                    let spent = |i| self.published.get(&notes::nf(&mk, i)).is_some_and(|h| epoch(*h) == i);
                    need("S7.unspent", !(epoch(*born.unwrap())..e).any(spent))?;
                    net += note.v as i128;
                    [notes::nf(&mk, e), notes::nf(&mk, e + 1)]
                }
                Act::Output { note, .. } => {
                    need("S14.value", note.v <= MAX)?;
                    net -= note.v as i128;
                    [Note { psi: txid, ..*note }.cm(), note.pad(&act.rk())]
                }
            };
            roots.push(notes::action_root(&act.rk(), &txid, &pair));
            bundle.body.pairs.push(pair);
        }
        let (f, vbal) = (&w.fee_note, bundle.body.effects.vbal);
        need("S16.epoch", e <= f.emax && f.emax <= ELAST)?;
        need("S16.fee", fee <= f.feemax && f.feemax <= f.w && f.w <= MAX)?;
        need("S16.balance", net == vbal as i128 + f.w as i128)?;
        (bundle.body.fee, bundle.body.change) = (fee, f.change(fee, e, &txid).cm());
        roots.push(notes::fee_root(&f.fcw(&w.fee_au), fee, &bundle.body.change, vbal, e, &txid));
        let mut accounts = vec![];
        for g in &w.groups {
            let (avk, approvals) = self.check_group(g, &m)?;
            accounts.push(avk);
            roots.extend(approvals);
        }
        need("S20.once", distinct(accounts))?;
        let word = notes::bundle_word(&notes::name("S21.roots", Kind::Act, &sorted(roots))?);
        let ct = notes::name("C4.tachygrams", Kind::Tg, &sorted(bundle.body.tachygrams().collect()))?;
        self.validator.proofs.0.lock().unwrap().insert((anchor, notes::name("S21", Kind::Wd, &[word])?));
        bundle.stamp = Some(StampPart { anchor, ct, guests: vec![], proof: vec![0; BLOCK_PROOF] });
        Ok(tx)
    }
}
