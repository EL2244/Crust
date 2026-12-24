//! Attacks on the rules. Each runs on a copy of one staged chain. When a check refuses it, the check is deleted and
//! the attack runs again, until it is accepted. A control is accepted at once.
use crate::archive::{tachygram_name, Target};
use crate::check::{reached, without, Checked, Refusal};
use crate::coin::{coinbase_id, output_id, CoinKey, Policy, Scheme};
use crate::mempool::Mempool;
use crate::notes::{Note, ROOM};
use crate::params::*;
use crate::proof::{ProofCheck, Prover};
use crate::sim::*;
use crate::tx::*;
use crate::validator::{Replay, Seen, Validator};
use crate::wallet::*;
use crate::wire::{block_bytes, tx_bytes};
use crate::word::{int, sorted, Word, MAX, ZERO};
use std::collections::BTreeSet;

/// A proof system with both sides.
pub trait Proofs: Prover + ProofCheck + Clone {}
impl<R: Prover + ProofCheck + Clone> Proofs for R {}

type Stamp<R> = Stamped<<R as Prover>::Proof>;

/// The chain at block 20 of epoch 2. Alice holds notes of 100 from epoch 0, and Bob holds coins.
#[derive(Clone)]
pub struct World<R: Proofs> {
    s: Sim<R>,
    key: Word,
    alice: Party,
    bob: Party,
    thief: Party,
    /// The payment that shielded Alice's notes, in epoch 0.
    funding: Approved,
    notes: Vec<Owned>,
    /// `spent[e]` spent `notes[e]` in epoch `e`, and `last[e]` is the last anchor of that epoch so far.
    spent: Vec<Approved>,
    last: Vec<Target>,
    /// Two coins of Bob's, of 500 and 400.
    coins: [Input; 2],
    /// Coins of 100 under unusual policies, and keys for them.
    odd: Vec<Input>,
    keys: Vec<CoinKey>,
    /// Two payments of notes 3 and 4, a bundle with no action, and the first two merged, all at the tip.
    p: Stamp<R>,
    q: Stamp<R>,
    idle: Stamp<R>,
    both: Stamp<R>,
}

/// The clock at the tip: the time of the sixth block from the end.
const NOW: u32 = START + SPACING * (2 * E + 14);

/// The places in `odd`.
const NO_THRESHOLD: usize = 0;
const MANY_KEYS: usize = 1;
const TWO_OF_THREE: usize = 2;
const LATE: usize = 3;
const LATTICE: usize = 4;
const TWO_OF_ONE: usize = 5;
const SIXTEEN: usize = 6;
const UNVERIFIED: usize = 7;

impl<R: Proofs> World<R> {
    pub fn new(prover: R, key: Word) -> World<R> {
        let mut s = Sim::new(params(vec![first_branch(key)]).unwrap(), prover, true);
        let (alice, bob, thief) = (Party::new(2), Party::new(3), Party::new(4));
        s.skip_to(DEEP + 1);
        let funding = s.shield(&alice, &[100; 12]);
        s.send(&funding).unwrap();
        let notes: Vec<Owned> = funding.laid.outputs().into_iter().map(|n| alice.own(n, 0)).collect();

        let mut keys: Vec<CoinKey> = (0..17).map(|i| coin_key(Scheme::SlhDsa128f, 100 + i)).collect();
        keys.extend([Scheme::MlDsa44, Scheme::HashSigner].map(|scheme| coin_key(scheme, 100)));
        let policy = |t, n: usize, least_height| Policy {
            scheme: Scheme::SlhDsa128f,
            t,
            least_height,
            digests: keys[..n].iter().map(CoinKey::digest).collect(),
        };
        let policies = [
            policy(0, 1, 0),
            policy(1, 17, 0),
            policy(2, 3, 0),
            policy(1, 1, 2 * E + 21),
            Policy::single(&keys[17]),
            policy(2, 1, 0),
            policy(1, 16, 0),
            Policy::single(&keys[18]),
        ];
        let addresses = policies.map(|policy| Address { policy, salt: s.word(), uw: ZERO });
        let mut outputs = vec![bob.output(500), bob.output(400)];
        outputs.extend(addresses.iter().map(|a| Output { owner: a.owner(), value: 100 }));
        let coin = s.coin();
        let tx = s.miner.sign(s.clear(vec![coin], outputs));
        let id = |j| output_id(&tx.txid(), j);
        let coins = [bob.address.input(id(0), 500), bob.address.input(id(1), 400)];
        let odd = addresses.iter().enumerate().map(|(j, a)| a.input(id(2 + j), 100)).collect();
        s.mine(vec![tx]).unwrap();

        let (mut spent, mut last) = (vec![], vec![]);
        for e in 0..3 {
            s.skip_to(e * E + 12);
            let p = s.pay(&alice, &[notes[e as usize]], &[(&bob, 98)], 2);
            s.send(&p).unwrap();
            spent.push(p);
            last.push(s.tip());
        }
        s.skip_to(2 * E + 20);
        let tip = s.tip();
        let mut prove = |spends: &[Owned], outputs: &[(&Party, u64)], fee| {
            let p = s.pay(&alice, spends, outputs, fee);
            s.prove(&p, &tip, fee).unwrap()
        };
        let p = prove(&notes[3..4], &[(&bob, 50), (&alice, 48)], 2);
        let q = prove(&notes[4..5], &[(&bob, 50), (&alice, 48)], 2);
        let idle = prove(&[], &[], 0);
        let both = s.merge(&tip, &[p.clone(), q.clone()]).unwrap();
        World { s, key, alice, bob, thief, funding, notes, spent, last, coins, odd, keys, p, q, idle, both }
    }

    /// The staged chain.
    pub fn blocks(&self) -> Vec<Block> {
        self.s.blocks.iter().map(|b| (**b).clone()).collect()
    }

    fn mine(&mut self, stamps: &[&Stamp<R>]) -> Checked<()> {
        let txs = stamps.iter().flat_map(|x| self.s.wrapped(x)).collect();
        self.s.mine(txs)
    }

    /// Alice pays a note to the thief at the target.
    fn spend(&mut self, note: usize, target: &Target) -> Checked<Stamp<R>> {
        let p = self.s.pay(&self.alice, &[self.notes[note]], &[(&self.thief, 99)], 1);
        self.s.prove(&p, target, 1)
    }

    /// The payment `p` with an edit, under its proof and with the name of its tachygrams computed afresh.
    fn altered(&self, f: impl FnOnce(&mut Tx)) -> Vec<Tx> {
        let proof = self.s.wrapped(&self.p)[0].stamp().unwrap().proof.clone();
        let mut tx = self.p.txs[0].0.clone();
        f(&mut tx);
        carry(vec![tx], self.p.anchor, proof)
    }

    fn alter(&mut self, f: impl FnOnce(&mut Body)) -> Checked<()> {
        let txs = self.altered(|tx| f(body(tx)));
        self.s.mine(txs)
    }

    fn alter_tx(&mut self, f: impl FnOnce(&mut Tx)) -> Checked<()> {
        let txs = self.altered(f);
        self.s.mine(txs)
    }

    /// Mines stripped transactions under one stamp with no proof.
    fn unproved(&mut self, txs: Vec<Tx>) -> Checked<()> {
        self.s.mine(carry(txs, self.p.anchor, vec![]))
    }

    /// Mines a block whose bytes are edited after its header is made.
    fn bytes(&mut self, txs: Vec<Tx>, f: impl FnOnce(&mut Vec<u8>)) -> Checked<()> {
        let mut block = self.s.block(txs);
        f(&mut block.bytes);
        self.s.offer(block)
    }

    fn header(&mut self, f: impl FnOnce(&mut Header)) -> Checked<()> {
        let mut block = self.s.block(vec![]);
        f(&mut block.header);
        self.s.offer(block)
    }

    /// Mines a block of an edited coinbase alone.
    fn coinbase(&mut self, f: impl FnOnce(&mut Tx)) -> Checked<()> {
        let mut tx = self.s.chain.coinbase(self.s.miner.address.owner(), &[]);
        f(&mut tx);
        let block = self.s.raw_block(&[tx]);
        self.s.offer(block)
    }

    /// Bob's first coin paid to the thief, edited before Bob signs.
    fn clear(&self, value: u64, f: impl FnOnce(&mut Tx)) -> Tx {
        let mut tx = self.s.clear(vec![self.coins[0].clone()], vec![self.thief.output(value)]);
        f(&mut tx);
        self.bob.sign(tx)
    }

    fn mine_clear(&mut self, value: u64, f: impl FnOnce(&mut Tx)) -> Checked<()> {
        let tx = self.clear(value, f);
        self.s.mine(vec![tx])
    }

    /// The thief spends a coin of this id and amount as its own.
    fn take(&mut self, id: Word, amount: u64) -> Checked<()> {
        let tx = self.s.clear(vec![self.thief.address.input(id, amount)], vec![self.thief.output(amount)]);
        self.s.mine(vec![self.thief.sign(tx)])
    }

    /// Spends an unusual coin with keys at these seats.
    fn spend_odd(&mut self, coin: usize, seats: &[(u8, usize)]) -> Checked<()> {
        let mut tx = self.s.clear(vec![self.odd[coin].clone()], vec![self.thief.output(100)]);
        sign_input(&mut tx, 0, &seats.iter().map(|(seat, key)| (*seat, &self.keys[*key])).collect::<Vec<_>>());
        self.s.mine(vec![tx])
    }

    /// A note that no transaction made.
    fn phantom(&mut self, v: u64) -> Owned {
        let note = Note { pk: self.thief.shielded(0).2, v, rcm: self.s.word(), psi: self.s.word() };
        self.thief.own(note, self.s.epoch())
    }

    /// The thief's plan to unshield a note.
    fn cash(&mut self, note: Owned) -> Approved {
        let clear = self.s.clear(vec![], vec![self.thief.output(note.note.v)]);
        let plan = self.s.plan(&self.thief, &[note], &[], 0, clear);
        self.s.approve(&self.thief, plan)
    }

    /// Replaces the validator by one that joins at the height, and then reads the later blocks.
    fn rejoin(&mut self, height: u32, replay: Replay, edit: impl FnOnce(&mut Vec<Vec<Vec<Word>>>)) -> Checked<()> {
        let mut at = self.s.archive.checkpoint(height, HOLD);
        edit(&mut at.lists);
        let (params, proofs) = (self.s.chain.params.clone(), self.s.chain.proofs.clone());
        let mut node = Validator::join(params, proofs, at, replay)?;
        for b in &self.s.blocks[height as usize..] {
            node.connect(b)?;
        }
        self.s.chain = node;
        Ok(())
    }

    /// Joins ten blocks below the tip, with or without the coins.
    fn join_late(&mut self, coins: bool) -> Checked<()> {
        let height = self.s.height() - HOLD;
        let replay = self.s.replay(height)?;
        self.rejoin(height, Replay { coins: replay.coins.filter(|_| coins), ..replay }, |_| ())
    }

    /// Joins at block 20 of epoch 2 on edited lists.
    fn join_on(&mut self, edit: impl FnOnce(&mut Vec<Vec<Vec<Word>>>)) -> Checked<()> {
        self.s.skip_to(2 * E + 30);
        self.rejoin(2 * E + 20, self.s.replay(2 * E + 20)?, edit)
    }

    /// Joins ten blocks below the tip, on a replay in which one block is replaced.
    fn join_with(&mut self, at: u32, block: &Block) -> Checked<()> {
        let (mut replay, height) = (self.s.replay(at)?, self.s.height() - HOLD);
        replay.add(block)?;
        for b in &self.s.blocks[at as usize + 1..height as usize] {
            replay.add(b)?;
        }
        self.rejoin(height, replay, |_| ())
    }

    /// Mines `p` with its block proof edited.
    fn reproved(&mut self, f: impl FnOnce(&mut Vec<u8>)) -> Checked<()> {
        let mut txs = self.s.wrapped(&self.p);
        f(&mut stamp(&mut txs[0]).proof);
        self.s.mine(txs)
    }

    /// `p` and `idle` gathered, with no release.
    fn unmasked(&self) -> Checked<Stamp<R>> {
        Stamped::gather(&self.s.chain.proofs, &self.s.tip(), &[self.p.clone(), self.idle.clone()]).ok_or(UNPROVABLE)
    }

    /// Moves to a chain whose second branch starts now.
    fn upgrade(&mut self, f: impl FnOnce(&mut Branch)) -> Checked<()> {
        let mut next = Branch { from: self.s.height(), id: 2, ..first_branch(self.key) };
        f(&mut next);
        self.s.chain.params = params(vec![first_branch(self.key), next])?;
        Ok(())
    }

    /// Offers uploads to an empty mempool.
    fn pool(&mut self, uploads: &[Vec<Tx>]) -> Checked<Mempool> {
        let mut pool = Mempool::default();
        for txs in uploads {
            pool.admit(&mut self.s.chain, &block_bytes(txs))?;
        }
        Ok(pool)
    }

    fn upload(&self, s: &Stamp<R>) -> Vec<Tx> {
        s.transactions(&self.s.chain.proofs)
    }
}

/// The first transaction of a stamp, stripped.
fn first<P>(s: &Stamped<P>) -> Tx {
    s.txs[0].0.clone()
}

fn body(tx: &mut Tx) -> &mut Body {
    &mut tx.bundle.as_mut().unwrap().body
}

fn stamp(tx: &mut Tx) -> &mut StampPart {
    tx.bundle.as_mut().unwrap().stamp.as_mut().unwrap()
}

/// Fills a body with `n` made-up actions, numbered from `from`.
fn junk(b: &mut Body, from: u64, n: u64) {
    b.effects.rks = sorted((from..from + n).map(|i| [i, 1, 0, 0]).collect());
    b.pairs = (from..from + n).map(|i| [[i, 2, 0, 0], [i, 3, 0, 0]]).collect();
}

/// Bundles with made-up words, each under its own stamp with no proof.
fn junk_stamps<R: Proofs>(w: &World<R>, stamps: u64, actions: u64) -> Vec<Tx> {
    let one = |i: u64| {
        let mut tx = first(&w.idle);
        junk(body(&mut tx), i * actions, actions);
        body(&mut tx).change = [i, 4, 0, 0];
        body(&mut tx).fee = (actions > 0) as u64;
        body(&mut tx).effects.memo = i.to_le_bytes().to_vec();
        carry(vec![tx], w.p.anchor, vec![]).remove(0)
    };
    (0..stamps).map(one).collect()
}

pub struct Attack<R: Proofs> {
    pub name: &'static str,
    /// The checks that refuse it, in the order in which they do, and last any refusal that names no check.
    pub stops: &'static str,
    /// Whether the proof check is deleted from the start.
    pub unproved: bool,
    run: fn(&mut World<R>) -> Checked<()>,
}

/// What came of an attack.
pub struct Outcome {
    pub stops: Vec<&'static str>,
    /// The refusal that remains when it names no check.
    pub end: Checked<()>,
    /// The properties that the chain breaks once the attack is accepted.
    pub harm: Vec<&'static str>,
    pub reached: BTreeSet<&'static str>,
}

impl<R: Proofs> Attack<R> {
    /// The blocks that the attack offers while all checks hold, and the verdict. There are none if it changes the
    /// branch, or ends otherwise than on a block.
    pub fn blocks(&self, world: &World<R>) -> Option<(Vec<Block>, Checked<()>)> {
        let mut w = world.clone();
        let end = without(if self.unproved { &["C5.proof"] } else { &[] }, || (self.run)(&mut w));
        let mut blocks: Vec<Block> = w.s.blocks[world.s.blocks.len()..].iter().map(|b| (**b).clone()).collect();
        blocks.extend(w.s.refused.clone());
        let comparable = end.is_err() == w.s.refused.is_some() && w.s.chain.branch().id == 1 && !blocks.is_empty();
        comparable.then_some((blocks, end))
    }

    pub fn run(&self, world: &World<R>) -> Outcome {
        let (mut stops, mut all) = (vec![], BTreeSet::new());
        loop {
            let mut deleted = stops.clone();
            deleted.extend(self.unproved.then_some("C5.proof"));
            let mut w = world.clone();
            let (end, names) = reached(|| without(&deleted, || (self.run)(&mut w)));
            all.extend(&names);
            match end {
                Err(Refusal(name)) if names.contains(name) && !stops.contains(&name) => stops.push(name),
                Err(_) => return Outcome { stops, end, harm: vec![], reached: all },
                Ok(()) => return Outcome { stops, end, harm: w.s.audit(), reached: all },
            }
        }
    }
}

fn proved<R: Proofs>(name: &'static str, stops: &'static str, run: fn(&mut World<R>) -> Checked<()>) -> Attack<R> {
    Attack { name, stops, unproved: false, run }
}

fn unproved<R: Proofs>(name: &'static str, stops: &'static str, run: fn(&mut World<R>) -> Checked<()>) -> Attack<R> {
    Attack { name, stops, unproved: true, run }
}

/// Double spends, replays and made-up history.
fn notes<R: Proofs>() -> Vec<Attack<R>> {
    vec![
        proved("respend in the same epoch", "C6.current", |w| {
            let x = w.spend(2, &w.s.tip())?;
            w.mine(&[&x])
        }),
        proved("respend on last epoch's anchor", "C6.previous", |w| {
            let x = w.spend(1, &w.last[1].clone())?;
            w.mine(&[&x])
        }),
        proved("old note on last epoch's anchor", "", |w| {
            let x = w.spend(5, &w.last[1].clone())?;
            w.mine(&[&x])
        }),
        proved("respend past the window, at the tip", "no proof", |w| {
            let x = w.spend(0, &w.s.tip())?;
            w.mine(&[&x])
        }),
        proved("respend past the window, under another proof", "C5.proof", |w| {
            let p = w.s.pay(&w.alice, &[w.notes[0]], &[(&w.thief, 99)], 1);
            let pairs = p.laid.body(1, 2);
            w.alter(|b| *b = pairs)
        }),
        proved("anchor two epochs old", "C3.range", |w| {
            let x = w.spend(0, &w.last[0].clone())?;
            w.mine(&[&x])
        }),
        proved("replay of a payment on its old anchor", "C3.range", |w| {
            let target = w.s.archive.target(0, DEEP + 2);
            let txs = w.s.ready(&w.spent[0].clone(), &target, 2)?;
            w.s.mine(txs)
        }),
        proved("replay of a payment in its epoch", "C6.current", |w| {
            let txs = w.s.archive.blocks[2 * E as usize + 12].txs[1..].iter().map(|t| t.tx.clone()).collect();
            w.s.mine(txs)
        }),
        proved("one note in two slots", "body.distinct C4.tachygrams C6.current", |w| {
            let p = w.s.pay(&w.alice, &[w.notes[5]; 2], &[(&w.thief, 199)], 1);
            w.s.send(&p)
        }),
        proved("one note twice under a stamp", "C4.tachygrams C6.current", |w| {
            let x = w.spend(3, &w.s.tip())?;
            let x = w.s.merge(&w.s.tip(), &[w.p.clone(), x])?;
            w.mine(&[&x])
        }),
        proved("one note under two stamps", "C6.current", |w| {
            let x = w.spend(3, &w.s.tip())?;
            w.mine(&[&w.p.clone(), &x])
        }),
        proved("one note twice in a block, two epochs", "C6.current", |w| {
            let x = w.spend(3, &w.last[1].clone())?;
            w.mine(&[&w.p.clone(), &x])
        }),
        proved("a bundle as its own guest", "C2.txids C4.rk C4.fcw-fee C4.tachygrams C5.words C6.current", |w| {
            let x = w.s.merge(&w.s.tip(), &[w.p.clone(), w.p.clone()])?;
            w.mine(&[&x])
        }),
        proved("one txid at two anchor epochs in a block", "C2.txids", |w| {
            let p = w.s.pay(&w.alice, &[], &[], 0);
            let txs = [w.s.ready(&p, &w.last[1].clone(), 0)?, w.s.ready(&p, &w.s.tip(), 0)?].concat();
            w.s.mine(txs)
        }),
        proved("value-free bundle again, in a new epoch", "", |w| {
            let p = w.s.pay(&w.alice, &[], &[], 0);
            w.s.send(&p)?;
            w.s.skip_to(3 * E + HOLD);
            w.s.send(&p)
        }),
        proved("value-free bundle again, in its epoch", "C6.current", |w| {
            let p = w.s.pay(&w.alice, &[], &[], 0);
            w.s.send(&p)?;
            w.s.send(&p)
        }),
        proved("action with no input and nothing leaving, twice", "C1a.uses-up", |w| {
            let p = w.s.pay(&w.thief, &[], &[(&w.alice, 0)], 0);
            w.s.send(&p)?;
            w.s.skip_to(4 * E + HOLD);
            w.s.send(&p)
        }),
        proved("spend at fee 0", "C1a.uses-up", |w| {
            let p = w.s.pay(&w.alice, &[w.notes[5]], &[(&w.bob, 100)], 0);
            w.s.send(&p)
        }),
        proved("a funding mined again on its old input", "T5.held", |w| w.s.send(&w.funding.clone())),
        proved("the same, on a node that joined without the coins", "U3.coins", |w| {
            w.join_late(false)?;
            w.s.send(&w.funding.clone())
        }),
        proved("the same, and a spent note spent again from its second copy", "U3.coins", |w| {
            w.join_late(false)?;
            w.s.send(&w.funding.clone())?;
            w.notes[0].epoch = 2;
            let x = w.spend(0, &w.s.tip())?;
            w.mine(&[&x])
        }),
        proved("the same, on a node that replayed the coins", "T5.held", |w| {
            w.join_late(true)?;
            w.s.send(&w.funding.clone())
        }),
        proved("a funding mined again on the coinbase's kind of id", "T7.one T5.held", |w| {
            let clear = w.s.clear(vec![Input { id: int(9), record: None }], vec![]);
            let plan = w.s.plan(&w.thief, &[], &[(&w.alice, 0)], 0, clear);
            let p = w.s.approve(&w.thief, plan);
            w.s.send(&p)?;
            w.s.skip_to(4 * E + HOLD);
            w.s.send(&p)
        }),
        proved("made-up note on a made-up chain", "C3.known", |w| {
            let note = w.phantom(500);
            let mut fake = w.clone();
            without(&["C5.proof"], || fake.alter(|b| b.change = note.note.cm()))?;
            let p = w.cash(note);
            let x = fake.s.prove(&p, &fake.s.tip(), 0)?;
            w.mine(&[&x])
        }),
        proved("made-up note in a stamp's name", "C4.name", |w| {
            let note = w.phantom(500);
            let mut txs = w.s.wrapped(&w.p);
            let words = sorted(txs[0].body().unwrap().tachygrams().chain([note.note.cm()]).collect());
            stamp(&mut txs[0]).ct = tachygram_name(words.clone());
            let block = w.s.block(txs);
            w.s.offer_with(block, |b| b.stamps[0].words = words)?;
            let p = w.cash(note);
            w.s.send(&p)
        }),
        proved("made-up note", "no proof", |w| {
            let note = w.phantom(500);
            let p = w.cash(note);
            w.s.send(&p)
        }),
        proved("outputs above inputs", "no proof", |w| {
            let mut plan = w.s.plan(&w.alice, &[w.notes[5]], &[(&w.thief, 100)], 1, w.s.chain.blank());
            plan.vbal = 0;
            let p = w.s.approve(&w.alice, plan);
            w.s.send(&p)
        }),
        proved("another account's approval", "no proof", |w| {
            let mut p = w.s.pay(&w.alice, &[w.notes[5]], &[(&w.thief, 99)], 1);
            p.signature = w.thief.approve(&p.laid);
            w.s.send(&p)
        }),
        proved("anchor past the last epoch", "no proof", |w| {
            let mut plan = w.s.plan(&w.alice, &[w.notes[5]], &[(&w.bob, 99)], 1, w.s.chain.blank());
            plan.fee_note.emax = 1;
            let p = w.s.approve(&w.alice, plan);
            w.s.send(&p)
        }),
        proved("anchor inside a block", "C3.known", |w| {
            w.mine(&[&w.p.clone()])?;
            let cm = first(&w.p).body().unwrap().change;
            let target = Target::bare(2, w.s.archive.stamp_state(2, &cm));
            let p = w.s.pay(&w.alice, &[], &[], 0);
            let txs = w.s.ready(&p, &target, 0)?;
            w.s.mine(txs)
        }),
        proved("entry at the first block of its epoch", "C3a.hold", |w| {
            w.s.skip_to(3 * E);
            let x = w.spend(5, &w.s.archive.target(3, 3 * E))?;
            w.mine(&[&x])
        }),
        proved("entry at the last block of the hold", "C3a.hold", |w| {
            w.s.skip_to(3 * E + HOLD - 1);
            let x = w.spend(5, &w.s.archive.target(3, 3 * E))?;
            w.mine(&[&x])
        }),
        proved("entry after the hold", "", |w| {
            w.s.skip_to(3 * E + HOLD);
            let x = w.spend(5, &w.s.archive.target(3, 3 * E))?;
            w.mine(&[&x])
        }),
        proved("block's anchor during the hold", "C3a.hold", |w| {
            w.s.skip_to(3 * E + 2);
            w.mine(&[&w.p.clone()])?;
            let x = w.spend(5, &w.s.archive.target(3, 3 * E + 3))?;
            w.mine(&[&x])
        }),
        proved("last epoch's anchor during the hold", "", |w| {
            w.s.skip_to(3 * E);
            w.mine(&[&w.p.clone()])
        }),
        proved("last epoch's anchor at the last block", "", |w| {
            w.s.skip_to(4 * E - 1);
            w.mine(&[&w.p.clone()])
        }),
        proved("anchor of an undone block", "C3.known", |w| {
            w.mine(&[&w.p.clone()])?;
            let (x, y) = (w.spend(5, &w.s.tip())?, w.spend(6, &w.s.tip())?);
            w.mine(&[&y])?;
            w.s.undo(2)?;
            w.mine(&[&x])
        }),
        proved("entry of an undone fork", "C3.known", |w| {
            w.s.skip_to(3 * E - 5);
            w.mine(&[&w.p.clone()])?;
            w.s.skip_to(3 * E + HOLD + 1);
            let x = w.spend(5, &w.s.tip())?;
            w.s.undo(20)?;
            w.s.skip_to(3 * E + HOLD);
            w.mine(&[&x])
        }),
        proved("entry during the hold, after undoing blocks", "C3a.hold", |w| {
            w.s.skip_to(3 * E + HOLD + 1);
            let x = w.spend(5, &w.s.tip())?;
            w.s.undo(2)?;
            w.mine(&[&x])
        }),
        proved("join on lists that omit a stamp, then respend", "join.anchor X3.anchor", |w| {
            w.join_on(|lists| lists[E as usize + 12].clear())?;
            let x = w.spend(2, &w.last[1].clone())?;
            w.mine(&[&x])
        }),
        proved("join on lists that move a stamp within the hold", "join.anchor X3.anchor", |w| {
            w.join_on(|lists| lists.swap(E as usize + 12, E as usize + 13))
        }),
        proved("join on lists that move an older stamp", "join.anchor", |w| w.join_on(|lists| lists.swap(12, 13))),
        proved("join on an unsorted list", "join.list join.anchor X3.anchor", |w| {
            w.join_on(|lists| lists[E as usize + 12][0].reverse())
        }),
        proved("join on a list that ends in a zero", "join.list", |w| {
            w.join_on(|lists| lists[E as usize + 12][0].push(ZERO))
        }),
        proved("join on a replay with an added coin", "U3.txids", |w| {
            let mut coinbase = w.s.archive.blocks[5].txs[0].tx.clone();
            coinbase.outputs.push(w.thief.output(900));
            w.join_with(5, &Block { header: w.s.blocks[5].header, bytes: block_bytes(&[coinbase.clone()]) })?;
            w.take(output_id(&coinbase.txid(), 1), 900)
        }),
        unproved("join on a replay with a lower fee, then withdraw more", "U3.auth", |w| {
            let (pool, at) = (w.s.chain.pool() as i64, E as usize + 12);
            let mut txs: Vec<Tx> = w.s.archive.blocks[at].txs.iter().map(|t| t.tx.clone()).collect();
            body(&mut txs[1]).fee = 0;
            w.join_with(at as u32, &Block { header: w.s.blocks[at].header, bytes: block_bytes(&txs) })?;
            w.alter(|b| b.effects.vbal = pool)
        }),
        proved("join on a replay that skips a block, then respend", "U3.previous", |w| {
            w.mine_clear(500, |_| ())?;
            w.s.skip_to(2 * E + 40);
            w.join_with(2 * E + 20, &w.s.blocks[2 * E as usize + 19].clone())?;
            w.mine_clear(499, |_| ())
        }),
        proved("join on a replay that stops early, then respend", "U3.tip", |w| {
            w.mine_clear(500, |_| ())?;
            w.s.skip_to(2 * E + 40);
            w.rejoin(2 * E + 30, w.s.replay(2 * E + 20)?, |_| ())?;
            w.mine_clear(499, |_| ())
        }),
    ]
}

/// Bodies edited under a true stamp, the cover rule, and the contents of stamps and blocks.
fn stamps<R: Proofs>() -> Vec<Attack<R>> {
    vec![
        proved("unchanged", "", |w| w.alter(|_| ())),
        proved("pairs turned!", "", |w| w.alter(|b| b.pairs.iter_mut().for_each(|p| p.reverse()))),
        proved("fee", "C5.proof", |w| w.alter(|b| b.fee = 3)),
        proved("change", "C5.proof", |w| w.alter(|b| b.change = int(77))),
        proved("pairs moved", "C5.proof", |w| w.alter(|b| b.pairs.rotate_left(1))),
        proved("first word", "C5.proof", |w| w.alter(|b| b.pairs.iter_mut().for_each(|p| p[0][0] ^= 1))),
        proved("second word", "C5.proof", |w| w.alter(|b| b.pairs.iter_mut().for_each(|p| p[1][0] ^= 1))),
        proved("memo", "C5.proof", |w| w.alter(|b| b.effects.memo = vec![0])),
        proved("rest", "C5.proof", |w| w.alter_tx(|t| t.lock = 1)),
        proved("expiry", "C5.proof", |w| w.alter_tx(|t| t.expiry = 99_999)),
        proved("vBal", "C5.proof", |w| w.alter(|b| b.effects.vbal = 1)),
        proved("clear output added", "C5.proof", |w| {
            w.alter_tx(|t| t.outputs.push(Output { owner: int(1), value: 1 }))
        }),
        proved("fcw", "C5.proof", |w| w.alter(|b| b.effects.fcw = int(5))),
        proved("action dropped", "C5.proof", |w| {
            w.alter(|b| {
                b.effects.rks.remove(0);
                b.pairs.remove(0);
            })
        }),
        proved("mergeable proof in a block", "C5.proof", |w| w.s.mine(w.upload(&w.p))),
        proved("proof edited at its start", "C5.proof", |w| w.reproved(|p| p[1] ^= 1)),
        proved("proof edited in its claim", "C5.proof", |w| w.reproved(|p| p[40] ^= 1)),
        proved("proof edited at its end", "C5.proof", |w| w.reproved(|p| *p.last_mut().unwrap() ^= 128)),
        proved("proof with a byte more", "C5.proof", |w| w.reproved(|p| p.push(0))),
        proved("merge over an edited body", "no proof", |w| {
            let mut txs = w.upload(&w.p);
            body(&mut txs[0]).fee = 3;
            let seen: Vec<Seen> = txs.into_iter().map(Seen::new).collect();
            let x = Stamped::read(&w.s.chain.proofs, &seen, 2).ok_or(UNPROVABLE)?;
            w.mine(&[&w.s.merge(&w.s.tip(), &[x])?])
        }),
        proved("wrap of an unmasked merge", "no proof", |w| {
            let x = w.unmasked()?.wrap(&w.s.chain.proofs).ok_or(UNPROVABLE)?;
            w.s.mine(w.upload(&x))
        }),
        proved("proof under an earlier key", "C5.proof", |w| {
            w.upgrade(|b| b.proof_key = int(8))?;
            let p = w.s.pay(&w.alice, &[w.notes[5]], &[(&w.bob, 99)], 1);
            w.s.send(&p)
        }),
        proved("aggregate", "", |w| w.mine(&[&w.both.clone()])),
        proved("guest in another fee form", "C5.proof", |w| {
            let mut x = w.both.clone();
            body(&mut x.txs[1].0).fee = 1;
            w.mine(&[&x])
        }),
        proved("unlisted bundle", "cover.all", |w| {
            let mut tx = first(&w.q);
            body(&mut tx).effects.vbal = 500;
            tx.outputs.push(w.thief.output(500));
            w.s.mine(vec![tx])
        }),
        proved("guest not covered", "C5.proof", |w| {
            let mut x = w.p.clone();
            x.txs.push(w.idle.txs[0].clone());
            w.mine(&[&x])
        }),
        proved("two stamps", "", |w| w.mine(&[&w.p.clone(), &w.q.clone()])),
        proved("listed txid absent", "cover.listed C4.name C5.proof", |w| w.s.mine(w.s.wrapped(&w.both)[..1].to_vec())),
        proved("listed txid that the stamp does not cover", "cover.listed", |w| {
            let mut txs = w.s.wrapped(&w.p);
            stamp(&mut txs[0]).guests.push(int(5));
            w.s.mine(txs)
        }),
        proved("listed txid stamped", "cover.listed C4.name C5.proof", |w| {
            w.s.mine([&w.s.wrapped(&w.both)[..1], &w.s.wrapped(&w.q)].concat())
        }),
        proved("stripped txid unlisted", "cover.all", |w| w.s.mine([w.s.wrapped(&w.p), vec![first(&w.q)]].concat())),
        proved("listed twice", "cover.once", |w| {
            let other = w.s.merge(&w.s.tip(), &[w.idle.clone(), w.q.clone()])?;
            w.s.mine([&w.s.wrapped(&w.both), &w.s.wrapped(&other)[..1]].concat())
        }),
        proved("three", "", |w| {
            let x = w.s.merge(&w.s.tip(), &[w.idle.clone(), w.both.clone()])?;
            w.mine(&[&x])
        }),
        proved("list order", "stamp.guest-order", |w| {
            let mut txs = w.s.wrapped(&w.s.merge(&w.s.tip(), &[w.idle.clone(), w.both.clone()])?);
            stamp(&mut txs[0]).guests.reverse();
            w.s.mine(txs)
        }),
        proved("one fee note in two bundles under a stamp", "C4.fcw-fee", |w| {
            let first = w.s.plan(&w.alice, &[w.notes[5]], &[(&w.bob, 99)], 1, w.s.chain.blank());
            let mut second = w.s.plan(&w.alice, &[w.notes[6]], &[(&w.bob, 99)], 1, w.s.chain.blank());
            (second.fee_note, second.fee_beta) = (first.fee_note, first.fee_beta);
            let (a, b, tip) = (w.s.approve(&w.alice, first), w.s.approve(&w.alice, second), w.s.tip());
            let stamps = [w.s.prove(&a, &tip, 1)?, w.s.prove(&b, &tip, 1)?];
            w.mine(&[&w.s.merge(&tip, &stamps)?])
        }),
        proved("rk order", "body.rk-order", |w| {
            let mut plan = w.s.plan(&w.alice, &[w.notes[5]], &[(&w.bob, 99)], 1, w.s.chain.blank());
            plan.descending = true;
            let p = w.s.approve(&w.alice, plan);
            w.s.send(&p)
        }),
        proved("wrong name", "C4.name", |w| {
            let mut txs = w.s.wrapped(&w.p);
            stamp(&mut txs[0]).ct = int(5);
            w.s.mine(txs)
        }),
        unproved("junk words, proof taken", "", |w| w.alter(|b| b.change = int(77))),
        unproved("zero word", "body.nonzero C4.tachygrams", |w| w.alter(|b| b.change = ZERO)),
        unproved("n = 0, vBal 1", "body.no-action", |w| {
            w.alter(|b| {
                junk(b, 0, 0);
                b.effects.vbal = 1;
            })
        }),
        unproved("vBal above MAX", "body.vbal T2.sum C8.pool", |w| w.alter(|b| b.effects.vbal = MAX as i64 + 1)),
        unproved("fee above MAX", "body.fee T2.sum C8.pool", |w| w.alter(|b| b.fee = MAX + 1)),
        unproved("vBal below -MAX, made up by the fee", "body.vbal", |w| {
            let mut tx = first(&w.p);
            (body(&mut tx).effects.vbal, body(&mut tx).fee) = (-(MAX as i64) - 1, MAX);
            tx.inputs.push(w.coins[0].clone());
            w.unproved(vec![w.bob.sign(tx)])
        }),
        unproved("fee above MAX, made up by vBal", "body.fee", |w| {
            w.alter(|b| (b.effects.vbal, b.fee) = (-(MAX as i64), MAX + 1))
        }),
        unproved("vBal unfunded", "C1a.uses-up T6.balance", |w| w.alter(|b| b.effects.vbal = -3)),
        unproved("withdrawal above the pool", "C8.pool", |w| w.alter(|b| b.effects.vbal = 5000)),
        unproved("withdrawal of the whole pool", "", |w| {
            let pool = w.s.chain.pool() as i64;
            w.alter(|b| b.effects.vbal = pool - 2)
        }),
        unproved("word twice", "body.distinct C4.tachygrams C6.current", |w| w.alter(|b| b.change = b.pairs[0][0])),
        unproved("rk twice in a bundle", "body.rk-order C4.rk C5.roots", |w| {
            w.alter(|b| b.effects.rks[1] = b.effects.rks[0])
        }),
        unproved("word of epoch y", "C6.current", |w| {
            let x = w.spent[2].laid.outputs()[0].cm();
            w.alter(|b| b.change = x)
        }),
        unproved("word of epoch y - 1", "C6.previous", |w| {
            let x = w.spent[1].laid.outputs()[0].cm();
            w.alter(|b| b.change = x)
        }),
        unproved("word of epoch y - 2", "", |w| {
            let x = w.spent[0].laid.outputs()[0].cm();
            w.alter(|b| b.change = x)
        }),
        unproved("largest bundle", "", |w| w.alter(|b| junk(b, 1, ROOM as u64 / 2 - 1))),
        unproved("one action more", "body.size stamp.size C4.size", |w| w.alter(|b| junk(b, 1, ROOM as u64 / 2))),
        unproved("largest bundle with a guest", "stamp.size C4.size", |w| {
            let mut tx = first(&w.p);
            junk(body(&mut tx), 1, ROOM as u64 / 2 - 1);
            w.unproved(vec![tx, first(&w.idle)])
        }),
        unproved("2N + B = room", "C4.size", |w| {
            let mut tx = first(&w.p);
            junk(body(&mut tx), 1, ROOM as u64 / 2 - 4);
            w.unproved(vec![tx, first(&w.q)])
        }),
        unproved("254 stamps", "", |w| w.s.mine(junk_stamps(w, 254, 0))),
        unproved("255 stamps", "C2.stamps", |w| w.s.mine(junk_stamps(w, 255, 0))),
        unproved("131,071 tachygrams", "C2.bytes", |w| {
            w.s.mine([junk_stamps(w, 16, 4095), junk_stamps(w, 31, 0)[16..].to_vec()].concat())
        }),
        unproved("131,072 tachygrams", "C2.bytes C2a.tachygrams", |w| {
            w.s.mine([junk_stamps(w, 16, 4095), junk_stamps(w, 32, 0)[16..].to_vec()].concat())
        }),
        unproved("one txid twice", "C2.txids", |w| {
            let mut tx = first(&w.p);
            let effects = body(&mut tx).effects.clone();
            junk(body(&mut tx), 1, 3);
            (body(&mut tx).effects, body(&mut tx).change) = (effects, int(99));
            w.s.mine([w.s.wrapped(&w.p), carry(vec![tx], w.p.anchor, vec![])].concat())
        }),
        unproved("word under two stamps", "C6.current", |w| {
            let mut tx = first(&w.q);
            body(&mut tx).change = body(&mut first(&w.p)).change;
            w.s.mine([w.s.wrapped(&w.p), carry(vec![tx], w.p.anchor, vec![])].concat())
        }),
        unproved("rk twice under a stamp", "C4.rk", |w| {
            let mut tx = first(&w.q);
            body(&mut tx).effects.rks = body(&mut first(&w.p)).effects.rks.clone();
            w.unproved(vec![first(&w.p), tx])
        }),
        unproved("(fcw, fee) twice", "C4.fcw-fee", |w| {
            let mut tx = first(&w.q);
            body(&mut tx).effects.fcw = body(&mut first(&w.p)).effects.fcw;
            w.unproved(vec![first(&w.p), tx])
        }),
        unproved("one fcw at two fees", "", |w| {
            let mut tx = first(&w.q);
            (body(&mut tx).effects.fcw, body(&mut tx).fee) = (body(&mut first(&w.p)).effects.fcw, 1);
            w.unproved(vec![first(&w.p), tx])
        }),
        unproved("unknown anchor", "C3.known", |w| w.s.mine(carry(vec![first(&w.p)], int(5), vec![]))),
        unproved("old anchor", "C3.range", |w| w.s.mine(carry(vec![first(&w.p)], w.last[0].anchor, vec![]))),
        unproved("anchor of y - 1", "", |w| w.s.mine(carry(vec![first(&w.p)], w.last[1].anchor, vec![]))),
        unproved("block above 2 MB", "C2.bytes", |w| {
            w.s.mine(carry(vec![first(&w.p)], w.p.anchor, vec![0; BLOCK_BYTES]))
        }),
    ]
}

/// Encodings and headers.
fn format<R: Proofs>() -> Vec<Attack<R>> {
    vec![
        proved("trailing byte", "wire.trailing", |w| w.bytes(w.s.wrapped(&w.p), |b| b.push(0))),
        proved("cut", "malformed", |w| w.bytes(w.s.wrapped(&w.p), |b| b.truncate(b.len() - 1))),
        proved("long size field", "wire.shortest", |w| w.bytes(vec![], |b| drop(b.splice(..1, [253, 1, 0])))),
        proved("size 255", "wire.shortest", |w| {
            w.bytes(vec![], |b| drop(b.splice(..1, [255, 1, 0, 0, 0, 0, 0, 0, 0])))
        }),
        proved("size 254 for 300", "wire.shortest", |w| {
            let txs = (1..300).map(|lock| Tx { lock, ..w.s.chain.blank() }).collect();
            w.bytes(txs, |b| drop(b.splice(..3, [254, 44, 1, 0, 0])))
        }),
        proved("state 3", "wire.flag", |w| {
            let txs = w.s.wrapped(&w.both);
            let back = tx_bytes(&txs[1]).len() - 22;
            w.bytes(txs, |b| {
                let at = b.len() - back;
                b[at] = 3;
            })
        }),
        proved("block of exactly 2 MB", "", |w| fill(w, BLOCK_BYTES)),
        proved("block of 2 MB and a byte", "C2.bytes", |w| fill(w, BLOCK_BYTES + 1)),
        proved("header on another parent", "header.previous", |w| w.header(|h| h.previous = int(1))),
        proved("header from the past", "header.time", |w| w.header(|h| h.time = START)),
        proved("header at the clock", "header.time", |w| w.header(|h| h.time = NOW)),
        proved("header just after the clock", "", |w| w.header(|h| h.time = NOW + 1)),
        proved("header with another anchor", "X3.anchor", |w| w.header(|h| h.anchor = int(1))),
        proved("header with the newest anchor", "X3.anchor", |w| {
            let a = w.s.tip().anchor;
            w.header(|h| h.anchor = a)
        }),
        proved("header with other txids", "header.txids", |w| w.header(|h| h.txid_root = int(1))),
        proved("header with other records", "header.auth", |w| w.header(|h| h.auth_root = int(1))),
        proved("another format", "C1.format", |w| w.mine_clear(500, |t| t.format = 2)),
        proved("signed for another network", "C1.network", |w| w.mine_clear(500, |t| t.network = 2)),
        proved("signed for an earlier branch", "C1.branch", |w| {
            let tx = w.clear(500, |_| ());
            w.upgrade(|_| ())?;
            w.s.mine(vec![tx])
        }),
        proved("expiry at the height", "", |w| w.mine_clear(500, |t| t.expiry = 2 * E + 20)),
        proved("expiry passed", "C1.expiry", |w| w.mine_clear(500, |t| t.expiry = 2 * E + 19)),
        proved("lock at the height", "", |w| w.mine_clear(500, |t| t.lock = 2 * E + 20)),
        proved("lock above the height", "C1.lock", |w| w.mine_clear(500, |t| t.lock = 2 * E + 21)),
        proved("lock at the clock", "", |w| w.mine_clear(500, |t| t.lock = NOW)),
        proved("lock after the clock", "C1.lock", |w| w.mine_clear(500, |t| t.lock = NOW + 1)),
        proved("lock at the greatest height", "C1.lock", |w| w.mine_clear(500, |t| t.lock = LOCK_TIME_FROM - 1)),
        proved("lock at the earliest time", "", |w| w.mine_clear(500, |t| t.lock = LOCK_TIME_FROM)),
        proved("branch id again", "C9.branch-ids", |w| w.upgrade(|b| b.id = 1)),
        proved("hold of a whole epoch", "C3a.hold-range", |w| w.upgrade(|b| (b.from, b.hold) = (3 * E, E))),
        proved("hold below ten", "C3a.hold-range", |_| {
            params(vec![Branch { hold: HOLD - 1, ..first_branch(ZERO) }]).map(|_| ())
        }),
        proved("hold raised inside an epoch", "C3a.hold-boundary", |w| w.upgrade(|b| b.hold = 11)),
        proved("hold lowered", "C9.hold-rises", |_| {
            let first = Branch { hold: 12, ..first_branch(ZERO) };
            params(vec![first, Branch { from: E, id: 2, ..first_branch(ZERO) }]).map(|_| ())
        }),
        proved("scheme removed", "C9.schemes-stay", |w| w.upgrade(|b| b.schemes = vec![Scheme::MlDsa44])),
    ]
}

/// A block of one payment whose memo brings it to `bytes`.
fn fill<R: Proofs>(w: &mut World<R>, bytes: usize) -> Checked<()> {
    let bare = w.s.block(w.s.wrapped(&w.p)).bytes.len();
    let mut plan = w.s.plan(&w.alice, &[w.notes[5]], &[(&w.bob, 50), (&w.alice, 48)], 2, w.s.chain.blank());
    plan.memo = vec![0; bytes - bare - 4];
    let p = w.s.approve(&w.alice, plan);
    let txs = w.s.ready(&p, &w.s.tip(), 2)?;
    let block = w.s.block(txs);
    assert_eq!(block.bytes.len(), bytes);
    w.s.offer(block)
}

/// Coins and the coinbase.
fn coins<R: Proofs>() -> Vec<Attack<R>> {
    vec![
        proved("clear payment", "", |w| w.mine_clear(500, |_| ())),
        proved("amount understated", "T4.signature", |w| {
            let mut tx = w.clear(10, |t| t.inputs[0].record.as_mut().unwrap().amount = 10);
            tx.inputs[0].record.as_mut().unwrap().amount = 500;
            w.s.mine(vec![tx])
        }),
        proved("amount overstated", "T5.amount", |w| {
            w.mine_clear(900, |t| t.inputs[0].record.as_mut().unwrap().amount = 900)
        }),
        proved("second coin on the first signature", "T4.signature", |w| {
            let mut tx = w.clear(900, |t| t.inputs.push(w.coins[1].clone()));
            let first = tx.inputs[0].record.as_ref().unwrap().signers.clone();
            tx.inputs[1].record.as_mut().unwrap().signers = first;
            w.s.mine(vec![tx])
        }),
        proved("signature missing", "malformed", |w| {
            let mut tx = w.clear(500, |_| ());
            tx.inputs[0].record.as_mut().unwrap().signers.clear();
            w.s.mine(vec![tx])
        }),
        proved("output changed after signing", "T4.signature", |w| {
            let mut tx = w.clear(500, |_| ());
            tx.outputs[0].owner = int(1);
            w.s.mine(vec![tx])
        }),
        proved("another's coin under the thief's policy", "T5.owner", |w| w.take(w.coins[0].id, 500)),
        proved("unmade coin", "T5.held", |w| w.take(int(9), 500)),
        proved("clear overspend", "T6.balance", |w| w.mine_clear(501, |_| ())),
        proved("input twice on the chain", "T5.held", |w| {
            w.mine_clear(500, |_| ())?;
            w.mine_clear(499, |_| ())
        }),
        proved("input twice in a transaction", "T5.distinct", |w| {
            w.mine_clear(900, |t| t.inputs.push(t.inputs[0].clone()))
        }),
        proved("input twice in a block", "T5.distinct", |w| w.s.mine(vec![w.clear(500, |_| ()), w.clear(499, |_| ())])),
        proved("the old input id with another amount", "T5.held", |w| {
            let mut plan = w.funding.laid.plan.clone();
            plan.clear.inputs[0].record.as_mut().unwrap().amount = 2000;
            let p = w.s.approve(&w.alice, plan);
            w.s.send(&p)
        }),
        proved("coin spent in the block that makes it", "T5.held", |w| {
            let made = w.clear(500, |_| ());
            let input = w.thief.address.input(output_id(&made.txid(), 0), 500);
            let second = w.thief.sign(w.s.clear(vec![input], vec![w.bob.output(500)]));
            w.s.mine(vec![made, second])
        }),
        proved("coin spent in the next block", "", |w| {
            let made = w.clear(500, |_| ());
            let id = output_id(&made.txid(), 0);
            w.s.mine(vec![made])?;
            w.take(id, 500)
        }),
        proved("outputs from nothing", "C1a.uses-up T2.value T5.fresh-id", |w| {
            w.s.mine(vec![w.s.clear(vec![], vec![w.thief.output(0)])])?;
            w.s.mine(vec![w.s.clear(vec![], vec![w.thief.output(0)])])
        }),
        proved("empty transaction, twice", "", |w| {
            w.s.mine(vec![w.s.chain.blank()])?;
            w.s.mine(vec![w.s.chain.blank()])
        }),
        proved("output of zero", "T2.value", |w| w.mine_clear(0, |_| ())),
        proved("output to the zero word", "T2.owner", |w| w.mine_clear(500, |t| t.outputs[0].owner = ZERO)),
        proved("outputs above MAX", "T7.exact T2.sum T6.balance", |w| {
            w.mine_clear(MAX, |t| t.outputs.push(t.outputs[0]))
        }),
        proved("input above MAX", "C1.amounts T2.sum T5.held", |w| w.take(int(9), MAX + 1)),
        proved("one coin of MAX", "", |w| spend_large(w, 1)),
        proved("two coins of MAX", "C1.amounts", |w| spend_large(w, 2)),
        proved("a subsidy above MAX", "T2.sum", |w| {
            w.upgrade(|_| ())?;
            w.s.chain.params.subsidy = |h| if h < 2 * E + 20 { SUBSIDY } else { MAX + 1 };
            w.s.mine(vec![])
        }),
        proved("policy of two signers among one key", "T2.threshold T4.seats", |w| {
            w.spend_odd(TWO_OF_ONE, &[(0, 0), (0, 0)])
        }),
        proved("policy with no threshold", "T2.threshold", |w| w.spend_odd(NO_THRESHOLD, &[])),
        proved("policy of 17 keys", "T2.keys", |w| w.spend_odd(MANY_KEYS, &[(16, 16)])),
        proved("policy of 16 keys", "", |w| w.spend_odd(SIXTEEN, &[(15, 15)])),
        proved("two of three", "", |w| w.spend_odd(TWO_OF_THREE, &[(0, 0), (2, 2)])),
        proved("one key at its seat twice", "T4.seats", |w| w.spend_odd(TWO_OF_THREE, &[(1, 1), (1, 1)])),
        proved("one key at two seats", "T5.owner", |w| {
            let keys = &mut w.odd[TWO_OF_THREE].record.as_mut().unwrap().policy.digests;
            keys[1] = keys[0];
            w.spend_odd(TWO_OF_THREE, &[(0, 0), (1, 0)])
        }),
        proved("below the least height", "C1.least-height", |w| w.spend_odd(LATE, &[(0, 0)])),
        proved("at the least height", "", |w| {
            w.s.mine(vec![])?;
            w.spend_odd(LATE, &[(0, 0)])
        }),
        proved("scheme not admitted", "T4.scheme", |w| w.spend_odd(LATTICE, &[(0, 17)])),
        proved("scheme admitted by a branch", "", |w| {
            w.upgrade(|b| b.schemes.push(Scheme::MlDsa44))?;
            w.spend_odd(LATTICE, &[(0, 17)])
        }),
        proved("scheme with no verifier", "T4.signature", |w| {
            w.upgrade(|b| b.schemes.push(Scheme::HashSigner))?;
            w.spend_odd(UNVERIFIED, &[(0, 18)])
        }),
        proved("another's coin as a second input, with no record", "T7.one T5.amount T5.owner", |w| {
            let mut tx = w.clear(500, |_| ());
            tx.inputs.push(Input { record: None, ..w.odd[SIXTEEN].clone() });
            sign_input(&mut tx, 0, &[(0, &w.bob.coin_key)]);
            w.s.mine(vec![tx])
        }),
        proved("coinbase spent at depth 99", "T5.mature", |w| spend_coinbase(w, DEEP - 1)),
        proved("coinbase spent at depth 100", "", |w| spend_coinbase(w, DEEP)),
        proved("no coinbase", "T7.first", |w| {
            let block = w.s.raw_block(&[]);
            w.s.offer(block)
        }),
        proved("coinbase second", "T7.first T7.one T6.balance T5.held", |w| {
            let mut txs = vec![w.clear(500, |_| ())];
            txs.push(w.s.chain.coinbase(w.s.miner.address.owner(), &[]));
            let block = w.s.raw_block(&txs);
            w.s.offer(block)
        }),
        proved("coinbase repeated", "T7.id T5.fresh-id", |w| w.coinbase(|t| t.inputs[0].id = coinbase_id(2 * E + 19))),
        proved("coinbase repeated after its coin is spent", "T7.id", |w| {
            w.coinbase(|t| t.inputs[0].id = coinbase_id(0))
        }),
        proved("coinbase with a second input", "T7.only-input", |w| {
            let mut coin = w.coins[0].clone();
            coin.record = w.clear(500, |_| ()).inputs[0].record.clone();
            w.coinbase(|t| t.inputs.push(coin))
        }),
        proved("coinbase pays too much", "T7.exact", |w| w.coinbase(|t| t.outputs[0].value += 1)),
        proved("coinbase pays too little", "T7.exact", |w| w.coinbase(|t| t.outputs[0].value -= 1)),
        proved("coinbase claims the fee field", "T7.exact", |w| {
            let (tx, mut coinbase) = (reclaimed(w)?, w.s.chain.coinbase(w.s.miner.address.owner(), &[]));
            coinbase.outputs[0].value += 90;
            let block = w.s.raw_block(&[vec![coinbase], w.s.wrapped(&tx)].concat());
            w.s.offer(block)
        }),
        proved("shielded coinbase", "T7.no-action", |w| {
            let coinbase = w.s.chain.coinbase(w.s.miner.address.owner(), &[]);
            let plan = w.s.plan(&w.thief, &[], &[(&w.thief, 700)], 0, coinbase);
            let p = w.s.approve(&w.thief, plan);
            let txs = w.s.ready(&p, &w.s.tip(), 0)?;
            let block = w.s.raw_block(&txs);
            w.s.offer(block)
        }),
        proved("coinbase with a fee", "T7.no-fee C5.proof", |w| {
            let coinbase = w.s.chain.coinbase(w.s.miner.address.owner(), &[]);
            let plan = w.s.plan(&w.thief, &[], &[], 0, coinbase);
            let p = w.s.approve(&w.thief, plan);
            let mut txs = w.s.ready(&p, &w.s.tip(), 0)?;
            body(&mut txs[0]).fee = 1;
            let block = w.s.raw_block(&txs);
            w.s.offer(block)
        }),
        unproved("coinbase with a fee, proof taken", "T7.no-fee", |w| {
            let mut tx = Tx { bundle: first(&w.idle).bundle, ..w.s.chain.coinbase(w.s.miner.address.owner(), &[]) };
            body(&mut tx).fee = 1;
            let block = w.s.raw_block(&carry(vec![tx], w.p.anchor, vec![]));
            w.s.offer(block)
        }),
        proved("unshielding again after its coin is spent", "no proof", |w| {
            let clear = w.s.clear(vec![], vec![w.thief.output(100)]);
            let plan = w.s.plan(&w.alice, &[w.notes[5]], &[], 0, clear);
            let p = w.s.approve(&w.alice, plan);
            w.s.send(&p)?;
            w.take(output_id(&p.laid.txid, 0), 100)?;
            w.s.skip_to(4 * E + HOLD);
            w.s.send(&p)
        }),
    ]
}

fn spend_coinbase<R: Proofs>(w: &mut World<R>, depth: u32) -> Checked<()> {
    let coin = w.s.coinbase_coin(w.s.height() - depth);
    w.s.mine(vec![w.s.miner.sign(w.s.clear(vec![coin], vec![w.thief.output(SUBSIDY)]))])
}

/// Two blocks issue MAX each, and a transaction spends `n` of these coins.
fn spend_large<R: Proofs>(w: &mut World<R>, n: u32) -> Checked<()> {
    w.upgrade(|_| ())?;
    w.s.chain.params.subsidy = |h| [SUBSIDY, MAX, MAX, 0][(h.max(2 * E + 19) - (2 * E + 19)).min(3) as usize];
    w.s.skip_to(2 * E + 21 + DEEP);
    let inputs = (0..n).map(|i| w.s.coinbase_coin(2 * E + 20 + i)).collect();
    w.s.mine(vec![w.s.miner.sign(w.s.clear(inputs, vec![w.thief.output(MAX)]))])
}

/// A payment whose fee field is 90, of which a transparent output takes back 89.
fn reclaimed<R: Proofs>(w: &mut World<R>) -> Checked<Stamp<R>> {
    let clear = w.s.clear(vec![], vec![w.thief.output(89)]);
    let plan = w.s.plan(&w.alice, &[w.notes[5]], &[(&w.alice, 10)], 90, clear);
    let p = w.s.approve(&w.alice, plan);
    w.s.prove(&p, &w.s.tip(), 90)
}

fn mempool<R: Proofs>() -> Vec<Attack<R>> {
    vec![
        proved("uploads", "", |w| {
            w.pool(&[w.upload(&w.both), w.upload(&w.idle), vec![w.clear(500, |_| ())]]).map(drop)
        }),
        proved("upload with a block proof", "C5.proof", |w| w.pool(&[w.s.wrapped(&w.p)]).map(drop)),
        proved("upload of two stamps", "U5.upload", |w| w.pool(&[[w.upload(&w.p), w.upload(&w.q)].concat()]).map(drop)),
        proved("upload of an unmasked merge", "C5.proof", |w| w.pool(&[w.upload(&w.unmasked()?)]).map(drop)),
        proved("upload with a transaction that its stamp does not cover", "U5.upload", |w| {
            w.pool(&[[w.upload(&w.p), vec![w.clear(500, |_| ())]].concat()]).map(drop)
        }),
        proved("uploads that share a txid", "U5.txid", |w| w.pool(&vec![vec![w.s.chain.blank()]; 2]).map(drop)),
        proved("uploads that share a note", "U5.tachygram", |w| {
            let x = w.spend(3, &w.s.tip())?;
            w.pool(&[w.upload(&w.p), w.upload(&x)]).map(drop)
        }),
        proved("uploads that share a coin", "U5.id", |w| {
            w.pool(&[vec![w.clear(500, |_| ())], vec![w.clear(499, |_| ())]]).map(drop)
        }),
        proved("upload of a payment and of its aggregate", "U5.txid U5.tachygram U5.rk U5.fcw-fee", |w| {
            w.pool(&[w.upload(&w.p), w.upload(&w.both)]).map(drop)
        }),
        unproved("uploads that share an rk", "U5.rk", |w| {
            let mut tx = first(&w.q);
            body(&mut tx).effects.rks = body(&mut first(&w.p)).effects.rks.clone();
            w.pool(&[w.upload(&w.p), carry(vec![tx], w.p.anchor, vec![])]).map(drop)
        }),
        unproved("uploads that share (fcw, fee)", "U5.fcw-fee", |w| {
            let mut tx = first(&w.q);
            body(&mut tx).effects.fcw = body(&mut first(&w.p)).effects.fcw;
            w.pool(&[w.upload(&w.p), carry(vec![tx], w.p.anchor, vec![])]).map(drop)
        }),
        unproved("uploads with one fcw at two fees", "", |w| {
            let mut tx = first(&w.q);
            (body(&mut tx).effects.fcw, body(&mut tx).fee) = (body(&mut first(&w.p)).effects.fcw, 1);
            w.pool(&[w.upload(&w.p), carry(vec![tx], w.p.anchor, vec![])]).map(drop)
        }),
        proved("upload of an overspend", "T6.balance", |w| w.pool(&[vec![w.clear(501, |_| ())]]).map(drop)),
        proved("upload of a spent coin", "T5.held", |w| {
            w.mine_clear(500, |_| ())?;
            w.pool(&[vec![w.clear(499, |_| ())]]).map(drop)
        }),
        proved("upload of a mined spend", "C6.current", |w| {
            let x = w.spend(2, &w.s.tip())?;
            w.pool(&[w.upload(&x)]).map(drop)
        }),
        proved("first in rank by the fee field alone", "C8a.rank", |w| {
            let x = reclaimed(w)?;
            let pool = w.pool(&[w.upload(&w.p), w.upload(&x)])?;
            if pool.ranked()[0][0].txid == first(&x).txid() {
                Ok(())
            } else {
                Err(Refusal("C8a.rank"))
            }
        }),
    ]
}

pub fn all<R: Proofs>() -> Vec<(&'static str, Vec<Attack<R>>)> {
    let groups =
        [("notes", notes()), ("stamps", stamps()), ("format", format()), ("coins", coins()), ("mempool", mempool())];
    groups.into()
}
