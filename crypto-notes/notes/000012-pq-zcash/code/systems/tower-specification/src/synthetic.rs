//! Synthetic chains and payments, determined by a seed.
use crate::archive::Archive;
use crate::blake3;
use crate::bundle::*;
use crate::device::*;
use crate::history::par_map;
use crate::net::Net;
use crate::signer::Signature;
use crate::wallet::*;
use crate::word::*;

/// A stream of words from a seed.
pub struct Coins {
    key: W,
    next: u64,
}

impl Coins {
    pub fn new(seed: u64, stream: u64) -> Self {
        Coins { key: blake3::hash_words(&[[seed, stream, 0, 0]]), next: 0 }
    }
    pub fn word(&mut self) -> W {
        self.next += 1;
        blake3::compress(&self.key, &num(self.next), &ZERO, 0, 8, blake3::KEYED | blake3::START | blake3::END | blake3::ROOT)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        ((self.word()[0] as u128 * n as u128) >> 64) as u64
    }
}

/// Bundles of random words, which pass the rules on the state and stand for other people's payments.
pub fn filler(net: &Net, coins: &mut Coins, chain: &Archive, mut actions: u64) -> Vec<Stamp> {
    let mut stamp = Stamp::default();
    while actions > 0 {
        let n = actions.min(net.p.max_n);
        actions -= n;
        let head = Head { n, descriptors: (0..net.groups(n)).map(|_| coins.word()).collect(), branch: net.p.branch, ..Head::default() };
        let pairs = (0..n).map(|_| (coins.word(), coins.word())).collect();
        stamp.bodies.push(Body { head, e: net.ep(chain.len()), pairs, fee: 0, cm_chg: coins.word() });
        stamp.anchors.push(chain.len());
    }
    stamp.sort(net);
    if stamp.bodies.is_empty() { vec![] } else { vec![stamp] }
}

/// An account with the devices that sign for it.
pub struct Owner {
    pub seeds: Vec<W>,
    pub cards: Vec<(Card, W)>,
    pub quorum: Quorum,
    pub account: Account,
}

impl Owner {
    pub fn single(net: &Net, seed: W) -> Self {
        let device = Device::new(net, &seed);
        let (card, tag, quorum) = device.enroll_single(0).unwrap();
        Owner { seeds: vec![seed], cards: vec![(card, tag)], quorum, account: device.account(&card) }
    }

    /// A shared account of these members, in the order of their seats.
    pub fn shared(net: &Net, seeds: &[W], t: u64, label: W) -> Self {
        let mut l: Vec<(W, (W, W))> = seeds.iter().map(|s| (*s, Device::new(net, s).export_pair(label))).collect();
        l.sort_by(|a, b| cmp(&a.1 .0, &b.1 .0));
        let mut roster = Roster { label, lz: ZERO, t, members: l.iter().map(|y| y.1).collect(), shares: vec![] };
        roster.shares = l.iter().map(|y| Device::new(net, &y.0).export_share(&roster)).collect();
        let cards: Vec<(Card, W)> = l.iter().map(|y| Device::new(net, &y.0).enroll_shared(&roster, false).unwrap()).collect();
        let account = Device::new(net, &l[0].0).account(&cards[0].0);
        Owner { seeds: l.iter().map(|y| y.0).collect(), cards, quorum: roster.quorum(net), account }
    }

    /// The devices at these seats approve a request that has no transparent part.
    pub fn sign(&self, net: &Net, q: &Request, seats: &[usize]) -> Option<Vec<Signature>> {
        let press = |i: &usize| {
            let (card, tag) = &self.cards[*i];
            Device::new(net, &self.seeds[*i]).press(&empty_protocol(net), card, *tag, None, q, None, |_| true).ok()??.signature
        };
        seats.iter().map(press).collect()
    }

    /// A mint to address j, and the note that it makes.
    pub fn mint(&self, net: &Net, j: u64, id: W, rcm: W, v: u64) -> (Mint, Note) {
        let pk = self.account.address(net, j).pk(net);
        (Mint { id, kappa: net.kappa(rcm, pk), v }, Note { pk, psi: Mint::psi(net, id), rcm, v })
    }
}

pub fn one_time_avk(net: &Net) -> impl Fn(W) -> W + '_ {
    move |seed| one_time_account(net, seed).1.avk(net)
}

/// A version with the signatures for the rows of S.
#[derive(Clone)]
pub struct Signed {
    pub version: Version,
    pub signatures: Vec<Signature>,
    /// What the plan was made from.
    pub account: Account,
    pub payment: Payment,
    pub fresh: W,
}

pub struct Shape {
    pub seed: u64,
    pub payments: usize,
    /// The tip lies in this epoch, at this offset.
    pub epochs: u64,
    pub offset: u64,
    /// Stored words of other payments in each epoch.
    pub filler: u64,
    /// Every note is born in epoch 0; otherwise births are uniform.
    pub oldest: bool,
    /// Under the spread rule: payment i is from an account of 3 + i mod 14 out of 16, with a group for every two signers.
    pub wide: bool,
    /// With it, for a negative test: the first two signers fill all the rows.
    pub repeat: bool,
}

/// A chain, and payments of two inputs, a payee and change that can be mined in its next block. Each is proved at an
/// anchor drawn from those held. One account in 16 is shared, 2 of 3. The payments are in the order of a block.
/// `see` is shown each block with the chain that ends in it.
pub fn payments(net: &Net, shape: &Shape, mut see: impl FnMut(&Block, &Archive)) -> (Archive, Vec<Signed>) {
    let e_len = net.epoch_len();
    let tip = shape.epochs * e_len + shape.offset;
    let first_held = (0..=tip).rev().take_while(|l| net.exp(net.ep(*l)) >= tip).last().unwrap().max(1);
    struct Payer {
        owner: Owner,
        anchor: u64,
        notes: Vec<(u64, Mint, Note)>,
        coins: Coins,
    }
    let payer = |i: usize| {
        let mut coins = Coins::new(shape.seed, 1 + i as u64);
        let owner = if shape.wide {
            let seeds: Vec<W> = (0..16).map(|_| coins.word()).collect();
            Owner::shared(net, &seeds, 3 + i as u64 % 14, coins.word())
        } else if i % 16 == 15 {
            let seeds = [coins.word(), coins.word(), coins.word()];
            Owner::shared(net, &seeds, 2, coins.word())
        } else {
            Owner::single(net, coins.word())
        };
        let anchor = first_held + coins.below(tip + 1 - first_held);
        let mut note = |j: u64| {
            let born = coins.below(if shape.oldest { anchor.min(e_len) } else { anchor });
            let (mint, note) = owner.mint(net, j, coins.word(), coins.word(), 100_000 + coins.below(1 << 30));
            (born, mint, note)
        };
        let notes = vec![note(0), note(1)];
        Payer { owner, anchor, notes, coins }
    };
    let payers = par_map(shape.payments, 2, payer);

    let mut births: Vec<(u64, Mint)> = payers.iter().flat_map(|p| p.notes.iter().map(|n| (n.0, n.1))).collect();
    births.sort_by_key(|b| std::cmp::Reverse(b.0));
    let (mut chain, mut coins) = (Archive::new(net), Coins::new(shape.seed, 0));
    let busy = shape.filler.div_ceil(net.p.room / 2).max(1);
    for h in 0..tip {
        let mut block = Block::default();
        if (e_len / 2..e_len / 2 + busy).contains(&(h % e_len)) {
            block.stamps = filler(net, &mut coins, &chain, shape.filler / busy);
        }
        while births.last().is_some_and(|b| b.0 == h) {
            block.mints.push(births.pop().unwrap().1);
        }
        chain.push(net, &block).expect("a valid block");
        see(&block, &chain);
    }

    let pay = |i: usize| {
        let Payer { owner, anchor, notes, coins } = &payers[i];
        let mut coins = Coins { key: coins.key, next: coins.next };
        let (total, feemax) = (notes[0].2.v + notes[1].2.v, 20_000);
        let sent = 1 + coins.below(total - feemax);
        let own = owner.account.address(net, 2).pk(net);
        let mut q = Payment {
            inputs: vec![(0, notes[0].2), (1, notes[1].2)],
            outputs: vec![(coins.word(), sent, coins.word()), (own, total - feemax - sent, coins.word())],
            feemax,
            change_pk: own,
            ..Payment::default()
        };
        let (t, r) = (owner.quorum.t as usize, net.p.r);
        while shape.wide && q.inputs.len() + q.outputs.len() < net.p.c * t.div_ceil(r) {
            q.outputs.push((coins.word(), 0, coins.word()));
        }
        let unspent = |mk| chain.unspent(net, mk);
        let fresh = coins.word();
        let plan = plan(net, &owner.account, &unspent, net.ep(*anchor), &q, fresh, &one_time_avk(net)).unwrap();
        if shape.wide {
            let first = coins.below(17 - t as u64) as usize;
            let seats: Vec<usize> = (0..t).map(|k| first + if shape.repeat { k % r } else { k }).collect();
            let (plan, rows) = crate::spread::spread(net, &plan, &owner.quorum, &seats);
            let mut signatures = owner.sign(net, &plan.request, &seats).unwrap();
            signatures.resize(r * rows.len(), signatures.last().unwrap().clone());
            let advice = FromArchive(net, &chain, *anchor);
            let mut version = plan.version(net, &owner.account, chain.anchor(*anchor).unwrap(), &advice, &rows[0], 5_000).unwrap();
            version.witnesses.iter_mut().zip(rows).for_each(|(w, rows)| w.1.auth = rows);
            return (version.body.head.txid(net), Signed { version, signatures, account: owner.account, payment: q, fresh });
        }
        let seats = if owner.quorum.t == 1 { vec![0] } else { [[0, 1], [0, 2], [1, 2]][coins.below(3) as usize].to_vec() };
        let mut signatures = owner.sign(net, &plan.request, &seats).unwrap();
        signatures.resize(net.p.r, signatures.last().unwrap().clone());
        let rows = owner.quorum.rows(net, &seats);
        let advice = FromArchive(net, &chain, *anchor);
        let fee = 5_000 + coins.below(feemax - 5_000);
        let version = plan.version(net, &owner.account, chain.anchor(*anchor).unwrap(), &advice, &rows, fee).unwrap();
        (version.body.head.txid(net), Signed { version, signatures, account: owner.account, payment: q, fresh })
    };
    let mut paid = par_map(shape.payments, 2, pay);
    paid.sort_by(|a, b| cmp(&a.0, &b.0));
    (chain, paid.into_iter().map(|y| y.1).collect())
}
