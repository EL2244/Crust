//! Wallets with software devices on a toy chain.
use crate::device::Device;
use crate::host::*;
use crate::statement::KeyProof;
use crate::Setting;
use ledger::bundle::{Body, Mint, Note, Request};
use ledger::chain::{Anchor, Block, Chain};
use ledger::keys::{shared, Account, Address, Label};
use ledger::stamp::Prover;
use ledger::{num, Rng, W, Z};

pub struct Wallet {
    pub kind: Kind,
    pub account: Account,
    pub label: Label,
    /// by seat
    pub devices: Vec<Device>,
    pub addr: Address,
    pub notes: Vec<Note>,
}

impl Wallet {
    pub fn single(s: &Setting, seed: u64, kind: Kind) -> Wallet {
        let d = Device::new(num(seed));
        let account = d.keys().single(&s.net, 0);
        Wallet { kind, addr: account.address(&s.net, &Z), account, label: Label::Single(0), devices: vec![d], notes: vec![] }
    }
    pub fn shared(s: &Setting, seed: u64, t: u64, members: u64) -> Wallet {
        let (mut devices, label): (Vec<Device>, W) =
            ((0..members).map(|i| Device::new([seed, i, 0, 0])).collect(), num(1 + 256 * seed));
        let keys: Vec<_> = devices.iter().map(Device::keys).collect();
        let account = shared(&s.net, &keys.iter().collect::<Vec<_>>(), label, t);
        let label = Label::Shared(label);
        devices.sort_by_cached_key(|d| account.policy.seats.iter().position(|x| *x == d.seat(s, label)));
        Wallet { kind: Kind::Shared, addr: account.address(&s.net, &Z), account, label, devices, notes: vec![] }
    }
    pub fn mint(&mut self, s: &Setting, rng: &mut Rng, v: u64) -> Mint {
        let id = rng.word();
        let note = Note { pk: self.addr.pk, v, psi: Mint::psi(&s.net, &id), rcm: rng.word() };
        self.notes.push(note);
        Mint { id, kappa: note.kappa(&s.net), v }
    }
    /// A plan that spends one note, pays 1 to each of n outputs of the payee, and returns the rest.
    pub fn plan(&mut self, s: &Setting, rng: &mut Rng, payee: W, n: usize, till: u64) -> File {
        let note = self.notes.remove(0);
        let mut outputs: Vec<_> = (0..n).map(|_| (payee, 1, rng.word())).collect();
        outputs.push((self.addr.pk, note.v - n as u64 - 10, rng.word()));
        let memo = (0..60).map(|_| rng.word()).collect();
        let spends = vec![(note, self.addr)];
        let rq = Request { spends, outputs, cap: 10, change: self.addr.pk, till, memo, fill: true, ..Default::default() };
        File::new(s, self.kind, Some(&self.account), &rq, rng.word()).expect("a funded request")
    }
    /// The reply of the device at a seat.
    pub fn approve(&self, s: &Setting, rng: &mut Rng, file: &mut File, seat: usize) -> (usize, KeyProof) {
        let rq = file.request(s, seat, rng.word());
        (seat, self.devices[seat].approve(s, self.label, &self.account, &rq, rng.word()).expect("the device approves"))
    }
}

/// A plan without shielded inputs, which moves v from a transparent section, named by its digest and coin, to a payee.
pub fn shielding(s: &Setting, rng: &mut Rng, payee: W, (lane, coin, v): (W, W, u64), till: u64) -> File {
    let outputs = vec![(payee, v - 10, rng.word())];
    let rq = Request { outputs, vbal: -(v as i64), cap: 10, change: payee, till, coin, lane, fill: true, ..Default::default() };
    File::new(s, Kind::OnePlan, None, &rq, rng.word()).unwrap()
}

pub fn borrowed(replies: &[(usize, KeyProof)]) -> Vec<(usize, &KeyProof)> {
    replies.iter().map(|r| (r.0, &r.1)).collect()
}

/// A chain whose first block mints n notes of 1,000 to each wallet, followed by three empty blocks.
pub fn genesis(s: &Setting, rng: &mut Rng, wallets: &mut [&mut Wallet], n: usize) -> Chain {
    let mut chain = Chain::genesis(&s.net);
    let mints = wallets.iter_mut().flat_map(|w| (0..n).map(|_| w.mint(s, rng, 1000)).collect::<Vec<_>>()).collect();
    chain.push(&s.net, &Block { packs: vec![], mints });
    (0..3).for_each(|_| chain.push(&s.net, &Block::default()));
    chain
}

impl<P: Prover> Host<'_, P> {
    /// The value steps of the version at the anchor of length l.
    pub fn value(&mut self, chain: &Chain, file: &File, l: u64, fee: u64) -> Option<(Body, Anchor, Vec<Stage<P::Object>>)> {
        let (net, a) = (&self.s.net, chain.anchors[l as usize]);
        let body = file.plan.body(net, a.e, fee);
        let value = self.steps.prove_value(&file.plan, &body, &a, &|cm| chain.path(net, cm, l), &chain.epochs, None)?;
        let stages = self.stages(&body, &a, value)?;
        Some((body, a, stages))
    }
    /// A version from all replies: value steps, links, release.
    pub fn pay(
        &mut self,
        chain: &Chain,
        file: &mut File,
        l: u64,
        fee: u64,
        replies: &[(usize, KeyProof)],
    ) -> Option<Version<P::Object>> {
        let (body, a, stages) = self.value(chain, file, l, fee)?;
        let replies = borrowed(replies);
        let link = self.finish(file, &body, &a, stages, if file.linked() { &[] } else { &replies })?;
        self.release(file, &body, &link, &replies)
    }
}
