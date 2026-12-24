//! A list at a signer.
use crate::Abort;
use crate::forms;
use crate::forms::Both;
use crate::forms::Enrolled;
use crate::hand;
use crate::key::Record;
use crate::rule;
use crate::streams;
use crate::streams::Label;
use crate::view;
use crate::view::Name;
use frazil::profile::PLACES;
use moulin_core::pick::OffsetTable;
use moulin_core::pick::Pick;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::large;
use seed_engine::wire;
use zeroize::Zeroizing;

/// What all steps read.
pub struct Lasting {
    pub record: Record,
    pub table: OffsetTable,
    pub layer: Zeroizing<Vec<Key>>,
    pub me: usize,
    pub without: u64,
}

/// An attempt, with all that is public.
pub struct Attempt {
    pub w: Vec<u16>,
    pub d: Digest,
    pub shown: Vec<u8>,
}

/// The last step at a position.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Step {
    Listed,
    Masked,
    Opened,
    Answered,
}

/// A position. The list holds its items until it ends, and then drops or frees them.
pub struct Position {
    pub names: [Name; 2],
    /// The turns of both batches.
    pub turns: [usize; 2],
    pub attempt: Box<Attempt>,
    pub step: Step,
    pub shown: Option<u8>,
    pick: Option<Pick>,
    view: Digest,
    kit: [Both; 2],
}

impl Position {
    pub fn new(names: [Name; 2], turns: [usize; 2], attempt: Box<Attempt>) -> Position {
        let kit = [Both::default(), Both::default()];
        Position { names, turns, attempt, step: Step::Listed, shown: None, pick: None, view: [0; 64], kit }
    }
}

/// The record of a list.
pub struct List {
    pub coin: Name,
    pub turn: usize,
    pub commitments: Vec<u8>,
    /// The numbers of the signers among all parties.
    pub signers: Vec<usize>,
    pub mu: Digest,
    pub first: Digest,
    /// The seeds after kid and the name of the coin.
    pub seeds: Option<Vec<u8>>,
    pub key: Enrolled,
    pub positions: Vec<Position>,
}

impl Lasting {
    pub fn holds(&self, rule: u64) -> bool {
        rule::holds(self.without, rule)
    }

    /// Adds the parts of the tokens and of the wrap that it has with keeper a at place k.
    fn kept(&self, name: &Name, k: usize, a: usize, x: &mut Both) {
        let (long, short) = (&mut x.p[6 * k..6 * k + 6], &mut x.k[2 * k..2 * k + 2]);
        streams::tokens(&self.layer[a], name, (a, self.me), self.without, long, short);
        if self.holds(rule::WRAPS) {
            let mut s = streams::stream(&self.layer[a], &Label::Hand(*name), streams::WRAP, a, self.me);
            streams::mix_k(&mut s, &mut x.k);
        }
    }

    /// Whether Respond may follow this step.
    fn responds(&self, step: Step) -> bool {
        step == Step::Answered || (step == Step::Opened && !self.holds(rule::RESPOND_AFTER))
    }

    /// The shares of the wires (side 0) or products (side 1) of a kit under the turn of its batch.
    fn kit(&self, kit: &Name, turn: usize, side: usize) -> Both {
        let (p, own) = (&self.record.profile, (&self.layer[..], self.me));
        let (label, slot) =
            (Label::Hand(Name { index: kit.index / p.slots(), ..*kit }), kit.index % p.slots());
        if side == 0 {
            let senders = p.senders(turn, kit.index / p.slots());
            hand::shares(p, own, (&label, streams::WIRES), &senders, slot, p.wires())
        } else {
            hand::shares(p, own, (&label, streams::PRODUCTS), &p.arc(0, p.m), slot, p.products())
        }
    }
}

impl List {
    /// Adds the pads among the signers.
    fn pad(&self, s: &Lasting, (d, step, i): (&Digest, u8, usize), x: &mut Both, long: &mut [u32]) {
        let d = if s.holds(rule::DIGEST) { d } else { &[0; 64] };
        for k in 0..self.signers.len() {
            let (l, low) = (self.signers[k], s.me < self.signers[k]);
            if l != s.me {
                let ends = if low { [s.me as u8, l as u8] } else { [l as u8, s.me as u8] };
                let mut pad = hash::prf(&s.layer[l], "frazil-outside/pad", &[d, &[step, i as u8], &ends]);
                streams::mix_p(&mut pad, &mut x.p, low);
                streams::mix_k(&mut pad, &mut x.k);
                streams::mix_q(&mut pad, long, low);
            }
        }
    }

    /// The parts of the seeds.
    pub fn start(&self, s: &Lasting, out: &mut Vec<u8>) {
        let keepers = s.record.profile.keepers_of(self.turn, self.coin.index);
        let (mut x, label) = (Both::zeros([0, keepers.len()]), Label::Hand(self.coin));
        for i in 0..keepers.len() {
            let mut part = streams::stream(&s.layer[keepers[i]], &label, streams::SEED, keepers[i], s.me);
            streams::mix_k(&mut part, &mut x.k[i..i + 1]);
        }
        self.pad(s, (&self.first, view::LIST, 0), &mut x, &mut []);
        hand::put(&x, out);
    }

    /// The reply to List.
    pub fn seeds(&mut self, s: &Lasting, told: &[u8]) -> Result<(), Abort> {
        let (keepers, mut good) = (s.record.profile.keepers_of(self.turn, self.coin.index), true);
        if self.seeds.is_some() {
            return Err(Abort::Order);
        }
        for i in 0..keepers.len() {
            let want = streams::commit(&s.record.kid, &self.coin, keepers[i], &told[32 * i..32 * (i + 1)]);
            good &= want == self.commitments[64 * i..64 * (i + 1)];
        }
        good |= !s.holds(rule::COIN_TEST);
        if good || !s.holds(rule::PASSED) {
            self.seeds = Some(view::coin(&s.record, &self.coin, told));
        }
        if good { Ok(()) } else { Err(Abort::Test) }
    }

    /// Whether Mask is due at position i.
    fn masks(&self, i: usize) -> bool {
        self.positions[i].step == Step::Listed && (i == 0 || self.positions[i - 1].step != Step::Listed)
    }

    pub fn mask(&mut self, s: &Lasting, i: usize, out: &mut Vec<u8>) -> Result<(), Abort> {
        let (p, at) = (&s.record.profile, &self.positions[i]);
        let Some(seeds) = &self.seeds else { return Err(Abort::Order) };
        if !self.masks(i) {
            return Err(Abort::Order);
        }
        let (keys, view) = ((&s.record.group, &s.table), (&self.mu, &seeds[..], &self.first));
        #[cfg(feature = "lab")]
        let pick = |k, v, i, w| frazil::view::picked(k, v, i, w).filter(|_| s.holds(rule::PICK) || i != 1);
        #[cfg(not(feature = "lab"))]
        use frazil::view::picked as pick;
        let Some(picked) = pick(keys, view, i, &at.attempt.w) else { return Err(Abort::Test) };
        let wires = s.kit(&at.names[1], at.turns[1], 0);
        let senders = p.senders(at.turns[0], at.names[0].index);
        let u = hand::round(p, (&s.layer, s.me), &at.names[0], &senders, 1);
        let (mut x, d) = (Both::zeros([1, 0]), view::masked(&self.first, i, &picked.pick));
        x.p[0] = forms::mask(&picked.pick, &u, &self.key, &wires);
        self.pad(s, (&d, view::MASK, i), &mut x, &mut []);
        let at = &mut self.positions[i];
        (at.step, at.pick, at.view, at.kit[0]) = (Step::Masked, Some(picked.pick), d, wires);
        hand::put(&x, out);
        Ok(())
    }

    pub fn open(&mut self, s: &Lasting, i: usize, told: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (p, d, at) = (&s.record.profile, large::take(told, 1)?[0], &mut self.positions[i]);
        let (Some(pick), Step::Masked) = (&at.pick, at.step) else { return Err(Abort::Order) };
        at.kit[1] = s.kit(&at.names[1], at.turns[1], 1);
        let u = hand::round(p, (&s.layer, s.me), &at.names[0], &p.arc(0, p.m), 4);
        let mut x = forms::open(p, pick, d, &u, &self.key, &at.kit);
        (at.step, at.view) = (Step::Opened, view::told(view::OPEN, &at.view, told));
        self.pad(s, (&self.positions[i].view, view::OPEN, i), &mut x, &mut []);
        hand::put(&x, out);
        Ok(())
    }

    /// Whether Answer is due at position i.
    fn answers(&self, s: &Lasting, i: usize) -> bool {
        let after = i == 0 || self.positions[i - 1].shown == Some(0) || !s.holds(rule::ORDER);
        self.positions[i].step == Step::Opened && after
    }

    pub fn answer(&mut self, s: &Lasting, i: usize, told: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (p, e, at) = (&s.record.profile, hand::take(told, [4, 1])?, &self.positions[i]);
        if !self.answers(s, i) {
            return Err(Abort::Order);
        }
        let (name, mut x) = (at.names[0], forms::answer(p, &e, &at.kit));
        let keepers = p.keepers_of(at.turns[0], name.index);
        for k in 0..keepers.len() {
            s.kept(&name, k, keepers[k], &mut x);
        }
        self.pad(s, (&view::told(view::ANSWER, &at.view, told), view::ANSWER, i), &mut x, &mut []);
        let at = &mut self.positions[i];
        (at.step, at.kit) = (Step::Answered, [Both::default(), Both::default()]);
        hand::put(&x, out);
        Ok(())
    }

    pub fn respond(&self, s: &Lasting, i: usize, out: &mut Vec<u8>) -> Result<(), Abort> {
        let at = &self.positions[i];
        let Some(pick) = &at.pick else { return Err(Abort::Order) };
        if !s.responds(at.step) {
            return Err(Abort::Order);
        }
        let keepers = s.record.profile.keepers_of(at.turns[0], at.names[0].index);
        let (mut z, label) = (Zeroizing::new(vec![0; PLACES[0]]), Label::Hand(at.names[0]));
        forms::respond(pick, &self.key.s1, &mut z);
        for k in 0..keepers.len() {
            let mut mask = streams::stream(&s.layer[keepers[k]], &label, streams::LONG, keepers[k], s.me);
            streams::mix_q(&mut mask, &mut z, true);
        }
        self.pad(s, (&at.view, view::RESPOND, i), &mut Both::default(), &mut z);
        ct::open_slice(&z);
        wire::put_values(out, &z, 23);
        Ok(())
    }

    pub fn show(&mut self, s: &Lasting, i: usize, told: &[u8]) -> Result<(), Abort> {
        let (at, b, mut good) = (&mut self.positions[i], told[0] as usize, true);
        if at.step != Step::Answered || at.shown.is_some() || b > 1 {
            return Err(Abort::Order);
        }
        let keepers = s.record.profile.keepers_of(at.turns[0], at.names[0].index);
        let tokens = hand::take(&told[1..], [0, keepers.len()])?;
        for k in 0..keepers.len() {
            let want = streams::show(&s.record.kid, &at.names[0], keepers[k], b, &tokens.k[k]);
            good &= hash::same(&want, &at.attempt.shown[64 * k + 32 * b..][..32]);
        }
        if !good && s.holds(rule::SHOWING) {
            return Err(Abort::Test);
        }
        at.shown = Some(b as u8);
        Ok(())
    }
}
