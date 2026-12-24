//! What tests with cheaters need: the places of values in messages, the state of a cheater's own run, and the rules
//! that change drawn values.
use crate::Abort;
use crate::family::Family;
use crate::fp::P;
use crate::fq::F;
use crate::hash::Digest;
use crate::k::K;
use crate::keys::Keys;
pub use crate::lam::Lam;
use crate::prime::Six;
use crate::program::Check;
use crate::program::Folds;
use crate::program::Kind;
use crate::program::Place;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Ring;
use crate::program::Wire;
use crate::rule;
use crate::run::Run;
pub use crate::store::Data;
use crate::store::Store;
use core::cell::Cell;
use core::ops::Range;

thread_local! {
    static VERSION: Cell<u8> = const { Cell::new(crate::keys::VERSION) };
}

/// The version that this thread plays.
pub(crate) fn version() -> u8 {
    VERSION.get()
}

/// Runs calls as a build of another version, from 1 to 16, would run them.
pub fn as_version<T>(version: u8, calls: impl FnOnce() -> T) -> T {
    assert!((1..=16).contains(&version));
    let before = VERSION.replace(version);
    let out = calls();
    VERSION.set(before);
    out
}

/// The places and wires of one dealer's link.
pub struct Dealer {
    /// The dealer.
    pub owner: usize,
    /// nu and the bits of N, for its first modulus.
    pub nu: (Wire, Wire),
    /// The note of the e_t.
    pub gaps: Place,
    /// The bits of the quotients.
    pub quotients: Wire,
    /// The same four for its last modulus.
    pub short: (Wire, Wire, Place, Wire),
    /// The depth of the tree.
    pub depth: usize,
    /// The list.
    pub list: Place,
    /// The wires of the claims A B = c and of the last claim.
    pub rows: (Wire, Wire),
}

impl Plan {
    /// The place that gives an input or kept wire.
    pub fn place_of(&self, w: Wire) -> Place {
        Place(self.steps.iter().position(|s| s.out == Some(w)).expect("a place"))
    }

    /// The place that gives a public vector.
    pub fn place_of_public(&self, p: Public) -> Place {
        Place(self.steps.iter().position(|s| s.public == Some(p) || s.voids == Some(p)).expect("a place"))
    }

    /// The mask, the wire and the public vector of a place.
    pub fn parts_of(&self, p: Place) -> (Option<Wire>, Option<Wire>, Option<Public>) {
        (self.steps[p.0].mask, self.steps[p.0].out, self.steps[p.0].public)
    }

    /// The bytes of a place in the message of sender j.
    pub fn sent_at(&self, p: Place, j: usize) -> Range<usize> {
        let sent = |i: &usize| (self.steps[*i].senders >> j & 1) as usize * self.steps[*i].sent();
        let before: usize = self.rounds[self.round(p) - 1].iter().filter(|i| **i < p.0).map(sent).sum();
        let from = before + self.bundled(self.round(p));
        from..from + sent(&p.0)
    }

    /// The bytes of a place in the reply to target v.
    pub fn reply_at(&self, p: Place, v: usize) -> Range<usize> {
        let from = self.rounds[self.round(p) - 1]
            .iter()
            .filter(|i| **i < p.0)
            .map(|i| self.steps[*i].replied(v))
            .sum();
        from..from + self.steps[p.0].replied(v)
    }

    /// The round whose coins give the weights of the rows.
    pub fn weighed(&self) -> usize {
        self.weighed
    }

    /// The places of the levels of a check ring, its block counts, and x_0 with the place of Open.
    pub fn levels(&self, ring: Ring) -> (Vec<Place>, Vec<usize>, Option<(Wire, Place)>) {
        let folds = self.folds.iter().find(|f| f.ring == ring).expect("a ring of the check");
        (folds.levels.clone(), folds.blocks.clone(), folds.last)
    }

    /// The places of Open of a check ring that folds on slots.
    pub fn opens(&self, ring: Ring) -> Vec<Place> {
        let folds = self.folds.iter().find(|f| f.ring == ring).expect("a ring of the check");
        folds.by_slot.iter().map(|x| x.opens).collect()
    }

    /// What levels gives, for a check of a run, with the round whose coins give the weights in front.
    #[allow(clippy::type_complexity)]
    pub fn levels_of(&self, c: Check, ring: Ring) -> (usize, Vec<Place>, Vec<usize>, Option<(Wire, Place)>) {
        let folds = self.checks[c.0].folds.iter().find(|f| f.ring == ring).expect("a ring of the check");
        (folds.weighed, folds.levels.clone(), folds.blocks.clone(), folds.last)
    }

    /// The bytes of the sums of a Verdict in the reply to target v in round r of a run.
    pub fn verdict_at(&self, r: usize, v: usize) -> Range<usize> {
        self.replied(r, v) - self.tail(r)..self.replied(r, v)
    }

    /// The blinds of a check ring.
    pub fn blinds(&self, ring: Ring) -> Wire {
        self.folds.iter().find(|f| f.ring == ring).expect("a ring of the check").blinds
    }

    /// The number of the first weight over K of the line whose rows give this wire, or read it as their linear part.
    pub fn weight_of(&self, w: Wire) -> usize {
        let (folds, mut at) = (&self.folds[0], 0);
        for line in folds.small.iter().chain(&folds.whole).map(|&i| &self.lines[i]) {
            if line.wire == Some(w) || (line.wire.is_none() && line.form.linear == Some(w)) {
                return at;
            }
            at += if line.ring == Ring::Bit { line.groups(256) } else { line.count };
        }
        panic!("no line has this wire")
    }

    /// The places of the two opened coins.
    pub fn coins(&self) -> [Place; 2] {
        self.link.as_ref().expect("a link").coins
    }

    /// The dealers of the link.
    pub fn dealers(&self) -> Vec<Dealer> {
        let of = |d: &crate::program::Dealer| Dealer {
            owner: d.owner,
            nu: (d.sums[0].nu, d.sums[0].nu_bits),
            gaps: d.sums[0].gaps,
            quotients: d.sums[0].quotients,
            short: d.sums.last().map(|s| (s.nu, s.nu_bits, s.gaps, s.quotients)).expect("sums"),
            depth: d.depth,
            list: d.list,
            rows: (d.claims, d.last),
        };
        self.link.as_ref().expect("a link").dealers.iter().map(of).collect()
    }
}

impl Keys {
    /// Keys of holder j with the seeds that these cheaters hold. Other seeds, pair and cover keys are zeros.
    pub fn shadow(family: &Family, cheaters: &[&Keys], j: usize) -> Keys {
        let (terms, name, pairs) = (cheaters[0].terms, cheaters[0].name, vec![[0; 32]; cheaters[0].terms.n]);
        let (sets, crews, tag) = crate::keys::lists(&terms, Some(family), j);
        let seeds =
            sets.iter().map(|u| cheaters.iter().find_map(|c| c.seed(*u)).unwrap_or([0; 32])).collect();
        Keys {
            terms,
            me: j,
            name,
            pairs,
            sets,
            seeds,
            covers: vec![[0; 32]; crews.len()],
            crews,
            tag,
            origin: crate::keys::Origin::Run,
            salt: [0; 64],
            #[cfg(feature = "sealed")]
            seal: None,
        }
    }
}

impl Run {
    /// Runs the engine's own steps before a message, so that a cheater can change their results before send.
    pub fn prepare_only(&mut self) -> Result<(), Abort> {
        self.prepare()
    }

    /// The digest of the view.
    pub fn digest(&self) -> Digest {
        self.g
    }

    /// The sum that Join expects, or the message of Verdict that the party keeps.
    pub fn kept(&self) -> &[u8] {
        &self.kept
    }

    /// Makes a dealer carry a false start down its tree, and with true fit one part to a coin.
    pub fn lie_in_tree(&mut self, fit: bool) {
        self.link.as_mut().expect("a link").lie = Some(fit);
    }

    /// The points of the tested wires of each ring, once Verdict was sent.
    pub fn tested_points(&self) -> &[Data] {
        &self.tested
    }

    /// The points of a wire.
    pub fn points_mut(&mut self, w: Wire) -> &mut Data {
        &mut self.store.points[w.0]
    }

    /// The values of a wire.
    pub fn values_mut(&mut self, w: Wire) -> &mut Data {
        &mut self.store.values[w.0]
    }

    /// What was handed in for a place.
    pub fn handed_mut(&mut self, p: Place) -> &mut Data {
        &mut self.store.handed[p.0]
    }

    /// A public vector, to change it.
    pub fn public_mut(&mut self, p: Public) -> &mut Data {
        &mut self.store.publics[p.0]
    }

    /// A public vector of any ring.
    pub fn public(&self, p: Public) -> &Data {
        self.store.public(p)
    }
}

/// Sets lane i of a vector of whole values to lane from(i), or to a constant where from gives None.
fn reset(data: &mut Data, from: impl Fn(usize) -> Option<usize>, constant: u32) {
    match data {
        Data::K(x) => {
            *x = (0..x.len()).map(|i| from(i).map_or(K::node(constant as usize), |j| x[j])).collect()
        }
        Data::F(x) => *x = (0..x.len()).map(|i| from(i).map_or(F::embed(constant), |j| x[j])).collect(),
        Data::P(x) => *x = (0..x.len()).map(|i| from(i).map_or(P::embed(constant), |j| x[j])).collect(),
        Data::Six(x) => {
            let fixed = Six([constant as u64, 0, 0, 0, 0, 0]);
            *x = (0..x.len()).map(|i| from(i).map_or(fixed, |j| x[j])).collect()
        }
        Data::Large(x) => {
            let one = crate::large::Six::embed(constant as u64);
            *x = (0..x.len()).map(|i| from(i).map_or(one, |j| x[j])).collect()
        }
        Data::L(x) => {
            let fixed = Lam(core::array::from_fn(|a| if a == 0 { constant as u64 } else { 0 }));
            *x = (0..x.len()).map(|i| from(i).map_or(fixed, |j| x[j])).collect()
        }
        _ => {}
    }
}

/// Without LAST_MASK x_0 is zero, and without LOOSE_MASKS all values of a loose place share one mask.
pub(crate) fn spoil_masks(plan: &Plan, store: &mut Store, without: u64) {
    let all = plan.folds.iter().flat_map(|f| f.by_slot.iter().map(|x| (x.mask, x.opens)).chain(f.last));
    for (mask, _) in all.filter(|_| without & rule::LAST_MASK != 0) {
        reset(&mut store.points[mask.0], |_| None, 0);
    }
    for step in plan.steps.iter().filter(|_| without & rule::LOOSE_MASKS != 0) {
        if let (Kind::Loose(_), Some(mask)) = (step.kind, step.mask) {
            reset(&mut store.points[mask.0], |_| Some(0), 0);
        }
    }
}

/// Without BLINDS each blind is one, and the other rules let targets, wires or slots share a blind.
pub(crate) fn spoil_blinds(plan: &Plan, store: &mut Store, without: u64) {
    spoil_these(&plan.folds, store, without);
}

pub(crate) fn spoil_these(folds: &[Folds], store: &mut Store, without: u64) {
    for f in folds.iter().filter(|f| !f.by_slot.is_empty()) {
        spoil_these(&(0..f.by_slot.len()).map(|k| f.of_slot(k)).collect::<Vec<_>>(), store, without);
    }
    // The slots hold the common blinds from the same pieces. Those of the next target serve all Opens.
    for claim in folds.iter().filter(|f| f.alone && without & (rule::BLIND_WIRE | rule::SLOT_BLINDS) != 0) {
        let (all, next) = (store.point(claim.further[0]), (without & rule::SLOT_BLINDS != 0) as usize);
        store.points[claim.blinds.0] = match all {
            Data::K(x) => Data::K([&x[next..], &x[..next]].concat()),
            Data::F(x) => Data::F([&x[next..], &x[..next]].concat()),
            _ => Data::L([&all.l()[next..], &all.l()[..next]].concat()),
        };
    }
    for (folds, wire) in folds.iter().flat_map(|f| f.further.iter().chain([&f.blinds]).map(move |w| (f, w))) {
        let (blinds, n) = (&mut store.points[wire.0], folds.tested);
        if without & rule::BLINDS != 0 {
            reset(blinds, |_| None, 1);
        }
        if without & rule::BLIND_TARGET != 0 {
            reset(blinds, |i| Some(i % n), 0);
        }
        if without & rule::BLIND_WIRE != 0 {
            reset(blinds, |i| Some(i - i % n), 0);
        }
    }
}

/// Without BLINDS each blind of a firm check is one.
#[cfg(feature = "firm")]
pub(crate) fn spoil_tally(plan: &Plan, check: usize, store: &mut Store, without: u64) {
    for test in plan.tallies()[check].tests.iter().filter(|_| without & rule::BLINDS != 0) {
        let all =
            test.rows.iter().chain(&test.gap).flatten().copied().chain(test.lasts.iter().map(|l| l.blind));
        all.for_each(|w| reset(&mut store.points[w.0], |_| None, 1));
    }
}

#[cfg(feature = "firm")]
impl Plan {
    /// The bytes in the message of sender j of the vector that carries a place of a firm plan.
    pub fn carried_at(&self, p: Place, j: usize) -> Range<usize> {
        use crate::program::firm::Carry;
        let loads = self.loads(self.round(p));
        let holds = |l: &crate::program::firm::Load| match &l.carry {
            Carry::Packed(steps) => steps.iter().any(|s| s.0 == p.0),
            Carry::Plain(at) | Carry::Bare(at) | Carry::List(at) => *at == p.0,
        };
        let at = loads.iter().position(holds).expect("a vector");
        let from = self.load_at(&loads, at, j);
        from..from + (loads[at].senders >> j & 1) as usize * loads[at].bytes
    }

    /// All places of a round.
    pub fn places_in(&self, r: usize) -> Vec<Place> {
        self.rounds[r - 1].iter().map(|&i| Place(i)).collect()
    }

    /// Bytes of the commit or reveal that ends a message of a round, and of the end of its reply.
    pub fn tail_bytes(&self, r: usize) -> (usize, usize) {
        self.tails(r)
    }

    /// The round of the commit of a check, and for each ring its block counts and the slots of Open.
    #[allow(clippy::type_complexity)]
    pub fn tally_of(&self, check: usize) -> (usize, Vec<(Ring, Vec<usize>, Vec<usize>)>) {
        let c = &self.tallies()[check];
        let of = |t: &crate::program::firm::Test| {
            (t.ring, t.blocks.clone(), t.lasts.iter().map(|l| l.slot).collect())
        };
        (c.commit, c.tests.iter().map(of).collect())
    }
}
