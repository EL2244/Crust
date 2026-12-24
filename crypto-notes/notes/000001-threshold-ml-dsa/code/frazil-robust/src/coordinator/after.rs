//! The steps on a held list: sums and points of a response, and the dispute.
use super::Blame;
use super::Coordinator;
use super::Got;
use super::Job;
use super::Turn;
use super::body;
use super::bytes;
use super::led;
use super::run::Run;
use super::trial::Exhibit;
use super::trial::Then;
use crate::Group;
use crate::Profile;
use crate::case;
use crate::certificate;
use crate::letter;
use crate::story;
use crate::story::Bunch;
use crate::story::Open;
use crate::story::Quarrel;
use crate::watch::Inquiry;
use frazil::profile::PLACES;
use frazil::view;
use seed_engine::Set;
use seed_engine::firm::Data;
use seed_engine::firm::Fault;
use seed_engine::firm::account::Sheet;
use seed_engine::firm::account::summarize;
use seed_engine::firm::claims::Tag;
use seed_engine::firm::fit;
use seed_engine::firm::sketch;
use seed_engine::firm::spot::Signed;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::large::Six;
use seed_engine::program::Ring;
use seed_engine::program::members;
use seed_engine::wire;

/// (Z1): its bytes, the sums by holder, the points of (Z2) by holder if it is the second one, and the events so far.
pub struct Sums {
    late: [u8; 32],
    sums: Vec<Vec<F>>,
    places: Vec<Vec<u32>>,
    pub blame: Blame,
}

/// What the answers of a round serve.
pub enum Stage {
    Lanes(Sums),
    Places(Blame),
    Dispute(Quarrel),
    /// The ends of a pair, the ring and their sketches.
    Signs(Quarrel, (usize, usize), usize, [Vec<u8>; 2]),
    Pair(Quarrel, usize, Vec<Signed>, Vec<u8>),
}

fn rank(set: Set, j: usize) -> usize {
    (set & ((1 << j) - 1)).count_ones() as usize
}

/// The ends of a pair, a ring and both sketches.
type Apart = ((usize, usize), usize, [Vec<u8>; 2]);

/// The signers with the ranks a < b, if their sketches in a ring differ.
fn differ(all: &[usize], (ring, a, b): (usize, usize, usize), got: &Got) -> Option<Apart> {
    let (each, from) = (story::SKETCH_BYTES[ring], 32 * (all.len() - 1) * ring);
    let first = &bytes(got, all[a])[from + each * (b - 1)..][..each];
    let second = &bytes(got, all[b])[from + each * a..][..each];
    if *first == *second {
        return None;
    }
    Some(((all[a], all[b]), ring, [first.to_vec(), second.to_vec()]))
}

/// The first pair whose sketches differ, among answers that all hold their sketches.
fn apart(all: &[usize], rings: usize, got: &Got) -> Option<Apart> {
    let (count, mut out) = (all.len(), None);
    for k in 0..rings * count * count {
        let (ring, a, b) = (k / (count * count), k / count % count, k % count);
        if a < b && out.is_none() {
            out = differ(all, (ring, a, b), got);
        }
    }
    out
}

/// Puts a part before those that are owed.
fn put_first(owed: &mut Vec<(u8, Vec<u8>)>, kind: u8, body: Vec<u8>) {
    let mut parts = vec![(kind, body)];
    parts.append(owed);
    *owed = parts;
}

/// Whether an answer to List came in another length.
fn torn(answer: &Option<Vec<u8>>) -> bool {
    match answer {
        Some(x) => x.len() != 64,
        None => false,
    }
}

/// Appends the sums of an answer to (Z1) that are well formed.
fn take_sums(x: &[u8], lanes: usize, sums: &mut Vec<F>) {
    for s in 0..if x.len() == 32 * lanes { lanes } else { 0 } {
        if let Ok(sum) = wire::take_f(&x[32 * s..32 * s + 32]) {
            sums.push(sum);
        }
    }
}

/// The sums over the lanes less those over the bundles, at holder j.
fn gap(p: &Profile, j: usize, sums: &[F], (weights, bundles): (&[F], &[u32])) -> F {
    let mut out = F::ZERO;
    for s in 0..p.lanes() {
        out = out.plus(&sums[s].scale(view::lane_weight(p, s, j)));
    }
    for t in 0..bundles.len() {
        out = out.minus(&weights[t].scale(bundles[t]));
    }
    out
}

/// The points in an answer to (Z2).
fn points(answer: &Option<Vec<u8>>) -> Option<Vec<u32>> {
    let Some(x) = answer else { return None };
    wire::take_residues(x, PLACES[0]).ok()
}

/// Writes the values of lane s.
fn put_lane(values: &mut [u32], lanes: usize, s: usize, there: &[u32]) {
    for t in 0..(PLACES[0] - s).div_ceil(lanes) {
        values[lanes * t + s] = there[lanes * t + s];
    }
}

/// The body of (D1) for the signer with rank j.
fn call(run: &Run, q: &Quarrel, j: usize) -> Vec<u8> {
    if q.height > 0 {
        body(&run.coin, &[q.height as u8], &q.dl, &run.signers[j].terms[q.height - 1].1)
    } else {
        body(&run.coin, &[0], &q.dl, &[])
    }
}

/// Appends a sketch modulo P, if it is well formed.
fn take_six(x: &[u8], out: &mut Vec<Six>) {
    if let Ok(sketch) = Six::decode(x) {
        out.push(sketch);
    }
}

/// The sketches that are well formed, in an answer that holds len bytes of them.
fn sketches(x: &[u8], (others, rings, len): (usize, usize, usize)) -> Open {
    let mut out = Open::default();
    for o in 0..if x.len() >= len { others } else { 0 } {
        out.k.push(K::decode(&x[32 * o..32 * o + 32]));
        if rings == 2 {
            take_six(&x[32 * others + Six::BYTES * o..][..Six::BYTES], &mut out.p);
        }
    }
    out
}

/// Whether an answer holds a point of a key and one of a mask.
fn pointed(answer: &Option<Vec<u8>>, ring: Ring) -> bool {
    match answer {
        Some(x) => x.len() >= 32 && Data::decode(ring, 1, &x[32..]).is_ok(),
        None => false,
    }
}

/// The answers of these holders that do, their senders and the others.
fn gather(got: &Got, all: &[usize], ring: Ring) -> (Vec<Vec<u8>>, Set, Blame) {
    let (mut answers, mut from, mut blame) = (Vec::new(), 0, Blame::default());
    for i in 0..all.len() {
        if pointed(&got[all[i]], ring) {
            from |= 1 << all[i];
            answers.push(bytes(got, all[i]).to_vec());
        } else {
            blame.fault(all[i], got[all[i]].is_some());
        }
    }
    (answers, from, blame)
}

/// The body of kind 17 before the signed sketches.
fn request(q: &Quarrel, ends: (usize, usize), ring: usize, count: usize) -> Vec<u8> {
    let mut out = vec![ends.0 as u8, ends.1 as u8, ring as u8];
    out.extend_from_slice(&q.d);
    out.push(q.height as u8);
    out.extend_from_slice(&q.dl);
    out.extend_from_slice(&(count as u16).to_le_bytes());
    out
}

impl Sums {
    /// Takes the answers of these holders, and gives the senders of whole ones, less the torn, with their points.
    fn take(&mut self, all: &[usize], (lanes, torn): (usize, Set), got: &Got) -> (Set, Vec<Data>) {
        let (mut from, mut points) = (0, Vec::new());
        for i in 0..all.len() {
            let j = all[i];
            take_sums(bytes(got, j), lanes, &mut self.sums[j]);
            if self.sums[j].len() == lanes && (torn >> j) & 1 == 0 {
                from |= 1 << j;
                points.push(Data::F(self.sums[j].clone()));
            } else {
                self.blame.fault(j, got[j].is_some());
            }
        }
        (from, points)
    }

    /// Whether what holder j has sent meets its sums.
    fn meets(&self, group: &Group, run: &Run, weights: &[F], j: usize) -> bool {
        if self.places.is_empty() {
            let bundles = &run.signers[rank(run.story.signers, j)].bundles;
            gap(&group.profile, j, &self.sums[j], (weights, bundles)) == F::ZERO
        } else {
            story::lane_sums(group, weights, &self.places[j]) == self.sums[j]
        }
    }

    /// Names those that miss, and gives the points of (Z2) of the others.
    fn test(&mut self, group: &Group, run: &Run, weights: &[F], all: &[usize]) -> Vec<Data> {
        let mut kept = Vec::new();
        for i in 0..all.len() {
            let j = all[i];
            let good = self.meets(group, run, weights, j);
            self.blame.named |= (!good as Set) << j;
            if (self.blame.any() >> j) & 1 == 0 && !self.places.is_empty() {
                kept.push(Data::Residues(self.places[j].clone()));
            }
        }
        kept
    }
}

/// What the answers to (D1) hold beside the sketches: the inquiry, the accounts by holder and the events.
struct Heard {
    inquiry: Inquiry,
    accounts: Got,
    blame: Blame,
}

impl Coordinator {
    pub(super) fn after(&mut self, run: Box<Run>, stage: Stage, got: &Got) -> Turn {
        match stage {
            Stage::Lanes(sums) => self.summed(run, sums, got),
            Stage::Places(blame) => self.placed(run, blame, got),
            Stage::Dispute(q) => self.sketched(run, &q, got),
            Stage::Signs(q, ends, ring, values) => self.signed(run, (q, ends, ring), values, got),
            Stage::Pair(q, ring, claims, request) => self.paired(&run, (&q, ring), (&claims, request), got),
        }
    }

    /// The showing of the accept key to each holder of a set, with further bytes.
    fn showings(run: &Run, to: Set, rest: &[u8]) -> Vec<Vec<u8>> {
        let (all, mut out, at) = (members(to), Vec::new(), [run.opened() as u8 - 1]);
        for i in 0..all.len() {
            out.push(body(&run.coin, &at, &run.signers[rank(run.story.signers, all[i])].accept, rest));
        }
        out
    }

    /// The first (Z1). The next list of the same signers starts beside it, unless one of them has malformed points.
    pub(super) fn lanes(&mut self, run: Box<Run>) -> Turn {
        let (to, mu) = (run.story.signers, run.mu);
        let next = if run.torn() == 0 { self.start(&mu, to) } else { None };
        let Some((next, entry)) = next else {
            return self.lanes_with(run, to, Vec::new(), Blame::default());
        };
        let late = ct::open(self.draw(&run.story.d()));
        let (all, sums) = (members(to), vec![Vec::new(); self.terms.n]);
        let bodies = Coordinator::showings(&run, to, &late);
        for i in 0..all.len() {
            put_first(&mut self.owed[all[i]], letter::LANES, bodies[i].clone());
        }
        self.beside = Some((next, Vec::new()));
        let z = Sums { late, sums, places: Vec::new(), blame: Blame::default() };
        self.send(Job::After(run, Stage::Lanes(z)), to, letter::LIST, &[entry])
    }

    /// Stops the list beside (Z1), and gives the senders of malformed answers to it.
    fn stop(&mut self) -> Set {
        let Some((run, got)) = self.beside.take() else { return 0 };
        let mut bad = 0;
        for j in 0..got.len() {
            bad |= (torn(&got[j]) as Set) << j;
        }
        self.end(&run, run.positions.len());
        self.erase(&run);
        bad
    }

    fn lanes_with(&mut self, run: Box<Run>, to: Set, places: Vec<Vec<u32>>, blame: Blame) -> Turn {
        let late = ct::open(self.draw(&run.story.d()));
        let (bodies, sums) = (Coordinator::showings(&run, to, &late), vec![Vec::new(); self.terms.n]);
        self.send(
            Job::After(run, Stage::Lanes(Sums { late, sums, places, blame })),
            to,
            letter::LANES,
            &bodies,
        )
    }

    /// The call for accounts on the sums of these holders. A refused case leaves rows missing, which proved tests.
    fn on_sums(&self, run: &Run, z: &Sums, from: Set) -> Inquiry {
        let (provers, at) = (members(from), run.opened() - 1);
        let mut out = Inquiry::new(from, led(0, &body(&run.coin, &[at as u8], &[], &[])));
        for i in 0..provers.len() {
            let of = (&self.group, &self.terms, provers[i]);
            let _ = out.add(case::lanes(of, &run.story, (at, &z.late), &z.sums[provers[i]]));
        }
        out
    }

    /// An answer names a signer with malformed points, since it has taken the showing.
    fn summed(&mut self, run: Box<Run>, mut z: Sums, got: &Got) -> Turn {
        let lanes = self.group.profile.lanes();
        let (from, points) = z.take(&members(self.asked), (lanes, run.torn()), got);
        if fit::fits(&self.terms, Ring::F, lanes, from, &points) {
            return self.tested(run, z, from);
        }
        z.blame.named |= self.stop();
        let inquiry = self.on_sums(&run, &z, from);
        self.summon(&[], inquiry, Then::Lanes(run, z))
    }

    /// Tests what these holders have sent against their true sums.
    pub(super) fn tested(&mut self, run: Box<Run>, mut z: Sums, from: Set) -> Turn {
        let (at, first) = (run.opened() - 1, z.places.is_empty());
        let weights =
            story::bundle_weights(&self.group, &run.story.sent_under(at).unwrap_or([0; 64]), at, &z.late);
        let kept = z.test(&self.group, &run, &weights, &members(from));
        if z.blame.any() == 0
            && let Some((next, got)) = self.beside.take()
        {
            self.erase(&run);
            return self.step(next, &got);
        }
        z.blame.named |= self.stop();
        let left = from & !z.blame.any();
        if !first {
            return self.decoded(&run, left, &kept, z.blame);
        }
        if z.blame.any() == 0 || left.count_ones() as usize <= self.group.profile.f {
            return self.dismiss(&run, z.blame);
        }
        let bodies = Coordinator::showings(&run, left, &[]);
        self.send(Job::After(run, Stage::Places(z.blame)), left, letter::PLACES, &bodies)
    }

    fn placed(&mut self, run: Box<Run>, mut blame: Blame, got: &Got) -> Turn {
        let (all, mut from, mut found) = (members(self.asked), 0, Vec::new());
        let mut places = vec![Vec::new(); self.terms.n];
        for i in 0..all.len() {
            match points(&got[all[i]]) {
                Some(values) => {
                    from |= 1 << all[i];
                    found.push(Data::Residues(values.clone()));
                    places[all[i]] = values;
                }
                None => blame.fault(all[i], got[all[i]].is_some()),
            }
        }
        if fit::fits(&self.terms, Ring::Residue, PLACES[0], from, &found) {
            self.decoded(&run, from, &found, blame)
        } else {
            self.lanes_with(run, from, places, blame)
        }
    }

    /// The values at all places, each in its lane.
    fn response(&self, from: Set, points: &[Data]) -> Vec<u32> {
        let (lanes, mut values) = (self.group.profile.lanes(), vec![0; PLACES[0]]);
        for s in 0..lanes {
            let there = fit::read(&self.terms, Ring::Residue, PLACES[0], from, points, fit::At::Slot(s + 1));
            put_lane(&mut values, lanes, s, there.residues());
        }
        values
    }

    /// The response from points that fit, and the end of the list.
    fn decoded(&mut self, run: &Run, from: Set, points: &[Data], blame: Blame) -> Turn {
        if from.count_ones() as usize <= self.terms.f {
            return self.dismiss(run, blame);
        }
        let Some(signature) = self.signature(run, &self.response(from, points)) else {
            return self.dismiss(run, blame);
        };
        self.erase(run);
        self.settle(blame);
        self.task = None;
        Turn::Signed(signature, self.rest())
    }

    /// (D1), at the last position whose bodies have all opened.
    pub(super) fn dispute(&mut self, run: Box<Run>) -> Turn {
        let (height, mut all, mut bodies) = (run.opened(), Vec::new(), Vec::new());
        let bunches = run.story.bunches(&self.group, height);
        for j in 0..run.signers.len() {
            run.open(&bunches, j).put(&mut all);
        }
        let q = Quarrel { d: run.story.d(), height, dl: hash::digest("frazil-robust/open", &[&all]) };
        for j in 0..run.signers.len() {
            bodies.push(call(&run, &q, j));
        }
        self.end(&run, run.positions.len());
        self.counts.disputes += 1;
        let to = run.story.signers;
        self.send(Job::After(run, Stage::Dispute(q)), to, letter::DISPUTE, &bodies)
    }

    /// The sender of a malformed account, which takes the last shadow. A missing account has no shadow.
    fn cut_one(&self, case: &[u8], shadows: &mut Vec<Sheet>, account: &Option<Vec<u8>>) -> Set {
        let Some(x) = account else { return 0 };
        let Some(rows) = shadows.pop() else { return 0 };
        match summarize(&self.roster, &self.group.kid, case, rows, x) {
            Err(Fault::Named(set)) => set,
            _ => 0,
        }
    }

    /// The senders of malformed accounts. The shadows are those of the accounts, rising.
    fn cut(&self, case: &[u8], mut shadows: Vec<Sheet>, accounts: &Got) -> Set {
        let mut out = 0;
        for k in 0..accounts.len() {
            out |= self.cut_one(case, &mut shadows, &accounts[accounts.len() - 1 - k]);
        }
        out
    }

    /// Reads the answer of signer j, which has the rank i.
    fn hear(
        &self,
        (run, q, bunches): (&Run, &Quarrel, &[Bunch]),
        (others, rings, len): (usize, usize, usize),
        (i, j, got): (usize, usize, &Got),
        heard: &mut Heard,
    ) {
        let (x, of) = (bytes(got, j), (&self.group, &self.terms, j));
        let sketches = sketches(x, (others, rings, len));
        if got[j].is_none() || sketches.k.len() + sketches.p.len() != rings * others {
            heard.blame.fault(j, got[j].is_some());
        } else if heard.inquiry.add(case::dispute(of, (&run.story, q), &run.open(bunches, i), &sketches)) {
            heard.accounts[j] = Some(x[len..].to_vec());
        }
    }

    /// The same for all signers, on sketches in this count of rings.
    fn hear_all(&self, (run, q, bunches): (&Run, &Quarrel, &[Bunch]), rings: usize, got: &Got) -> Heard {
        let (all, inquiry) = (members(run.story.signers), Inquiry::new(run.story.signers, Vec::new()));
        let mut out = Heard { inquiry, accounts: vec![None; self.terms.n], blame: Blame::default() };
        let (others, each) = (all.len() - 1, 32 + Six::BYTES * (rings - 1));
        for i in 0..all.len() {
            self.hear((run, q, bunches), (others, rings, others * each), (i, all[i], got), &mut out);
        }
        out
    }

    fn sketched(&mut self, mut run: Box<Run>, q: &Quarrel, got: &Got) -> Turn {
        let bunches = run.story.bunches(&self.group, q.height);
        let rings = 1 + (story::counts(&bunches)[1] > 0) as usize;
        let Heard { inquiry, accounts, blame } = self.hear_all((&run, q, &bunches), rings, got);
        let pair = if blame.any() == 0 { apart(&members(run.story.signers), rings, got) } else { None };
        if blame.any() == 0 && pair.is_none() {
            return self.proved(inquiry, Then::Dispute(run), &accounts);
        }
        run.cut = self.cut(&inquiry.case, inquiry.shadows, &accounts);
        let Some((ends, ring, values)) = pair else { return self.dismiss(&run, blame) };
        let bodies = [
            body(&run.coin, &[ends.1 as u8, ring as u8], &[], &[]),
            body(&run.coin, &[ends.0 as u8, ring as u8], &[], &[]),
        ];
        let job = Job::After(run, Stage::Signs(*q, ends, ring, values));
        self.send(job, 1 << ends.0 | 1 << ends.1, letter::SKETCH, &bodies)
    }

    /// The owners of tags that miss, once all sketches agree and all accounts hold.
    pub(super) fn by_tags(&self, run: &Run) -> Set {
        let mut out = run.missed;
        if let Some(shown) = run.shown {
            let b = (shown[1].count_ones() as usize > self.terms.f) as usize;
            out |= run.story.signers & !shown[b];
        }
        out
    }

    /// The sketch of an end with its signature, if this holds.
    fn claim(&self, by: usize, on: &Digest, values: &[u8], got: &Got) -> Option<Signed> {
        let Some(x) = &got[by] else { return None };
        if !self.roster.holds(Tag::Sketch, by, on, values, x) {
            return None;
        }
        Some(Signed { by, values: values.to_vec(), signature: x.clone() })
    }

    fn signed(
        &mut self,
        run: Box<Run>,
        (q, ends, ring): (Quarrel, (usize, usize), usize),
        values: [Vec<u8>; 2],
        got: &Got,
    ) -> Turn {
        let count = story::counts(&run.story.bunches(&self.group, q.height))[ring];
        let on = q.digest(&self.group.kid, ends, ring, count);
        let first = self.claim(ends.0, &on, &values[0], got);
        let second = self.claim(ends.1, &on, &values[1], got);
        let late = (first.is_none() as Set) << ends.0 | (second.is_none() as Set) << ends.1;
        let (Some(first), Some(second)) = (first, second) else {
            return self.dismiss(&run, Blame { named: 0, late });
        };
        let mut request = request(&q, ends, ring, count);
        first.put(&mut request);
        second.put(&mut request);
        let (to, bodies) = (self.group.profile.all() & !self.named, [request.clone()]);
        let job = Job::After(run, Stage::Pair(q, ring, vec![first, second], request));
        self.send(job, to, letter::PAIR, &bodies)
    }

    /// Files the call for a certificate on a false sketch.
    fn exhibit(
        &mut self,
        (run, q): (&Run, &Quarrel),
        (ends, ring): ((usize, usize), usize),
        claim: &Signed,
        request: &[u8],
    ) {
        let count = story::counts(&run.story.bunches(&self.group, q.height))[ring];
        let on = q.digest(&self.group.kid, ends, ring, count);
        let tail = sketch::certificate(1 << ends.0 | 1 << ends.1, &on, claim, &[]);
        let listed = (&run.mu, &run.coin, &run.digests[..]);
        let preface = certificate::preface((&run.story, &run.picks), listed, q, ring);
        let (head, body) = (led(2, &letter::join(&[preface, tail])), led(2, request));
        let rings = vec![Ring::K, story::RINGS[ring]];
        self.docket.push(Exhibit { body, head, tag: Tag::Point, on, rings });
    }

    /// The end that has signed this sketch, if it differs from the true one.
    fn compare(
        &mut self,
        (run, q): (&Run, &Quarrel),
        (ends, ring): ((usize, usize), usize),
        (claim, value): (&Signed, &[u8]),
        request: &[u8],
    ) -> Set {
        if claim.values[..] == *value {
            return 0;
        }
        if self.choice.certify {
            self.exhibit((run, q), (ends, ring), claim, request);
        }
        1 << claim.by
    }

    /// The ends whose sketches are false, and the holders whose points are off.
    fn opened(
        &mut self,
        (run, q, ring): (&Run, &Quarrel, usize),
        (claims, request): (&[Signed], &[u8]),
        opened: &sketch::Opened,
    ) -> Set {
        let (ends, mut named) = ((claims[0].by, claims[1].by), opened.off);
        let value = certificate::sketch_of(&self.group, (&run.story, q), (ends, ring), opened);
        named |= self.compare((run, q), (ends, ring), (&claims[0], &value), request);
        named | self.compare((run, q), (ends, ring), (&claims[1], &value), request)
    }

    fn paired(
        &mut self,
        run: &Run,
        (q, ring): (&Quarrel, usize),
        (claims, request): (&[Signed], Vec<u8>),
        got: &Got,
    ) -> Turn {
        let (answers, from, mut blame) = gather(got, &members(self.asked), story::RINGS[ring]);
        if let Some(opened) = sketch::open(&self.terms, story::RINGS[ring], from, &answers) {
            blame.named |= self.opened((run, q, ring), (claims, &request), &opened);
        }
        self.dismiss(run, blame)
    }
}
