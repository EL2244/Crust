//! The coordinator's plan for choosing the next set (section 10 of specs/moulin-majority.md, Algorithms 12 and 13):
//! which parties the next batch takes, and how many attempts. It keeps the identified cheaters, the dispute
//! pairs, the queue of silent parties, the suspects and the choice between narrow and wide sets for one
//! committee, in the coordinator's memory. It holds no secret and reads no clock, so the host reports missed
//! deadlines as silent parties. No claim on secrets depends on it.
use crate::identify::{self, Misfit, Party, lists, unlisted};

/// Batches after a call of `Plan::note` take this many attempts, until one signs.
const ATTEMPTS_AFTER_A_FAILURE: usize = 4;

/// The most nodes that the searches for least covers visit in one pick. Corrupt parties choose the dispute
/// pairs, and a least cover is NP-hard to find, so this bound keeps a pick fast. A pick whose search reaches
/// the bound gives no set, and `Plan::bounded` reports it.
pub const COVER_WORK: usize = 1 << 22;

/// What a failed batch or online phase showed the coordinator.
#[derive(Clone, Default)]
pub struct Finding {
    /// Parties that the replay or a test identified as cheaters.
    pub cheaters: Vec<Party>,
    /// Dispute pairs, each of which holds a corrupt party: two ends that disclosed different run keys, or a
    /// complainer and the party that it blames.
    pub pairs: Vec<(Party, Party)>,
    /// Parties that gave no answer by the coordinator's deadline, in rising order.
    pub silent: Vec<Party>,
    /// The shares of a failed Fit test after the commit point, for the decoding of an inconsistent list.
    pub misfit: Option<Misfit>,
}

/// The set of a new batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pick {
    /// The parties, in increasing order.
    pub parties: Vec<Party>,
    /// The number of attempts.
    pub attempts: usize,
    /// Whether the set is wide: all parties that the plan allows, not the first t of them.
    pub wide: bool,
    /// The parties that the plan allows, in rising order. A narrow set takes the first t of them, and
    /// `Plan::widen` reads them.
    pub allowed: Vec<Party>,
}

/// The coordinator's plan for one committee.
#[derive(Clone, PartialEq, Eq)]
pub struct Plan {
    n: usize,
    /// The least size of a set, which is the committee's threshold t.
    t: usize,
    f: usize,
    attempts: usize,
    /// Whether `note` has run since the last signature, for a failure or for a party that is not linked.
    failed: bool,
    /// Identified cheaters, in the order in which they were identified.
    identified: Vec<Party>,
    /// Each dispute pair once, lower party first, in order of arrival.
    pairs: Vec<(Party, Party)>,
    /// Silent parties, the newest last.
    queue: Vec<Party>,
    suspects: Vec<Party>,
    /// The disjoint pairs that the last pick kept for decoding an inconsistent list, the set Match of section
    /// 10: the whole pairs, and pairs whose ends include the least cover that the pick left out.
    matched: Vec<(Party, Party)>,
    wide: bool,
    /// Set when a wide set gives an inconsistent list that identifies nobody while the queue is empty. The
    /// plan then gives no set.
    stuck: bool,
    /// Whether a search of the last pick reached its bound.
    bounded: bool,
    /// The bound on the nodes that the searches of one pick visit.
    work: usize,
}

/// A set of parties as bits: party s is bit s - 1.
type Parties = u128;

impl Plan {
    /// A plan for a committee of n parties with threshold t, whose batches take `attempts` attempts while
    /// nothing was noted since the last signature. None unless 3 <= t <= n <= 128, the bounds of a committee.
    pub fn new(n: usize, t: usize, attempts: usize) -> Option<Self> {
        if !(3 <= t && t <= n && n <= 128) {
            return None;
        }
        Some(Self {
            n,
            t,
            f: (t - 1) / 2,
            attempts,
            failed: false,
            identified: Vec::new(),
            pairs: Vec::new(),
            queue: Vec::new(),
            suspects: Vec::new(),
            matched: Vec::new(),
            wide: false,
            stuck: false,
            bounded: false,
            work: COVER_WORK,
        })
    }

    /// Choose (Algorithm 13): the set of the next batch and its number of attempts, or none. Parties of that
    /// set, or of the set that `Plan::widen` makes of it, that are not in `linked` are noted as silent, and
    /// the plan chooses again. Each party is noted at most once in a call, so the set can still hold one that
    /// no set can do without.
    pub fn pick(&mut self, linked: &[Party]) -> Option<Pick> {
        let mut settled = set(linked);
        loop {
            let pick = self.pick_once()?;
            // A packed batch also takes the parties that `widen` adds beyond the set, so each of them must be
            // linked too.
            let absent = set(&self.widen(&pick).0) & !settled;
            if absent == 0 {
                return Some(pick);
            }
            self.note(&Finding {
                cheaters: Vec::new(),
                pairs: Vec::new(),
                silent: parties(absent),
                misfit: None,
            });
            settled |= absent;
        }
    }

    fn pick_once(&mut self) -> Option<Pick> {
        let marked = set(&self.identified) | set(&self.queue) | set(&self.suspects);
        let marks = count(marked) + disjoint(&among(&self.pairs, marked)).len();
        if !self.suspects.is_empty() && marks > self.f.min(self.n - self.t) / 2 {
            self.wide = true;
            self.suspects = Vec::new();
        }
        self.wide = self.wide && 2 * self.identified.len() < self.f;
        self.bounded = false;
        let (spare, mut work) = (self.n - self.t, self.work);
        let out = set(&self.identified) | set(&self.suspects);
        let Some(out) = leave(&self.pairs, &self.queue, spare, out, &mut work) else { return self.stop() };
        if self.stuck {
            return None;
        }
        let pairs = among(&self.pairs, out);
        let listed = disjoint(&pairs);
        let (j, cover) = widest(&pairs, &listed, spare.checked_sub(count(out))?, &mut work);
        match cover {
            Cover::Found(cover) => Some(self.take(out, &listed[..j], cover, &pairs)),
            Cover::Over => None,
            Cover::Unknown => self.stop(),
        }
    }

    /// The set that leaves out the parties of `out`, the ends of the whole pairs and the cover of the other
    /// pairs. It also stores the pairs of Match.
    fn take(
        &mut self,
        out: Parties,
        whole: &[(Party, Party)],
        cover: Parties,
        pairs: &[(Party, Party)],
    ) -> Pick {
        self.matched = whole.to_vec();
        self.matched.extend_from_slice(&matching(cover, &among(pairs, ends(whole))));
        let gone = out | cover | ends(whole);
        let mut parties = Vec::new();
        for i in 1..self.n + 1 {
            if gone & bit(i as Party) == 0 {
                parties.push(i as Party);
            }
        }
        let allowed = parties.clone();
        let parties = if self.wide { parties } else { parties[..self.t].to_vec() };
        let attempts = if self.failed { ATTEMPTS_AFTER_A_FAILURE } else { self.attempts };
        Pick { parties, attempts, wide: self.wide, allowed }
    }

    /// Note (Algorithm 12): takes what a failed batch or online phase showed, namely cheaters, dispute pairs,
    /// silent parties and an inconsistent list to decode. A batch or online phase fails only where the
    /// coordinator's steps end in an error. One whose attempts all miss is no failure and is not noted.
    pub fn note(&mut self, finding: &Finding) {
        self.failed = true;
        let before = self.identified.len();
        self.pair(&finding.pairs);
        self.name(&finding.cheaters);
        self.silence(&finding.silent);
        let Some(misfit) = &finding.misfit else { return };
        let verdict = identify::identify(misfit, &self.identified, &self.matched, !self.wide);
        self.identified.extend_from_slice(&verdict.cheaters);
        if !verdict.misfits || self.identified.len() > before {
            return;
        }
        if !verdict.suspects.is_empty() {
            self.suspects.extend_from_slice(&verdict.suspects);
        } else if self.wide {
            // At a wide inconsistent list that identifies nobody, the front party leaves the queue. With an
            // empty queue the plan is stuck and gives no set.
            self.stuck = self.queue.is_empty();
            if !self.stuck {
                self.queue = self.queue[1..].to_vec();
            }
        } else {
            self.wide = true;
            self.suspects = Vec::new();
        }
    }

    /// Adds each new dispute pair of two distinct parties of the committee, lower party first.
    fn pair(&mut self, pairs: &[(Party, Party)]) {
        for k in 0..pairs.len() {
            let (u, w) = pairs[k];
            let (low, high) = (u.min(w), u.max(w));
            if u != w && is_party(self.n, u) && is_party(self.n, w) && !has_pair(&self.pairs, low, high) {
                self.pairs.push((low, high));
            }
        }
    }

    /// Identifies, in increasing order, each new party that is among the cheaters or in more than f dispute
    /// pairs, since such a party is corrupt.
    fn name(&mut self, cheaters: &[Party]) {
        for i in 1..self.n + 1 {
            let s = i as Party;
            if (lists(cheaters, s) || meeting(&self.pairs, s) > self.f) && !lists(&self.identified, s) {
                self.identified.push(s);
            }
        }
    }

    /// Moves the silent parties to the end of the queue.
    fn silence(&mut self, silent: &[Party]) {
        let mut queue = unlisted(&self.queue, silent);
        for k in 0..silent.len() {
            if is_party(self.n, silent[k]) {
                queue.push(silent[k]);
            }
        }
        self.queue = queue;
    }

    /// Takes a signature, after which batches take the full number of attempts again.
    pub fn signed(&mut self) {
        self.failed = false;
    }

    /// The identified cheaters so far, in the order in which they were identified.
    pub fn identified(&self) -> &[Party] {
        &self.identified
    }

    /// The dispute pairs so far, lower party first, in order of arrival.
    pub fn pairs(&self) -> &[(Party, Party)] {
        &self.pairs
    }

    /// The queue of silent parties, the newest last.
    pub fn queue(&self) -> &[Party] {
        &self.queue
    }

    /// The suspects, in the order in which the decoding gave them.
    pub fn suspects(&self) -> &[Party] {
        &self.suspects
    }

    /// Whether the plan has turned to wide sets, of all parties that it does not leave out.
    pub fn wide(&self) -> bool {
        self.wide
    }

    /// The choice of a batch in section 1 of the packed form: the parties S of the batch of a pick, with k
    /// and w. k is the packing factor, which is 1 for a plain batch, whose S is then the pick's set.
    pub fn widen(&self, pick: &Pick) -> (Vec<Party>, usize, usize) {
        crate::packed::widen::widen(self.f, self.t, &pick.allowed, pick.wide)
    }

    /// Whether a search of the last pick reached its bound on work, so that the pick may differ from the one
    /// that the specification gives.
    pub fn bounded(&self) -> bool {
        self.bounded
    }

    /// Marks the last pick as bounded and gives no set.
    fn stop(&mut self) -> Option<Pick> {
        self.bounded = true;
        None
    }
}

/// Step 2 of Choose: adds to `out` the queued parties, from the end of the queue, while the dispute pairs
/// that avoid the enlarged set have a cover of at most `spare` less its size. It gives none if a search
/// reached its bound.
fn leave(
    pairs: &[(Party, Party)],
    queue: &[Party],
    spare: usize,
    mut out: Parties,
    work: &mut usize,
) -> Option<Parties> {
    let mut k = queue.len();
    while k > 0 {
        k -= 1;
        let more = out | bit(queue[k]);
        let Some(places) = spare.checked_sub(count(more)) else { return Some(out) };
        match cover_within(&among(pairs, more), places, work, false) {
            Cover::Found(_) => out = more,
            Cover::Over => return Some(out),
            Cover::Unknown => return None,
        }
    }
    Some(out)
}

/// Step 3 of Choose: the longest prefix of the listed disjoint pairs whose ends fit the places, with a least
/// cover of the pairs that avoid those ends. It returns the length j of the prefix and the cover.
fn widest(
    pairs: &[(Party, Party)],
    listed: &[(Party, Party)],
    places: usize,
    work: &mut usize,
) -> (usize, Cover) {
    let mut j = listed.len() + 1;
    while j > 0 {
        j -= 1;
        if 2 * j <= places {
            match least_cover(&among(pairs, ends(&listed[..j])), places - 2 * j, work) {
                Cover::Found(cover) => return (j, Cover::Found(cover)),
                Cover::Over => {}
                Cover::Unknown => return (j, Cover::Unknown),
            }
        }
    }
    (0, Cover::Over)
}

fn is_party(n: usize, s: Party) -> bool {
    1 <= s && s as usize <= n
}

/// Party s as a bit.
fn bit(s: Party) -> Parties {
    1 << (s - 1)
}

fn set(parties: &[Party]) -> Parties {
    let mut b = 0;
    for k in 0..parties.len() {
        b |= bit(parties[k]);
    }
    b
}

/// The number of parties in a set.
fn count(b: Parties) -> usize {
    b.count_ones() as usize
}

/// The least party of a set, or 0, which is no party, if the set is empty.
fn first(b: Parties) -> Party {
    if b == 0 { 0 } else { b.trailing_zeros() as Party + 1 }
}

/// The parties of a set, in increasing order.
fn parties(b: Parties) -> Vec<Party> {
    let (mut left, mut all) = (b, Vec::new());
    while left != 0 {
        let s = first(left);
        left &= !bit(s);
        all.push(s);
    }
    all
}

/// Whether the pairs hold this one.
fn has_pair(pairs: &[(Party, Party)], low: Party, high: Party) -> bool {
    for k in 0..pairs.len() {
        if pairs[k].0 == low && pairs[k].1 == high {
            return true;
        }
    }
    false
}

/// The number of pairs that hold the party.
fn meeting(pairs: &[(Party, Party)], s: Party) -> usize {
    let mut many = 0;
    for k in 0..pairs.len() {
        if pairs[k].0 == s || pairs[k].1 == s {
            many += 1;
        }
    }
    many
}

/// The two ends of a pair.
fn both(pair: (Party, Party)) -> Parties {
    bit(pair.0) | bit(pair.1)
}

/// The ends of the pairs.
fn ends(pairs: &[(Party, Party)]) -> Parties {
    let mut b = 0;
    for k in 0..pairs.len() {
        b |= both(pairs[k]);
    }
    b
}

/// The pairs that meet no party of `out`, in their order.
fn among(pairs: &[(Party, Party)], out: Parties) -> Vec<(Party, Party)> {
    let mut kept = Vec::new();
    for k in 0..pairs.len() {
        if out & both(pairs[k]) == 0 {
            kept.push(pairs[k]);
        }
    }
    kept
}

/// The pairs, each taken in its order if it meets none taken before.
fn disjoint(pairs: &[(Party, Party)]) -> Vec<(Party, Party)> {
    let mut taken: Parties = 0;
    let mut kept = Vec::new();
    for k in 0..pairs.len() {
        if taken & both(pairs[k]) == 0 {
            taken |= both(pairs[k]);
            kept.push(pairs[k]);
        }
    }
    kept
}

/// The outcome of a search for a cover.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cover {
    /// A cover of at most the allowed size, which is least if the search sought a least one.
    Found(Parties),
    /// Each cover needs more parties than allowed.
    Over,
    /// The search reached its bound on work first.
    Unknown,
}

/// A least vertex cover of the pairs, if one has at most `budget` parties. The search goes depth first and
/// returns the first least cover that it meets, so the pairs fix the cover. At each node it first scans the
/// parties left in increasing order, repeating until nothing changes: a party with no partner left leaves,
/// and a party with one puts that partner in the cover. It cuts a node whose cover plus a greedy matching
/// reaches the best size so far. If every party left has at most two partners, they form cycles, and it takes
/// every other party of each. Else it branches on the least party of most partners: first it takes that
/// party, then all its partners. It keeps its own stack, so the pairs cannot make it recurse deeply, and it
/// visits at most `work` nodes, which it subtracts from `work`.
fn least_cover(pairs: &[(Party, Party)], budget: usize, work: &mut usize) -> Cover {
    cover_within(pairs, budget, work, true)
}

/// The same search, which stops at its first cover within the budget unless `least` asks for a least one.
fn cover_within(pairs: &[(Party, Party)], budget: usize, work: &mut usize, least: bool) -> Cover {
    let partners = partners_of(pairs);
    let mut best = Best { cover: 0, found: false, limit: budget + 1 };
    let mut stack = Vec::new();
    stack.push((ends(pairs), 0));
    while !stack.is_empty() && (least || !best.found) {
        if *work == 0 {
            return Cover::Unknown;
        }
        *work -= 1;
        visit(&partners, &mut stack, &mut best);
    }
    if best.found { Cover::Found(best.cover) } else { Cover::Over }
}

/// The best cover so far, whether one was found, and the size that a better cover must stay below.
struct Best {
    cover: Parties,
    found: bool,
    limit: usize,
}

/// Takes the last node from the stack, a pair of the parties left and the cover so far, and either pushes its
/// two branches or records a cover.
fn visit(partners: &[Parties; 129], stack: &mut Vec<(Parties, Parties)>, best: &mut Best) {
    let top = stack.len() - 1;
    let (rest, cover) = stack[top];
    stack.truncate(top);
    let (rest, cover) = reduced(partners, rest, cover);
    if count(cover) + greedy_matching(partners, rest) >= best.limit {
        return;
    }
    let most = busiest(partners, rest);
    let around = partners[most as usize] & rest;
    if count(around) > 2 {
        // The branch that takes the party itself must run first, so it is pushed last.
        stack.push((rest & !(around | bit(most)), cover | around));
        stack.push((rest & !bit(most), cover | bit(most)));
        return;
    }
    let whole = cover | cycles_cover(partners, rest);
    if count(whole) < best.limit {
        *best = Best { cover: whole, found: true, limit: count(whole) };
    }
}

/// The partners of each party. Place 0 stands for no party and stays empty.
fn partners_of(pairs: &[(Party, Party)]) -> [Parties; 129] {
    let mut partners = [0; 129];
    for k in 0..pairs.len() {
        let (u, w) = pairs[k];
        partners[u as usize] |= bit(w);
        partners[w as usize] |= bit(u);
    }
    partners
}

/// The parties left and the cover once each party left has at least two partners among them.
fn reduced(partners: &[Parties; 129], mut rest: Parties, mut cover: Parties) -> (Parties, Parties) {
    loop {
        let (left, more) = scanned(partners, rest, cover);
        if left == rest {
            return (rest, cover);
        }
        (rest, cover) = (left, more);
    }
}

/// One scan of the parties left: a party with no partner left leaves, and a party with one puts that partner
/// in the cover.
fn scanned(partners: &[Parties; 129], mut rest: Parties, mut cover: Parties) -> (Parties, Parties) {
    let mut next = rest;
    while next & rest != 0 {
        let s = first(next & rest);
        next &= !bit(s);
        let around = partners[s as usize] & rest;
        if count(around) <= 1 {
            cover |= around;
            rest &= !(around | bit(s));
        }
    }
    (rest, cover)
}

/// The least party of most partners within `rest`, or 0 if `rest` is empty.
fn busiest(partners: &[Parties; 129], rest: Parties) -> Party {
    let (mut left, mut most, mut top) = (rest, first(rest), 0);
    while left != 0 {
        let s = first(left);
        left &= !bit(s);
        let degree = count(partners[s as usize] & rest);
        if degree > top {
            (most, top) = (s, degree);
        }
    }
    most
}

/// The size of a greedy matching among the pairs within `rest`, a lower bound on any cover: each party in
/// increasing order, if still free, takes its least free partner.
fn greedy_matching(partners: &[Parties; 129], rest: Parties) -> usize {
    let mut free = rest;
    let mut size = 0;
    while free != 0 {
        let s = first(free);
        free &= !bit(s);
        let p = first(partners[s as usize] & free);
        if p != 0 {
            free &= !bit(p);
            size += 1;
        }
    }
    size
}

/// A least cover of pairs that form disjoint cycles, where each party has two partners within `rest`. Each
/// cycle is walked from its least party to the least partner not yet passed, and every second party is taken,
/// with the first party too where the cycle is odd.
fn cycles_cover(partners: &[Parties; 129], rest: Parties) -> Parties {
    let mut cover: Parties = 0;
    let mut left = rest;
    while left != 0 {
        let (cycle, taken) = cycle_cover(partners, left);
        left &= !cycle;
        cover |= taken;
    }
    cover
}

/// The cycle of the least party of `left`, and the parties taken from it.
fn cycle_cover(partners: &[Parties; 129], left: Parties) -> (Parties, Parties) {
    let (mut cycle, mut taken): (Parties, Parties) = (0, 0);
    let (mut at, mut length) = (first(left), 0usize);
    while at != 0 {
        cycle |= bit(at);
        if length % 2 == 1 {
            taken |= bit(at);
        }
        length += 1;
        at = first(partners[at as usize] & left & !cycle);
    }
    if length % 2 == 1 {
        taken |= bit(first(left));
    }
    (cycle, taken)
}

/// Step 4 of Choose: disjoint pairs, among the given ones, whose ends include every party of a least cover.
/// Pairs inside the cover are taken in their order where they meet none taken. Each other party of the cover,
/// in increasing order, then gets a partner outside it by the shortest augmenting path, with partners tried
/// in increasing order. By Hall's theorem each succeeds when the cover is least.
fn matching(cover: Parties, pairs: &[(Party, Party)]) -> Vec<(Party, Party)> {
    let mut matched = disjoint(&among(pairs, !cover));
    let lone = parties(cover & !ends(&matched));
    let outside = outward(cover, pairs);
    // Party p outside the cover is matched to `mate_out[p]`, and party c of the cover to `mate_in[c]`; 0 is
    // no party.
    let (mut mate_out, mut mate_in) = ([0; 129], [0; 129]);
    for k in 0..lone.len() {
        let (from, free) = path(&outside, &mate_out, lone[k]);
        augment(&from, free, &mut mate_out, &mut mate_in);
    }
    for k in 0..lone.len() {
        let (c, p) = (lone[k], mate_in[lone[k] as usize]);
        if p != 0 {
            matched.push((c.min(p), c.max(p)));
        }
    }
    matched
}

/// The partners outside the cover of each party of the cover.
fn outward(cover: Parties, pairs: &[(Party, Party)]) -> [Parties; 129] {
    let mut outside = [0; 129];
    for k in 0..pairs.len() {
        let (u, w) = pairs[k];
        if cover & bit(u) != 0 && cover & bit(w) == 0 {
            outside[u as usize] |= bit(w);
        } else if cover & bit(w) != 0 && cover & bit(u) == 0 {
            outside[w as usize] |= bit(u);
        }
    }
    outside
}

/// A breadth-first search from `s` for a free party outside the cover. It returns, for each outside party
/// reached, the party of the cover that reached it, and the free party, or 0 if there is none.
fn path(outside: &[Parties; 129], mate_out: &[Party; 129], s: Party) -> ([Party; 129], Party) {
    let mut from = [0; 129];
    let mut seen: Parties = 0;
    let mut queue = Vec::new();
    queue.push(s);
    let mut head = 0;
    while head < queue.len() {
        let c = queue[head];
        let p = first(outside[c as usize] & !seen);
        if p == 0 {
            head += 1;
        } else {
            seen |= bit(p);
            from[p as usize] = c;
            if mate_out[p as usize] == 0 {
                return (from, p);
            }
            queue.push(mate_out[p as usize]);
        }
    }
    (from, 0)
}

/// Along the path back from the free party, each party of the cover takes the outside party that it reached,
/// up to the party where the search began, which had no mate.
fn augment(from: &[Party; 129], free: Party, mate_out: &mut [Party; 129], mate_in: &mut [Party; 129]) {
    let mut p = free;
    while p != 0 {
        let c = from[p as usize];
        let before = mate_in[c as usize];
        mate_out[p as usize] = c;
        mate_in[c as usize] = p;
        p = before;
    }
}
