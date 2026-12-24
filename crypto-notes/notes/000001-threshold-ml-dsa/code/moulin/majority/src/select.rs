//! The choice of parties for the next batch. The selector keeps the findings of failed sessions on one committee:
//! named cheaters, disputes, a queue of silent parties and suspects. Each failure adds a finding, so failures are bounded
//! while at most N - T parties cheat or stay silent. It holds no secret and reads no clock, and secrecy does not rest on it.
use crate::decode::{self, Index, Misfit, lists, unlisted};

/// Batches after a call of note take this many attempts, until one signs.
const ATTEMPTS_AFTER_A_FAILURE: usize = 4;

/// The most nodes that the searches for least covers visit at one pick. Cheaters choose the disputes, and a least
/// vertex cover is NP-hard to find, so this bound keeps a pick fast. A pick whose search reaches it gives no set, and
/// bounded() says so.
pub const COVER_WORK: usize = 1 << 22;

/// What a failed batch or online phase showed the coordinator.
#[derive(Clone, Default)]
pub struct Findings {
    /// Parties that a replay or a test named.
    pub cheaters: Vec<Index>,
    /// Pairs that each hold a cheater: unequal ends of a session key, or a complainer and the party that it blames.
    pub disputes: Vec<(Index, Index)>,
    /// Parties that gave no answer by the coordinator's deadline, in rising order.
    pub silent: Vec<Index>,
    /// The points that did not fit after the commit point, for the decoder.
    pub misfit: Option<Misfit>,
}

/// The set of a new batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pick {
    /// The parties, in increasing order.
    pub parties: Vec<Index>,
    /// The number of attempts.
    pub attempts: usize,
    /// Whether the set is wide: all parties that the selector allows, where a narrow set has T.
    pub wide: bool,
    /// The parties that the selector allows, rising. A narrow set takes the first T.
    pub allowed: Vec<Index>,
}

/// The coordinator's state for one committee.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Selector {
    n: usize,
    /// The least size of a set.
    t: usize,
    f: usize,
    attempts: usize,
    /// Whether note has run since the last signature, for a failure or for a party that pick could not reach.
    failed: bool,
    /// Named parties, in the order in which they were named.
    named: Vec<Index>,
    /// Each pair once, low party first, in the order in which the pairs came.
    pairs: Vec<(Index, Index)>,
    /// Silent parties, the newest last.
    queue: Vec<Index>,
    suspects: Vec<Index>,
    /// The last pick's disjoint disputes for the decoder: whole pairs, and pairs whose ends hold its cover.
    matched: Vec<(Index, Index)>,
    wide: bool,
    /// Set at a wide misfit with no name and an empty queue. The selector then gives no set.
    stuck: bool,
    /// Whether a search of the last pick reached its bound.
    bounded: bool,
    /// The bound on the nodes of a pick's searches.
    work: usize,
}

/// A set of parties as bits: party s is bit s - 1.
type Set = u128;

impl Selector {
    /// A selector for threshold t of n parties, with 1 <= t <= n <= 128, whose batches take this many attempts while
    /// note has not run since the last signature.
    pub fn new(n: usize, t: usize, attempts: usize) -> Self {
        Self::with(n, t, t.saturating_sub(1) / 2, attempts)
    }

    /// The same for sets of at least t parties, of which f may be corrupt.
    pub fn with(n: usize, t: usize, f: usize, attempts: usize) -> Self {
        assert!(1 <= t && t <= n && n <= 128, "a committee has 1 <= t <= n <= 128");
        Self {
            n,
            t,
            f,
            attempts,
            failed: false,
            named: Vec::new(),
            pairs: Vec::new(),
            queue: Vec::new(),
            suspects: Vec::new(),
            matched: Vec::new(),
            wide: false,
            stuck: false,
            bounded: false,
            work: COVER_WORK,
        }
    }

    /// The set of the next batch and its count of attempts, or none. Parties of that set, or of its widening, that the
    /// caller cannot reach count as silent, and the pick runs again. A party moves once in a call, so the set may still
    /// hold one that no set can do without. Each linked index must lie between 1 and N.
    pub fn pick(&mut self, linked: &[Index]) -> Option<Pick> {
        let mut settled = set(linked);
        loop {
            let pick = self.pick_once()?;
            // A packed batch also takes the parties that widen adds past the set, so each of them must be linked too.
            let absent = set(&self.widen(&pick).0) & !settled;
            if absent == 0 {
                return Some(pick);
            }
            self.note(&Findings {
                cheaters: Vec::new(),
                disputes: Vec::new(),
                silent: parties(absent),
                misfit: None,
            });
            settled |= absent;
        }
    }

    fn pick_once(&mut self) -> Option<Pick> {
        let marked = set(&self.named) | set(&self.queue) | set(&self.suspects);
        let marks = count(marked) + disjoint(&among(&self.pairs, marked)).len();
        if !self.suspects.is_empty() && marks > self.f.min(self.n - self.t) / 2 {
            self.wide = true;
            self.suspects = Vec::new();
        }
        self.wide = self.wide && 2 * self.named.len() < self.f;
        self.bounded = false;
        let (spare, mut work) = (self.n - self.t, self.work);
        let out = set(&self.named) | set(&self.suspects);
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

    /// The set that leaves out the parties of out, the ends of the whole pairs and the cover of the other pairs.
    fn take(&mut self, out: Set, whole: &[(Index, Index)], cover: Set, pairs: &[(Index, Index)]) -> Pick {
        self.matched = whole.to_vec();
        self.matched.extend_from_slice(&matching(cover, &among(pairs, ends(whole))));
        let gone = out | cover | ends(whole);
        let mut parties = Vec::new();
        for i in 1..self.n + 1 {
            if gone & bit(i as Index) == 0 {
                parties.push(i as Index);
            }
        }
        let allowed = parties.clone();
        let parties = if self.wide { parties } else { parties[..self.t].to_vec() };
        let attempts = if self.failed { ATTEMPTS_AFTER_A_FAILURE } else { self.attempts };
        Pick { parties, attempts, wide: self.wide, allowed }
    }

    /// Takes findings and sets failed. A phase whose attempts are all rejected is no failure.
    pub fn note(&mut self, finding: &Findings) {
        self.failed = true;
        let before = self.named.len();
        self.pair(&finding.disputes);
        self.name(&finding.cheaters);
        self.silence(&finding.silent);
        let Some(misfit) = &finding.misfit else { return };
        let verdict = decode::judge(misfit, &self.named, &self.matched, !self.wide);
        self.named.extend_from_slice(&verdict.names);
        if !verdict.misfits || self.named.len() > before {
            return;
        }
        if !verdict.suspects.is_empty() {
            self.suspects.extend_from_slice(&verdict.suspects);
        } else if self.wide {
            // At a wide misfit with no name the front party leaves the queue. With an empty queue no set is left.
            self.stuck = self.queue.is_empty();
            if !self.stuck {
                self.queue = self.queue[1..].to_vec();
            }
        } else {
            self.wide = true;
            self.suspects = Vec::new();
        }
    }

    /// Adds each pair of two parties that is new, low party first.
    fn pair(&mut self, pairs: &[(Index, Index)]) {
        for k in 0..pairs.len() {
            let (u, w) = pairs[k];
            let (low, high) = (u.min(w), u.max(w));
            if u != w && is_party(self.n, u) && is_party(self.n, w) && !has_pair(&self.pairs, low, high) {
                self.pairs.push((low, high));
            }
        }
    }

    /// Names, in increasing order, each new party among the names or in more than f pairs, since such a party cheats.
    fn name(&mut self, names: &[Index]) {
        for i in 1..self.n + 1 {
            let s = i as Index;
            if (lists(names, s) || meeting(&self.pairs, s) > self.f) && !lists(&self.named, s) {
                self.named.push(s);
            }
        }
    }

    /// Moves the silent parties to the end of the queue.
    fn silence(&mut self, silent: &[Index]) {
        let mut queue = unlisted(&self.queue, silent);
        for k in 0..silent.len() {
            if is_party(self.n, silent[k]) {
                queue.push(silent[k]);
            }
        }
        self.queue = queue;
    }

    /// Takes a signature, after which batches take the full count of attempts again.
    pub fn signed(&mut self) {
        self.failed = false;
    }

    /// The parties named so far, in the order in which they were named.
    pub fn named(&self) -> &[Index] {
        &self.named
    }

    /// The pairs so far, low party first, in the order in which they came.
    pub fn pairs(&self) -> &[(Index, Index)] {
        &self.pairs
    }

    /// The queue of silent parties, the newest last.
    pub fn queue(&self) -> &[Index] {
        &self.queue
    }

    /// The suspects, in the order in which the decoder gave them.
    pub fn suspects(&self) -> &[Index] {
        &self.suspects
    }

    /// Whether the selector has turned to sets of all parties that it does not leave out.
    pub fn wide(&self) -> bool {
        self.wide
    }

    /// Whether note has run since the last signature. Pick runs it too, for a party that it cannot reach.
    pub fn failed(&self) -> bool {
        self.failed
    }

    /// The set S of a packed batch for this pick, with k values in each polynomial and w holders. k is the least count
    /// that packs 256 values into as few polynomials as the allowed parties bear, and S grows to the 2 (f + k) - 1
    /// parties that degree f + k - 1 needs. It gives the pick's set and k = 0 where packing gains nothing.
    pub fn widen(&self, pick: &Pick) -> (Vec<Index>, usize, usize) {
        let (f, allowed, w) = (self.f, &pick.allowed, pick.parties.len());
        let most = if allowed.len() + 1 < 2 * f { 0 } else { (allowed.len() + 1 - 2 * f) / 2 };
        if f < 3 || most < 2 {
            return (pick.parties.clone(), 0, 0);
        }
        let k = 256usize.div_ceil(256usize.div_ceil(most));
        (allowed[..if w > 2 * (f + k) - 1 { w } else { 2 * (f + k) - 1 }].to_vec(), k, w)
    }

    /// Whether a search of the last pick reached its bound on work.
    pub fn bounded(&self) -> bool {
        self.bounded
    }

    /// A pick whose search reached its bound gives no set.
    fn stop(&mut self) -> Option<Pick> {
        self.bounded = true;
        None
    }
}

/// The parties of out with the queued parties that leave, from the queue's end, while a set with no pair remains that
/// leaves out at most spare parties. It gives none if a search reached its bound.
fn leave(
    pairs: &[(Index, Index)],
    queue: &[Index],
    spare: usize,
    mut out: Set,
    work: &mut usize,
) -> Option<Set> {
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

/// The first j listed pairs whole, with j as large as the places allow, and a least cover of the rest.
fn widest(
    pairs: &[(Index, Index)],
    listed: &[(Index, Index)],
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

fn is_party(n: usize, s: Index) -> bool {
    1 <= s && s as usize <= n
}

/// Party s as a bit.
fn bit(s: Index) -> Set {
    1 << (s - 1)
}

fn set(parties: &[Index]) -> Set {
    let mut b = 0;
    for k in 0..parties.len() {
        b |= bit(parties[k]);
    }
    b
}

/// The number of parties in a set.
fn count(b: Set) -> usize {
    b.count_ones() as usize
}

/// The least party of a set, or 0, which is no party, if the set is empty.
fn first(b: Set) -> Index {
    if b == 0 { 0 } else { b.trailing_zeros() as Index + 1 }
}

/// The parties of a set, in increasing order.
fn parties(b: Set) -> Vec<Index> {
    let (mut left, mut all) = (b, Vec::new());
    while left != 0 {
        let s = first(left);
        left &= !bit(s);
        all.push(s);
    }
    all
}

/// Whether the pairs hold this one.
fn has_pair(pairs: &[(Index, Index)], low: Index, high: Index) -> bool {
    for k in 0..pairs.len() {
        if pairs[k].0 == low && pairs[k].1 == high {
            return true;
        }
    }
    false
}

/// The number of pairs that hold the party.
fn meeting(pairs: &[(Index, Index)], s: Index) -> usize {
    let mut many = 0;
    for k in 0..pairs.len() {
        if pairs[k].0 == s || pairs[k].1 == s {
            many += 1;
        }
    }
    many
}

/// The two ends of a pair.
fn both(pair: (Index, Index)) -> Set {
    bit(pair.0) | bit(pair.1)
}

/// The ends of the pairs.
fn ends(pairs: &[(Index, Index)]) -> Set {
    let mut b = 0;
    for k in 0..pairs.len() {
        b |= both(pairs[k]);
    }
    b
}

/// The pairs that meet no party of out, in their order.
fn among(pairs: &[(Index, Index)], out: Set) -> Vec<(Index, Index)> {
    let mut kept = Vec::new();
    for k in 0..pairs.len() {
        if out & both(pairs[k]) == 0 {
            kept.push(pairs[k]);
        }
    }
    kept
}

/// The pairs, each taken in its order if it meets none taken before.
fn disjoint(pairs: &[(Index, Index)]) -> Vec<(Index, Index)> {
    let mut taken: Set = 0;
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
    /// A cover of at most the parties allowed, which is least if the search sought a least one.
    Found(Set),
    /// Each cover needs more parties than allowed.
    Over,
    /// The search reached its bound on work first.
    Unknown,
}

/// A least vertex cover of the pairs, if one has at most budget parties. The search goes depth first and gives the
/// first least cover that it meets, so the cover is fixed by the pairs. At each node it first scans the parties left in
/// increasing order, again until nothing changes: a party with no partner left leaves, and a party with one gives that
/// partner to the cover. It cuts a node whose cover and greedy matching reach the best size so far. If every party left
/// has two partners or fewer, they form cycles, and it takes every other party of each. Else it takes the least party of
/// most partners, and then, in a second branch, all its partners. Its stack is its own, so the pairs cannot make it
/// deep, and it visits at most work nodes, which it takes from work.
fn least_cover(pairs: &[(Index, Index)], budget: usize, work: &mut usize) -> Cover {
    cover_within(pairs, budget, work, true)
}

/// The same search, which stops at its first cover within the budget unless it seeks a least one.
fn cover_within(pairs: &[(Index, Index)], budget: usize, work: &mut usize, least: bool) -> Cover {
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

/// The best cover so far, whether there is one, and the size that a better one must stay below.
struct Best {
    cover: Set,
    found: bool,
    limit: usize,
}

/// Takes the last node of the stack, which is the parties left and the cover so far.
fn visit(partners: &[Set; 129], stack: &mut Vec<(Set, Set)>, best: &mut Best) {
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
        // The branch that takes the party itself runs first, so it is pushed last.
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
fn partners_of(pairs: &[(Index, Index)]) -> [Set; 129] {
    let mut partners = [0; 129];
    for k in 0..pairs.len() {
        let (u, w) = pairs[k];
        partners[u as usize] |= bit(w);
        partners[w as usize] |= bit(u);
    }
    partners
}

/// The parties left and the cover once each party left has two partners or more among them.
fn reduced(partners: &[Set; 129], mut rest: Set, mut cover: Set) -> (Set, Set) {
    loop {
        let (left, more) = scanned(partners, rest, cover);
        if left == rest {
            return (rest, cover);
        }
        (rest, cover) = (left, more);
    }
}

/// One scan of the parties left: a party with no partner left leaves, and a party with one gives it to the cover.
fn scanned(partners: &[Set; 129], mut rest: Set, mut cover: Set) -> (Set, Set) {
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

/// The least party of most partners within rest, or 0 if rest is empty.
fn busiest(partners: &[Set; 129], rest: Set) -> Index {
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

/// The size of a matching among the pairs within rest: each party in increasing order, if still free, takes its least
/// free partner.
fn greedy_matching(partners: &[Set; 129], rest: Set) -> usize {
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

/// A least cover of pairs that form disjoint cycles, each party with two partners within rest. Each cycle is walked
/// from its least party to the least partner not yet passed, and every second party is taken, with the first party too
/// where the cycle is odd.
fn cycles_cover(partners: &[Set; 129], rest: Set) -> Set {
    let mut cover: Set = 0;
    let mut left = rest;
    while left != 0 {
        let (cycle, taken) = cycle_cover(partners, left);
        left &= !cycle;
        cover |= taken;
    }
    cover
}

/// The cycle of the least party of left, and the parties taken from it.
fn cycle_cover(partners: &[Set; 129], left: Set) -> (Set, Set) {
    let (mut cycle, mut taken): (Set, Set) = (0, 0);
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

/// Disjoint pairs whose ends hold the parties of a least cover, among the pairs given. Pairs inside the
/// cover are taken in their order where they meet none taken, and each other party of the cover, in increasing order,
/// takes a party outside it by the shortest augmenting path, with partners in increasing order. Hall's theorem lets
/// each succeed when the cover is least.
fn matching(cover: Set, pairs: &[(Index, Index)]) -> Vec<(Index, Index)> {
    let mut matched = disjoint(&among(pairs, !cover));
    let lone = parties(cover & !ends(&matched));
    let outside = outward(cover, pairs);
    // Party p outside the cover is matched to mate_out[p], and party c of the cover to mate_in[c]; 0 is no party.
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
fn outward(cover: Set, pairs: &[(Index, Index)]) -> [Set; 129] {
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

/// A breadth-first search from s for a free outside party. It gives the party of the cover that reached each outside
/// party, and the free party, or 0 if there is none.
fn path(outside: &[Set; 129], mate_out: &[Index; 129], s: Index) -> ([Index; 129], Index) {
    let mut from = [0; 129];
    let mut seen: Set = 0;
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

/// Along the path from the free party, each party of the cover takes the outside party that it reached, back to the
/// party where the search began, which had no mate.
fn augment(from: &[Index; 129], free: Index, mate_out: &mut [Index; 129], mate_in: &mut [Index; 129]) {
    let mut p = free;
    while p != 0 {
        let c = from[p as usize];
        let before = mate_in[c as usize];
        mate_out[p as usize] = c;
        mate_in[c as usize] = p;
        p = before;
    }
}

/// A least cover of the pairs with at most budget parties, and disjoint pairs whose ends hold it. None if there is no
/// such cover, or if the search reaches its bound.
pub fn cover(pairs: &[(Index, Index)], budget: usize) -> Option<(Vec<Index>, Vec<(Index, Index)>)> {
    let mut work = COVER_WORK;
    match least_cover(pairs, budget, &mut work) {
        Cover::Found(cover) => Some((parties(cover), matching(cover, pairs))),
        _ => None,
    }
}
