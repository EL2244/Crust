//! An audit of the pinned matrices and of the verifiers' reads. Each call of the inner hash that a row reads
//! lies in a chain from a stated or fixed salt under a listed tag and domain, and no row reads a spare call.
//! No chain forks and each proof has one transcript. A call with a counter repeats the words of the call that
//! has the same capacity and no counter, under the counters 1, 2 and on, each once. A hash has the calls that
//! its length asks. A child's transcript absorbs its tag word, which a mask bounds, and siblings' words tag
//! equal counts of hashes. Each row and node of an opening's trees climbs through nodes to words of one
//! transcript, all under one tag and salt. Each row and node of a key table climbs to a descriptor, and each
//! descriptor to the stated top. A step tests its digest against words of calls alone. The audit reads which
//! words a step names, not its selectors, and of its weights only whether a word's sum is zero. On values, a
//! transcript is one chain whose tag its trees take, each other call hashes for a tree, and only the entries and
//! the result of a path's row read what it gives. A value that is read out as a number is not followed, and a
//! sum that gives zero is followed to the next row alone. Each proof word enters the transcript or a path to an
//! absorbed cap, each statement word is absorbed before the first challenge, and the count of words before each
//! challenge is pinned.
use super::*;
use crate::forms::common::com_words;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::{Circuit, Ctx, Native, Out};
use crate::outer::field::{kinv, kmul};
use crate::outer::hash::{CAP0, CTR_LANE, IV_LANE, MSG, SALT_WORDS, TRANSCRIPT_WORD, dom, ncalls, salt_lane};
use crate::outer::keccak::HW;
use crate::outer::layout::{ANDS, COL_CAP_OUT, COL_OUT, COLS, Class as Bank, Layout};
use crate::outer::system::Format;
use crate::outer::terms::entries;
use crate::outer::transcript::Verifier;
use core::cell::{Cell, RefCell};
use core::iter::successors;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Further salts of a circuit over unregistered keys: (first statement word, stride, count) of the inner proofs' own,
/// and the constant salt of the table's tree.
type More = Option<((usize, usize, usize), [u64; SALT_WORDS])>;
/// The start of a chain: mode, source of the tag, constant, domain, source of the salt.
type Start = (&'static str, &'static str, u64, u64, &'static str);

/// A sum of columns with their factors.
type Form = BTreeMap<u32, u64>;

/// The linear rows of a circuit, limb by limb, and the columns that other rows read.
struct Rows {
    more: More,
    lay: Layout,
    eqs: Vec<Vec<(u32, u64)>>,
    at: HashMap<u32, Vec<usize>>,
    read: HashSet<u32>,
    /// The columns in the second factors and in the result of each product row or group, and the places of each
    /// column of a result with the sum of its weights there.
    products: HashMap<u32, [Vec<u32>; 2]>,
    results: HashMap<u32, (Vec<u32>, E)>,
}
/// The place of the statement's top among the first calls of chains.
const TOP: usize = usize::MAX;
/// What the one linear row on a column sets it to.
#[derive(PartialEq)]
enum Val {
    Const(u64),
    Word(u32, u64),
    Other,
}
#[derive(Default)]
struct Report {
    spare: Vec<usize>,
    spare_read: usize,
    no_start: usize,
    other: usize,
    starts: HashSet<Start>,
    salts: BTreeMap<(&'static str, usize), usize>,
    first: Vec<usize>,
    parent: HashMap<usize, usize>,
    /// The calls that carry a counter.
    counted: HashSet<usize>,
    /// The first calls of transcripts.
    transcripts: Vec<usize>,
    /// The first calls of hashes, with their stated lengths.
    hashes: Vec<(usize, usize)>,
    /// The words that serve as a child's tag, each with the first calls of transcripts under it, and the count of
    /// hashes under it for each domain and length.
    tags: BTreeMap<u32, (Vec<usize>, BTreeMap<u64, usize>)>,
    /// The domain of each first call, and its tag and salt.
    under: HashMap<usize, (u64, Under)>,
}
/// The word and the constant of a tag, and the source of a salt.
type Under = (Option<u32>, u64, (&'static str, usize));
/// The column of capacity lane l of call n's input.
fn cap_in(n: usize, l: usize) -> u32 {
    (n * COLS + Layout::col_in(CAP0 + l)) as u32
}
impl Rows {
    /// The rows of a circuit, with the column of each entry (matrix, row, column) as `moved` gives it.
    fn of(c: &Circuit, more: More, moved: impl Fn(u8, u32, u32) -> u32) -> Self {
        let (mut lin, mut read) = (BTreeMap::<u32, Vec<_>>::new(), HashSet::new());
        let (mut products, mut results) = (HashMap::<_, [Vec<_>; 2]>::new(), HashMap::new());
        for (sel, row, col, e) in entries(c) {
            let col = moved(sel, row, col);
            if sel == 3 {
                lin.entry(row).or_default().push((col, e));
                continue;
            }
            read.insert(col);
            let place = if row & 16 == 0 { row } else { row & !15 };
            if sel > 0 && col != c.lay.one() as u32 {
                products.entry(place).or_default()[sel as usize - 1].push(col);
                if sel == 2 {
                    let found = results.entry(col).or_insert((vec![], E::ZERO));
                    found.0.push(place);
                    found.1 += e
                }
            }
        }
        let limb =
            |v: &Vec<(u32, E)>, i: usize| v.iter().map(|x| (x.0, x.1.0[i])).filter(|x| x.1 != 0).collect();
        let all = lin.values().flat_map(|v| (0..ED).map(move |i| limb(v, i)));
        let eqs: Vec<Vec<_>> = all.filter(|q: &Vec<_>| !q.is_empty()).collect();
        let mut at = HashMap::<_, Vec<_>>::new();
        for (i, q) in eqs.iter().enumerate() {
            q.iter().for_each(|x| at.entry(x.0).or_default().push(i))
        }
        Self { more, lay: c.lay, eqs, at, read, products, results }
    }
    fn val(&self, c: u32) -> Val {
        let Some([i]) = self.at.get(&c).map(|v| &v[..]) else { return Val::Other };
        let (q, one) = (&self.eqs[*i], self.lay.one() as u32);
        let Some(own) = q.iter().find(|x| x.0 == c) else { return Val::Other };
        let inv = kinv(own.1);
        let k = q.iter().find(|x| x.0 == one).map_or(0, |x| kmul(x.1, inv));
        let rest: Vec<_> = q.iter().filter(|x| x.0 != c && x.0 != one).collect();
        match rest[..] {
            [] => Val::Const(k),
            [&(d, b)] if kmul(b, inv) == 1 => Val::Word(d, k),
            _ => Val::Other,
        }
    }
    /// Whether column d is statement word i, or a row of two entries makes them equal.
    fn states(&self, d: u32, i: usize) -> bool {
        let s = self.lay.stmt(i) as u32;
        let ties = |e: &usize| matches!(self.eqs[*e][..], [(a, x), (b, y)] if x == y && [a, b].contains(&d));
        d == s || self.at.get(&s).is_some_and(|v| v.iter().any(ties))
    }
    /// The source of a start's salt. A squeeze after a chain's first call adds its counter, below 32, to one lane.
    fn salt(&self, cap: &[Val]) -> Option<(&'static str, usize)> {
        let lane = |i: usize| &cap[salt_lane(i) - CAP0];
        let counted = |i: usize, k: u64| k == 0 || (salt_lane(i) == CTR_LANE && k < 32);
        let from = |at: usize| {
            (0..SALT_WORDS)
                .all(|i| matches!(*lane(i), Val::Word(d, k) if self.states(d, at + i) && counted(i, k)))
        };
        if from(Format::MSG) {
            return Some(("stated", 0));
        }
        let ((at, stride, count), fixed) = self.more?;
        if (0..SALT_WORDS).all(|i| *lane(i) == Val::Const(fixed[i])) {
            return Some(("constant", 0));
        }
        (0..count).find(|j| from(at + j * stride)).map(|j| ("own", j))
    }
    fn used(&self, c: u32) -> bool {
        self.read.contains(&c) || self.at.contains_key(&c)
    }
    fn audit(&self) -> Report {
        let (calls, own, mut o) = (self.lay.calls(), self.lay.stmt(Format::LEVEL) as u32, Report::default());
        for n in 0..calls {
            if (0..8).all(|l| !self.used(cap_in(n, l))) {
                o.spare.push(n);
                o.spare_read += usize::from((0..COLS).any(|c| self.used((n * COLS + c) as u32)));
                continue;
            }
            let cap: Vec<Val> = (0..8).map(|l| self.val(cap_in(n, l))).collect();
            let from = |l: usize| match cap[l] {
                Val::Word(d, k)
                    if d as usize % COLS == COL_CAP_OUT + l
                        && (k == 0 || (CAP0 + l == CTR_LANE && k < 32)) =>
                {
                    Some(d as usize / COLS).filter(|&u| u < calls)
                }
                _ => None,
            };
            let plain = matches!(cap[CTR_LANE - CAP0], Val::Word(_, 0) | Val::Const(_));
            o.counted.extend((!plain).then_some(n));
            if let Some(p) = from(0).filter(|p| (1..8).all(|l| from(l) == Some(*p))) {
                o.parent.insert(n, p);
                continue;
            }
            let tag = match cap[IV_LANE - CAP0] {
                Val::Const(k) => Some(("const", k)),
                Val::Word(d, k) => Some((if d == own { "own level +" } else { "child level +" }, k)),
                Val::Other => None,
            };
            let (Some(salt), Some((w, k))) = (self.salt(&cap), tag) else {
                o.other += 1;
                continue;
            };
            *o.salts.entry(salt).or_default() += 1;
            let dom = k >> 16 & 0xff_ffff;
            let word = if let Val::Word(d, _) = cap[IV_LANE - CAP0] { Some(d) } else { None };
            o.under.insert(n, (dom, (word, k & 0xffff, salt)));
            let child = match cap[IV_LANE - CAP0] {
                Val::Word(d, _) if d != own => Some(o.tags.entry(d).or_default()),
                _ => None,
            };
            if k >> 16 == TRANSCRIPT_WORD >> 16 {
                o.starts.insert(("transcript", w, k & 0xffff, 0, salt.0));
                child.filter(|_| plain).into_iter().for_each(|v| v.0.push(n));
                o.transcripts.extend(plain.then_some(n))
            } else if plain && dom != 0 && dom != TRANSCRIPT_WORD >> 16 {
                o.starts.insert(("hash", w, k & 0xffff, dom, salt.0));
                child.into_iter().for_each(|v| *v.1.entry(k).or_default() += 1);
                o.hashes.push((n, (k >> 40) as usize))
            } else {
                o.other += 1;
                continue;
            }
            o.first.push(n)
        }
        // Each later call must lead back to a first call.
        let mut rooted: HashMap<usize, bool> = o.first.iter().map(|n| (*n, true)).collect();
        for &n in o.parent.keys() {
            let (mut path, mut x) = (HashSet::new(), n);
            let ends = loop {
                match (rooted.get(&x), o.parent.get(&x)) {
                    (Some(r), _) => break *r,
                    (None, Some(p)) if path.insert(x) => x = *p,
                    _ => break false,
                }
            };
            rooted.extend(path.into_iter().map(|u| (u, ends)))
        }
        o.no_start = rooted.values().filter(|r| !**r).count();
        o
    }
    /// Whether no call has two next calls with no counter, none follows a call with a counter, and each hash
    /// has no such call, as many calls as its length asks, and fixed zeros past its last word, not at it.
    fn chains_hold(&self, o: &Report) -> bool {
        let (mut next, mut squeezed) = (HashMap::new(), HashSet::new());
        for (&n, &p) in &o.parent {
            if o.counted.contains(&n) {
                squeezed.insert(p);
            } else if next.insert(p, n).is_some() {
                return false;
            }
        }
        o.parent.values().all(|p| !o.counted.contains(p))
            && o.hashes.iter().all(|&(first, len)| {
                let chain: Vec<usize> =
                    core::iter::successors(Some(first), |n| next.get(n).copied()).collect();
                let (last, filled) = (chain[chain.len() - 1], (len + MSG - 1) % MSG + 1);
                let zero = |l: usize| self.val((last * COLS + l) as u32) == Val::Const(0);
                len > 0
                    && chain.len() == ncalls(len)
                    && chain.iter().all(|n| !squeezed.contains(n))
                    && !zero(filled - 1)
                    && (filled..MSG).all(zero)
            })
    }
    /// The sum of other columns to which the one linear row on column c sets it.
    fn form(&self, c: u32) -> Option<Form> {
        let [i] = self.at.get(&c)?[..] else { return None };
        let inv = kinv(self.eqs[i].iter().find(|x| x.0 == c)?.1);
        let mut sum = Form::new();
        self.eqs[i].iter().filter(|x| x.0 != c).for_each(|x| *sum.entry(x.0).or_default() ^= kmul(x.1, inv));
        sum.retain(|_, factor| *factor != 0);
        Some(sum)
    }
    /// The sums that give the capacity of call n, apart from its counter, and the counter.
    fn source(&self, n: usize) -> (Vec<Option<Form>>, u64) {
        let mut cap: Vec<_> = (0..8).map(|l| self.form(cap_in(n, l))).collect();
        let counter = match self.val(cap_in(n, CTR_LANE - CAP0)) {
            Val::Word(d, k) => {
                cap[CTR_LANE - CAP0] = Some([(d, 1)].into());
                k
            }
            _ => 0,
        };
        (cap, counter)
    }
    /// The calls with a counter, under the source of their capacity, in the order of their counters.
    fn squeezes(&self, o: &Report) -> BTreeMap<Vec<Option<Form>>, Vec<(u64, usize)>> {
        let mut all = BTreeMap::<_, Vec<_>>::new();
        for &n in &o.counted {
            let (source, counter) = self.source(n);
            all.entry(source).or_default().push((counter, n))
        }
        all.values_mut().for_each(|calls| calls.sort_unstable());
        all
    }
    /// Whether each call with a counter has the words of the call with its source and no counter, and the counters of
    /// each source are 1, 2 and on.
    fn squeezes_hold(&self, o: &Report) -> bool {
        let plain = o.transcripts.iter().chain(o.parent.keys()).filter(|n| !o.counted.contains(n));
        let mut squeezes = self.squeezes(o);
        let same = |twin: usize, n: usize, l: usize| {
            let (word, copy) = ((twin * COLS + l) as u32, self.form((n * COLS + l) as u32));
            copy.is_some() && (copy == Some([(word, 1)].into()) || copy == self.form(word))
        };
        let mut found = plain.filter_map(|&twin| Some((twin, squeezes.remove(&self.source(twin).0)?)));
        found.all(|(twin, calls)| {
            (1..).zip(calls).all(|(j, (counter, n))| counter == j && (0..MSG).all(|l| same(twin, n, l)))
        }) && squeezes.is_empty()
    }
    /// Whether the one transcript under tag word d absorbs d, and an AND slot holds d to the levels 65 to 127.
    fn tag_holds(&self, d: u32, firsts: &[usize]) -> bool {
        let masked = |a: u32| {
            self.lay.class(a as usize / COLS) == Bank::And
                && a as usize % COLS < ANDS
                && [0, 1, 2].map(|i| self.val(a + (i * ANDS) as u32))
                    == [Val::Word(d, 0), Val::Const(!0x3e), Val::Const(65)]
        };
        let rows = self.at.get(&d).into_iter().flatten();
        matches!(firsts, [n] if self.val((n * COLS + 1) as u32) == Val::Word(d, 0))
            && rows.flat_map(|&e| &self.eqs[e]).any(|x| masked(x.0))
    }
    /// Whether column y holds a message word of a call.
    fn lane(&self, y: u32) -> bool {
        y as usize / COLS < self.lay.calls() && y as usize % COLS < MSG
    }
    /// The calls against whose message words the digest word c is tested: in a linear row, or in a product or a sum
    /// of products, with the groups that partial sums chain to it. None if such a row names a word of another
    /// kind, which a prover could set to fit. A partial sum cancels over its groups, and the digest word does not.
    fn tested(&self, c: u32) -> HashSet<usize> {
        let linear = self.at.get(&c).into_iter().flatten().flat_map(|&e| &self.eqs[e]);
        let mut words: Vec<u32> = linear.map(|x| x.0).filter(|y| *y != c).collect();
        let (mut seen, mut next) = (HashSet::new(), vec![c]);
        let digest = c - c % COLS as u32 + COL_OUT as u32;
        while let Some(x) = next.pop() {
            for place in self.results.get(&x).into_iter().flat_map(|x| &x.0).filter(|p| seen.insert(**p)) {
                let [factors, result] = &self.products[place];
                words.extend(factors);
                for &y in result.iter().filter(|y| !(digest..digest + HW as u32).contains(y)) {
                    let partial = !self.lane(y) && self.results.get(&y).is_some_and(|x| x.1.is_zero());
                    if partial { next.push(y) } else { words.push(y) }
                }
            }
        }
        let all = words.iter().all(|y| self.lane(*y)) && self.results.get(&c).is_none_or(|x| !x.1.is_zero());
        words.into_iter().filter(|_| all).map(|y| y as usize / COLS).collect()
    }
    /// The first call of the chain above each hash, with its last call, if each word of its digest is tested against
    /// words of this one chain, or TOP if the digest is the stated top.
    fn above(&self, o: &Report) -> HashMap<usize, (usize, Option<usize>)> {
        let next: HashMap<usize, usize> = o.parent.iter().map(|(n, p)| (*p, *n)).collect();
        let first = |n: usize| successors(Some(n), |n| o.parent.get(n).copied()).take(1 << 16).last();
        let above = |&(n, len): &(usize, usize)| {
            let last = successors(Some(n), |n| next.get(n).copied()).take(ncalls(len)).last().unwrap();
            let digest = |l: usize| (last * COLS + COL_OUT + l) as u32;
            if (0..HW).all(|l| self.states(digest(l), Format::ROOT + l)) {
                return (n, (last, Some(TOP)));
            }
            let chains: Vec<HashSet<_>> =
                (0..HW).map(|l| self.tested(digest(l)).into_iter().map(first).collect()).collect();
            let one = chains.iter().all(|x| x.len() == 1 && *x == chains[0]);
            (n, (last, chains[0].iter().find(|_| one).copied().flatten()))
        };
        o.hashes.iter().map(above).collect()
    }
    /// Whether each hash climbs by steps of its kind to a transcript or to the top. An opening's tree keeps one tag
    /// and salt all the way. Each other domain has one tag and salt, which the starts fix.
    fn trees_climb(&self, o: &Report) -> bool {
        let above = self.above(o);
        above.iter().all(|(n, (_, up))| {
            let (own, over) = (o.under[n], up.and_then(|u| o.under.get(&u)));
            let under = |domains: [u64; 2]| over.is_some_and(|x| domains.contains(&x.0));
            let step = match own.0 {
                dom::LEAF | dom::NODE => under([dom::NODE, dom::TRANSCRIPT]) && over.unwrap().1 == own.1,
                dom::SHARD | dom::INDEX => under([dom::INDEX; 2]) || *up == Some(TOP),
                _ => under([own.0 | 1, dom::SHARD]),
            };
            let top = successors(*up, |u| above.get(u).and_then(|x| x.1)).take(64).last();
            step && top.is_some_and(|t| t == TOP || o.transcripts.contains(&t))
        })
    }
    /// Whether a circuit that checks this many proofs and folds their claims has these starts and no fault.
    fn clean(&self, must: &[Start], proofs: usize) -> bool {
        let o = self.audit();
        let tagged = must.iter().any(|s| s.1 == "child level +");
        o.spare_read + o.no_start + o.other == 0
            && o.starts == must.iter().copied().collect()
            && self.chains_hold(&o)
            && self.squeezes_hold(&o)
            && o.transcripts.len() == proofs + 1
            && o.tags.len() == if tagged { proofs } else { 0 }
            && o.tags.iter().all(|(d, under)| self.tag_holds(*d, &under.0))
            && o.tags.values().map(|under| &under.1).collect::<HashSet<_>>().len() <= 1
            && self.trees_climb(&o)
    }
    /// Whether the circuit is clean once a spare call takes the given rows, each on the lane's column beside it.
    fn clean_with(&mut self, rows: Vec<(u32, Vec<(u32, u64)>)>, must: &[Start], proofs: usize) -> bool {
        let (len, lanes) = (self.eqs.len(), rows.iter().map(|x| x.0).collect::<Vec<_>>());
        self.at.extend(lanes.iter().zip(len..).map(|(c, i)| (*c, vec![i])));
        self.eqs.extend(rows.into_iter().map(|x| x.1));
        let clean = self.clean(must, proofs);
        self.eqs.truncate(len);
        lanes.iter().for_each(|c| _ = self.at.remove(c));
        clean
    }
    /// The places whose results hold the digest that this call gives, in the order of its words.
    fn places(&self, last: usize) -> Vec<u32> {
        let of = |l: usize| self.results.get(&((last * COLS + COL_OUT + l) as u32));
        let mut places: Vec<u32> = (0..HW).filter_map(of).flat_map(|x| x.0.clone()).collect();
        places.dedup();
        places
    }
    /// Whether the circuit is clean once the message words in these places are the first word of call `to`.
    fn clean_moved(&mut self, places: &[u32], to: usize, must: &[Start], proofs: usize) -> bool {
        let kept: Vec<_> = places.iter().map(|p| (*p, self.products[p].clone())).collect();
        for (p, sides) in &kept {
            let moved = |y: &u32| if self.lane(*y) { (to * COLS) as u32 } else { *y };
            let sides = sides.each_ref().map(|side| side.iter().map(moved).collect());
            self.products.insert(*p, sides);
        }
        let clean = self.clean(must, proofs);
        self.products.extend(kept);
        clean
    }
    /// The rows on the input lanes of call n, written for call s.
    fn copied(&self, n: usize, s: usize, lanes: impl Iterator<Item = usize>) -> Vec<(u32, Vec<(u32, u64)>)> {
        let row = |l: usize| {
            let [from, to] = [n, s].map(|call| (call * COLS + Layout::col_in(l)) as u32);
            let moved = |x: &(u32, u64)| (if x.0 == from { to } else { x.0 }, x.1);
            (to, self.eqs[self.at[&from][0]].iter().map(moved).collect())
        };
        lanes.map(row).collect()
    }
}
/// The starts of a circuit over inner proofs: the key table's tree, the descriptor and its path, the opening's trees,
/// the inner transcript and the fold's.
fn over_inner(table: &'static str, own: &'static str, fold: u64, (lc, ln): (usize, usize)) -> Vec<Start> {
    let hash = |tag, dom, salt| ("hash", "const", tag, dom, salt);
    let code = if table == "constant" { 2 } else { 1 + 2 * u64::from(cfg!(feature = "module")) };
    let shape = (ln as u64) << 8 | 6 << 14 | code << 18;
    let mut v = vec![hash(0, 0x1d, table), hash(1, 0x0a | shape, table), hash(1, 0x0b | shape, table)];
    v.extend((lc > ln).then_some(hash(0, 0x1e, table)));
    v.extend([hash(1, 1, own), hash(1, 2, own), ("transcript", "const", 1, 0, own)]);
    v.push(("transcript", "const", fold, 0, "stated"));
    v
}
/// The starts of a circuit over middle proofs, with those of its own fold.
#[cfg(not(feature = "module"))]
fn over_middle(fold: (&'static str, u64)) -> Vec<Start> {
    let child = |mode, dom| (mode, "child level +", 0, dom, "stated");
    vec![
        child("hash", 1),
        child("hash", 2),
        child("transcript", 0),
        ("transcript", fold.0, fold.1, 0, "stated"),
    ]
}
/// Audits a circuit, then makes faults in it, each of which must fail: a row on a spare call, a start with one salt
/// lane cut, a start under the circuit's own level, a hash with another length, domain or a counter, a missing start,
/// tags on a word that no other row names, trees under a sibling's tag, two hashes of siblings with their tags
/// swapped, an untested digest word, a path to a transcript of another tag or salt, to a row or to itself, the
/// faults of free_words and key_tables, a fork, a call after a counter, a second start of a transcript, a buffer under
/// a used counter, past the next one, on other words, constants or factors or with no call to repeat, a chain closed
/// on itself, and the upper half of a group of products on words of another transcript.
fn calls(c: &Circuit, may: &[Start], more: More, proofs: usize) {
    let mut r = Rows::of(c, more, |_, _, col| col);
    let o = r.audit();
    let own: HashSet<usize> = o.salts.iter().filter(|x| x.0.0 == "own").map(|x| *x.1).collect();
    assert!(own.len() == usize::from(more.is_some()) && more.is_none_or(|m| o.salts.len() == 2 + m.0.2));
    let held = [r.chains_hold(&o), r.squeezes_hold(&o), r.trees_climb(&o)];
    assert!(r.clean(may, proofs), "{:?} {held:?} {:?} {:?}", o.starts, o.transcripts, o.tags);
    for col in o.spare.first().into_iter().flat_map(|s| [0, 30, 50].map(|c| (s * COLS + c) as u32)) {
        r.read.insert(col);
        assert!(!r.clean(may, proofs));
        r.read.remove(&col);
    }
    let (one, level) = (r.lay.one() as u32, r.lay.stmt(Format::LEVEL) as u32);
    for i in 0..=SALT_WORDS {
        let lane = cap_in(o.first[0], if i < SALT_WORDS { salt_lane(i) } else { IV_LANE } - CAP0);
        let row = if i < SALT_WORDS {
            vec![(lane, 1)]
        } else {
            vec![(lane, 1), (level, 1), (one, TRANSCRIPT_WORD)]
        };
        let at = r.at[&lane][0];
        let kept = core::mem::replace(&mut r.eqs[at], row);
        assert!(!r.clean(may, proofs));
        r.eqs[at] = kept;
    }
    for (&(n, len), upper) in o.hashes.iter().step_by(o.hashes.len() / 3 + 1).flat_map(|h| [(h, 0), (h, 1)]) {
        let at = r.at[&cap_in(n, IV_LANE - CAP0)][0];
        let kept = r.eqs[at].clone();
        let by = if upper == 0 { ((len ^ (len - 1)) as u64) << 40 } else { 1 << 39 };
        let own = kept.iter().find(|x| x.0 == cap_in(n, IV_LANE - CAP0)).unwrap().1;
        r.eqs[at].iter_mut().filter(|x| x.0 == one).for_each(|x| x.1 ^= kmul(by, own));
        assert!(!r.clean(may, proofs));
        r.eqs[at] = kept;
    }
    assert!(!r.clean(&[may, &[("hash", "const", 0, 0x20, "stated")]].concat(), proofs));
    let free = |a: &u32| r.lay.free(*a as usize / COLS) >> (*a as usize % COLS) & 1 == 1 && !r.used(*a);
    let fresh = (0..r.lay.top() as u32).rev().find(free).expect("a free word");
    for &d in o.tags.keys() {
        let kept = r.eqs.clone();
        for n in &o.first {
            let at = r.at[&cap_in(*n, IV_LANE - CAP0)][0];
            r.eqs[at].iter_mut().filter(|x| x.0 == d).for_each(|x| x.0 = fresh)
        }
        assert!(!r.clean(may, proofs));
        r.eqs = kept;
    }
    if let [to, from, ..] = o.tags.keys().collect::<Vec<_>>()[..] {
        let kept = r.eqs.clone();
        for (n, _) in &o.hashes {
            let at = r.at[&cap_in(*n, IV_LANE - CAP0)][0];
            r.eqs[at].iter_mut().filter(|x| x.0 == *from).for_each(|x| x.0 = *to)
        }
        assert!(!r.clean(may, proofs), "trees under a sibling's tag");
        r.eqs = kept;
    }
    let above = r.above(&o);
    let like = |a: &(usize, usize), b: &(usize, usize)| {
        let (x, y) = (o.under[&a.0], o.under[&b.0]);
        (a.1, x.0) == (b.1, y.0) && x.1.0 != y.1.0
    };
    if let Some(b) = o.hashes.iter().find(|b| like(&o.hashes[0], b)) {
        let [x, y] =
            [o.hashes[0].0, b.0].map(|n| (r.at[&cap_in(n, IV_LANE - CAP0)][0], o.under[&n].1.0.unwrap()));
        let kept = r.eqs.clone();
        for ((at, from), to) in [(x, y.1), (y, x.1)] {
            r.eqs[at].iter_mut().filter(|z| z.0 == from).for_each(|z| z.0 = to)
        }
        assert!(!r.clean(may, proofs), "two hashes with their tags swapped");
        r.eqs = kept;
    }
    assert!(o.tags.len() < 2 || o.hashes.iter().any(|b| like(&o.hashes[0], b)));
    let ends = |x: &(&usize, &(usize, Option<usize>))| o.transcripts.contains(&x.1.1.unwrap());
    let (&node, &(last, top)) = above.iter().filter(ends).min().expect("a path to a cap");
    let digest = |l: usize| (last * COLS + COL_OUT + l) as u32;
    let kept = r.results.remove(&digest(HW - 1)).expect("a selection among the words of a cap");
    assert!(!r.clean(may, proofs), "a digest word that is not tested");
    r.results.insert(digest(HW - 1), kept);
    let (tag, places) = (o.under[&node].1, r.places(last));
    let row = above.keys().find(|n| o.under[n] == (dom::LEAF, tag) && **n != node).unwrap();
    let fold = *o.transcripts.iter().find(|n| o.under[n].1 != tag).unwrap();
    for (to, from) in [(top.unwrap(), 0), (fold, 0), (fold, 1), (*row, 0), (node, 0)] {
        let clean = r.clean_moved(&places[from..], to, may, proofs);
        assert_eq!(clean, Some(to) == top, "a path that ends in call {to}")
    }
    free_words(&mut r, &o, fresh, fold, may, proofs);
    key_tables(&mut r, &o, fresh, (node, top.unwrap()), may, proofs);
    let long = o.hashes.iter().find(|h| h.1 > MSG).expect("a hash of two calls").0;
    let lane = cap_in(*o.parent.iter().find(|x| *x.1 == long).unwrap().0, CTR_LANE - CAP0);
    let at = r.at[&lane][0];
    let own = r.eqs[at].iter().find(|x| x.0 == lane).unwrap().1;
    r.eqs[at].push((one, own));
    assert!(!r.clean(may, proofs), "a counter in a hash");
    r.eqs[at].pop();
    if let Some(&s) = o.spare.first() {
        let (counted, first) = (*o.counted.iter().min().unwrap(), o.transcripts[0]);
        let mut end = first;
        while let Some((&n, _)) = o.parent.iter().find(|x| *x.1 == end && !o.counted.contains(x.0)) {
            end = n
        }
        for (p, k) in [(long, 0), (long, 1), (first, 0), (first, 1), (end, 1), (counted, 0)] {
            let row = |l: usize| vec![(cap_in(s, l), 1), ((p * COLS + COL_CAP_OUT + l) as u32, 1)];
            let mut rows: Vec<_> = (0..8).map(|l| (cap_in(s, l), row(l))).collect();
            rows[CTR_LANE - CAP0].1.push((one, k));
            assert!(!r.clean_with(rows, may, proofs), "a further call after call {p}, with counter {k}")
        }
        for (&n, k) in o.transcripts.iter().flat_map(|n| [(n, 0), (n, 1)]) {
            let mut rows = r.copied(n, s, CAP0..25);
            let own = rows[CTR_LANE - CAP0].1.iter().find(|x| x.0 == cap_in(s, CTR_LANE - CAP0)).unwrap().1;
            rows[CTR_LANE - CAP0].1.push((one, kmul(k, own)));
            assert!(!r.clean_with(rows, may, proofs), "a second start like call {n}, with counter {k}")
        }
        // A further buffer passes under the next counter alone, and only on the words of the call before it.
        let (j, last) =
            r.squeezes(&o).values().map(|calls| calls[calls.len() - 1]).find(|x| x.0 < 30).unwrap();
        let further = |r: &Rows, k: u64| {
            let mut rows = r.copied(last, s, (CAP0..25).chain(0..MSG));
            let lane = cap_in(s, CTR_LANE - CAP0);
            rows[CTR_LANE - CAP0].1.retain(|x| x.0 != one);
            let own = rows[CTR_LANE - CAP0].1.iter().find(|x| x.0 == lane).unwrap().1;
            rows[CTR_LANE - CAP0].1.push((one, kmul(k, own)));
            rows
        };
        assert!(r.clean_with(further(&r, j + 1), may, proofs));
        for k in [j, j + 2] {
            assert!(!r.clean_with(further(&r, k), may, proofs), "the counter {k} after {j}")
        }
        for l in [0, MSG - 1] {
            let (mut free, mut other) = (further(&r, j + 1), further(&r, j + 1));
            free.remove(8 + l);
            other[8 + l].1.push((fresh, 1));
            assert!(
                !r.clean_with(free, may, proofs) && !r.clean_with(other, may, proofs),
                "another word {l}"
            );
            let mut moved = further(&r, j + 1);
            moved[8 + l].1.retain(|x| x.0 != one);
            moved[8 + l].1.push((one, 5));
            assert!(!r.clean_with(moved, may, proofs), "another constant {l}")
        }
        let mut scaled = further(&r, j + 1);
        let (own, row) = &mut scaled[8];
        row.iter_mut().filter(|x| x.0 != *own && x.0 != one).for_each(|x| x.1 = kmul(x.1, 2));
        assert!(!r.clean_with(scaled, may, proofs), "another factor");
        // A first buffer is held to the words of the call that has no counter.
        let (squeezes, mut chain) = (r.squeezes(&o), successors(Some(end), |n| o.parent.get(n).copied()));
        let p = chain.find(|&n| !squeezes.contains_key(&r.source(n).0)).expect("a call with no buffer");
        let mut rows = r.copied(p, s, CAP0..25);
        let own = rows[CTR_LANE - CAP0].1.iter().find(|x| x.0 == cap_in(s, CTR_LANE - CAP0)).unwrap().1;
        rows[CTR_LANE - CAP0].1.push((one, own));
        let word = |n: usize, l: usize| (n * COLS + l) as u32;
        rows.extend((0..MSG).map(|l| (word(s, l), vec![(word(s, l), 1), (word(p, l), 1)])));
        assert!(r.clean_with(rows.clone(), may, proofs));
        rows[8 + 3].1 = vec![(word(s, 3), 1), (one, 5)];
        assert!(!r.clean_with(rows, may, proofs), "a first buffer on another word")
    }
    let (&later, &top) = o.parent.iter().find(|x| o.first.contains(x.1)).expect("a chain of two calls");
    for l in 0..8 {
        let at = r.at[&cap_in(top, l)][0];
        r.eqs[at] = vec![(cap_in(top, l), 1), ((later * COLS + COL_CAP_OUT + l) as u32, 1)];
    }
    assert!(r.audit().no_start >= 2);
    let wide = |p: &u32| p & 16 != 0 && !c.mats[1].row(*p as usize + 8).is_empty();
    let group = above.values().flat_map(|x| r.places(x.0)).filter(wide).min().expect("a wide selection");
    drop(r);
    let upper = |sel, row, col| {
        if sel == 1 && row & !7 == group + 8 { (fold * COLS) as u32 } else { col }
    };
    assert!(!Rows::of(c, more, upper).clean(may, proofs), "the upper half of a group in another transcript")
}
/// Faults in the words that a step names: a free word among the entries, in the result or in a linear row, a partial
/// sum that does not cancel, a digest word that does, and an earlier group of a long selection on words of another
/// transcript.
fn free_words(r: &mut Rows, o: &Report, fresh: u32, fold: usize, may: &[Start], proofs: usize) {
    let lasts: BTreeSet<usize> = r.above(o).values().filter(|x| x.1 != Some(TOP)).map(|x| x.0).collect();
    let places: Vec<u32> = lasts.iter().flat_map(|n| r.places(*n)).collect();
    let place =
        *places.iter().find(|p| r.products[p][1].iter().any(|y| r.lane(*y))).expect("a narrow selection");
    assert!(r.results.values().all(|x| x.0.len() > 1 || !x.1.is_zero()), "a word in one result has a weight");
    r.results.insert(fresh, (vec![place], E::ONE));
    for side in 0..2 {
        let at = r.products[&place][side].iter().position(|y| r.lane(*y)).unwrap();
        let kept = core::mem::replace(&mut r.products.get_mut(&place).unwrap()[side][at], fresh);
        assert!(!r.clean(may, proofs), "a free word on side {side}");
        r.products.get_mut(&place).unwrap()[side][at] = kept
    }
    r.results.remove(&fresh);
    let linear = lasts.iter().find_map(|n| r.at.get(&((n * COLS + COL_OUT) as u32))).map(|rows| rows[0]);
    let outside = |y: &&u32| **y as usize / COLS >= r.lay.calls();
    let partial = places.iter().find_map(|p| Some((*p, *r.products[p][1].iter().find(outside)?)));
    // Circuits over inner proofs have the first kind of step, and those over middle proofs the second.
    assert!(if o.tags.is_empty() { linear.is_some() } else { partial.is_some() });
    if let Some(at) = linear {
        r.eqs[at].push((fresh, 1));
        assert!(!r.clean(may, proofs), "a free word in a linear row");
        r.eqs[at].pop();
    }
    if let Some((place, y)) = partial {
        r.results.get_mut(&y).unwrap().1 = E::ONE;
        assert!(!r.clean(may, proofs), "a partial sum that does not cancel");
        r.results.get_mut(&y).unwrap().1 = E::ZERO;
        let earlier = *r.results[&y].0.iter().find(|p| **p != place).unwrap();
        let word = *r.products[&place][1].iter().find(|x| **x != y).unwrap();
        let kept = r.results.insert(word, (vec![place, earlier], E::ZERO)).unwrap();
        assert!(!r.clean(may, proofs), "a digest word in both groups");
        r.results.insert(word, kept);
        assert!(!r.clean_moved(&[earlier], fold, may, proofs), "an earlier group in another transcript")
    }
}
/// Faults on the way from a key table to the top: steps to a hash of another kind or to a transcript, a node of the
/// tree of shards above itself, a word of the top that is not tied, and a row or node of a tree tied to the top.
fn key_tables(
    r: &mut Rows,
    o: &Report,
    fresh: u32,
    (node, transcript): (usize, usize),
    may: &[Start],
    proofs: usize,
) {
    let above = r.above(o);
    let kind = |n: usize| o.under.get(&n).map_or(0, |x| x.0 & 0xff);
    let step = |from: u64, to: u64| {
        let fits = |x: &(&usize, &(usize, Option<usize>))| (kind(*x.0), kind(x.1.1.unwrap())) == (from, to);
        above
            .iter()
            .filter(fits)
            .map(|x| (*x.0, r.places(x.1.0), x.1.1.unwrap()))
            .filter(|x| !x.1.is_empty())
            .min()
    };
    let ([row, inner], opening) = (dom::REGISTRY, r.places(above[&node].0));
    let Some((key_node, to_cap, shard)) = step(inner, dom::SHARD) else {
        return assert!(o.hashes.iter().all(|h| [dom::LEAF, dom::NODE].contains(&kind(h.0))));
    };
    let (key_row, to_node, _) = step(row, inner).unwrap();
    let (to_index, between) = (step(dom::SHARD, dom::INDEX), step(dom::INDEX, dom::INDEX));
    assert_eq!([to_index.is_some(), between.is_some()], [may.iter().any(|s| s.3 == dom::INDEX); 2]);
    assert!(r.clean_moved(&to_cap, shard, may, proofs) && r.clean_moved(&to_node, key_node, may, proofs));
    let mut faults = vec![(&to_cap, transcript), (&to_cap, key_row), (&to_node, node)];
    faults.extend([(&opening, key_node), (&opening, shard)]);
    faults.extend(to_index.iter().flat_map(|x| [(&x.1, transcript), (&x.1, key_node)]));
    faults.extend(to_index.iter().map(|x| (&to_cap, x.2)));
    faults.extend(between.iter().map(|x| (&x.1, x.0)));
    for (i, (places, to)) in faults.into_iter().enumerate() {
        assert!(!r.clean_moved(places, to, may, proofs), "step {i} to call {to}")
    }
    let last = above.values().filter(|x| x.1 == Some(TOP)).map(|x| x.0).min().unwrap();
    let digest = |n: usize, l: usize| (n * COLS + COL_OUT + l) as u32;
    for word in (0..HW).map(|l| digest(last, l)) {
        let at = r.at[&word][0];
        let kept = r.eqs[at].clone();
        r.eqs[at].iter_mut().filter(|x| x.0 == word).for_each(|x| x.0 = fresh);
        assert!(!r.clean(may, proofs), "a word of the top that is not tied");
        r.eqs[at] = kept
    }
    let (len, top) = (r.eqs.len(), (0..HW).map(|l| r.lay.stmt(Format::ROOT + l) as u32).collect::<Vec<_>>());
    for n in [key_node, key_row, node] {
        for l in 0..HW {
            r.eqs.push(vec![(digest(above[&n].0, l), 1), (top[l], 1)]);
            r.at.get_mut(&top[l]).unwrap().push(len + l)
        }
        assert!(!r.clean(may, proofs), "call {n} tied to the top");
        r.eqs.truncate(len);
        top.iter().for_each(|s| _ = r.at.get_mut(s).unwrap().pop())
    }
}

/// A context that computes as Native does, on the path of a circuit, and notes the words of each call.
#[derive(Default)]
struct Spy {
    c: Native,
    /// The lanes of each open call, and the count of its message words.
    lanes: HashMap<usize, ([u64; 25], usize)>,
    /// The capacities that transcript calls gave out, with the counter's bits cleared.
    chain: HashSet<Vec<u64>>,
    /// The input of the transcript's last call with no counter, and the capacity that it gave out.
    head: Option<([u64; 25], Vec<u64>)>,
    /// The counter of the last buffer.
    counter: u64,
    /// Whether a call started the transcript again, left its chain for no tree, or drew on other words than the last
    /// or under another counter than the next, or a row off the paths read what a hash gave.
    strayed: bool,
    /// The values that come from a digest or a capacity, and whether a sum of such values gave zero since the last row.
    hashed: RefCell<HashSet<[u64; ED]>>,
    cancelled: Cell<bool>,
    /// The tags under which transcripts, rows and nodes of the opening's trees start.
    tags: BTreeSet<u64>,
    /// Each absorbed word with the number of its first call, and the count of absorbed words after each call.
    absorbed: HashMap<u64, usize>,
    counts: Vec<usize>,
    /// Each output word of a transcript call with the call's number and lane, and those that the verifier used.
    given: HashMap<u64, (usize, usize)>,
    drawn: RefCell<BTreeSet<(usize, usize)>>,
    /// The message words and the digest of each hash, and the hash that each capacity continues.
    hashes: Vec<(Vec<u64>, Vec<u64>)>,
    goes_on: HashMap<Vec<u64>, usize>,
    /// The words of the last run of joins, whether it goes on, the digest words tested against a node and a cap, and the caps' words.
    joined: RefCell<Vec<Vec<u64>>>,
    joining: Cell<bool>,
    tested: [HashSet<u64>; 2],
    caps: HashSet<u64>,
}
impl Spy {
    fn uses(&self, v: &E) {
        self.joining.set(false);
        self.drawn.borrow_mut().extend(self.given.get(&v.0[0]).filter(|_| v.is_k()))
    }
    /// The value v, which comes from a hash if one of its parts does.
    fn of(&self, parts: &[E], v: E) -> E {
        let mut hashed = self.hashed.borrow_mut();
        if parts.iter().any(|x| hashed.contains(&x.0)) {
            if v.is_zero() { self.cancelled.set(true) } else { _ = hashed.insert(v.0) }
        }
        v
    }
    /// Selectors may not come from a hash.
    fn selects(&mut self, by: &[E]) {
        self.strayed |= by.iter().any(|x| self.hashed.get_mut().contains(&x.0))
    }
    /// A row of a selection tests the words joined last against those joined before. No other row may read a value
    /// that comes from a hash.
    fn row(&mut self, read: &[&[E]], what: &str) {
        let mut joined = self.joined.take();
        let hashed = read.iter().copied().flatten().any(|x| self.hashed.get_mut().contains(&x.0));
        let hashed = self.cancelled.take() || hashed;
        let Some(k) = ["merkle node", "merkle cap"].iter().position(|x| *x == what) else {
            return self.strayed |= hashed;
        };
        self.tested[k].extend(joined.pop().into_iter().flatten());
        self.caps.extend(joined.into_iter().flatten().filter(|_| k == 1))
    }
    /// The words hashed on a path that climbs to a cap.
    fn rooted(&self) -> HashSet<u64> {
        let mut under = HashSet::new();
        for (words, digest) in self.hashes.iter().rev() {
            let all = |set: &HashSet<u64>| digest.iter().all(|w| set.contains(w));
            if all(&self.tested[1]) || (all(&self.tested[0]) && all(&under)) {
                under.extend(words)
            }
        }
        under
    }
}
impl Ctx for Spy {
    type V = E;
    fn c(&self, e: E) -> E {
        e
    }
    fn add(&self, a: &E, b: &E) -> E {
        self.uses(a);
        self.uses(b);
        self.of(&[*a, *b], *a + *b)
    }
    fn scale(&self, a: &E, e: E) -> E {
        self.uses(a);
        self.of(&[*a, e], *a * e)
    }
    fn val(&self, a: &E) -> E {
        self.uses(a);
        *a
    }
    fn hint_k(&mut self, v: u64) -> E {
        E::from_k(v)
    }
    fn hint_e(&mut self, v: E) -> E {
        v
    }
    fn assert_mul(&mut self, a: &E, b: &E, c: &E, what: &'static str) {
        self.selects(&[*a]);
        self.row(&[&[*b, *c]], what)
    }
    fn assert_dot(&mut self, a: &[E], b: &[E], c: &E, what: &'static str) {
        self.selects(a);
        self.row(&[b, &[*c]], what)
    }
    fn assert_eq_k(&mut self, a: &E, b: &E, what: &'static str) {
        self.uses(a);
        self.uses(b);
        self.joined.replace(vec![vec![b.0[0]], vec![a.0[0]]]);
        self.row(&[&[*a, *b]], what)
    }
    fn join(&self, w: &[E]) -> E {
        if !self.joining.get() {
            self.joined.take();
        }
        self.joined.borrow_mut().push(w.iter().map(|x| x.0[0]).collect());
        let joined = (0..w.len()).fold(E::ZERO, |s, i| s + self.scale(&w[i], E::basis(i)));
        self.joining.set(true);
        self.of(w, joined)
    }
    fn put_group(&mut self, a: &[E], b: &[E], c: &E) {
        self.uses(c);
        self.row(&[a, b, &[*c]], "")
    }
    fn partials(&self, a: &[E], b: &[E]) -> Vec<E> {
        self.c.partials(a, b)
    }
    fn check(&mut self, _: bool, _: &'static str) {}
    fn assert_zero(&mut self, a: &E, _: &'static str) {
        self.row(&[&[*a]], "")
    }
    fn assert_zero_k(&mut self, a: &E, _: &'static str) {
        self.row(&[&[*a]], "")
    }
    fn limbs(&self, a: &E) -> [E; ED] {
        self.c.limbs(a).map(|x| self.of(&[*a], x))
    }
    fn each<R>(&mut self, _: &'static str, n: usize, mut f: impl FnMut(&mut Self, usize) -> R) -> Vec<R> {
        (0..n).map(|i| f(self, i)).collect()
    }
    fn par_each<R: Send>(
        &mut self,
        s: &'static str,
        n: usize,
        f: impl Fn(&mut Self, usize) -> R + Sync,
    ) -> Vec<R> {
        self.each(s, n, f)
    }
    fn set_salt(&mut self, salt: [E; SALT_WORDS]) {
        self.c.set_salt(salt)
    }
    fn salt(&self) -> Option<&[E; SALT_WORDS]> {
        self.c.salt()
    }
    fn open_call(&mut self) -> usize {
        self.c.open_call()
    }
    fn slot_free(&mut self, id: usize, i: usize, v: u64) -> E {
        self.slot_fix(id, i, &E::from_k(v));
        E::from_k(v)
    }
    fn slot_fix(&mut self, id: usize, i: usize, v: &E) {
        self.uses(v);
        let call = self.lanes.entry(id).or_default();
        (call.0[i], call.1) = (v.0[0], call.1 + usize::from(i < MSG));
        self.c.slot_fix(id, i, v)
    }
    fn run_call(&mut self, id: usize) -> Out<E> {
        let ((x, n), out) = (self.lanes.remove(&id).unwrap_or_default(), self.c.run_call(id));
        let clear = |cap: &[u64]| {
            let mut cap = cap.to_vec();
            cap[CTR_LANE - CAP0] &= !31;
            cap
        };
        let plain = |v: &[E]| v.iter().map(|v| v.0[0]).collect::<Vec<_>>();
        let (start, cap) = (x[IV_LANE] >> 16 == TRANSCRIPT_WORD >> 16, plain(&out.cap));
        if start || self.chain.contains(&clear(&x[CAP0..])) {
            let fresh = self.head.as_ref().map_or(x[CTR_LANE] & 31 == 0, |h| h.1 == x[CAP0..]);
            // A further squeeze repeats the input of the last call with no counter, under the next counter up to 31.
            self.counter = if fresh { 0 } else { self.counter + 1 };
            let again = |h: &([u64; 25], _)| {
                self.counter < 32
                    && (0..25).all(|l| h.0[l] ^ x[l] == if l == CTR_LANE { self.counter } else { 0 })
            };
            self.strayed |= !fresh && !self.head.as_ref().is_some_and(again);
            self.tags.extend(start.then_some(x[IV_LANE] & 0xffff));
            let call = self.counts.len();
            self.counts.push(self.counts.last().unwrap_or(&0) + if fresh { n } else { 0 });
            x[..n].iter().for_each(|w| _ = self.absorbed.entry(*w).or_insert(call));
            self.given.extend(plain(&out.o).into_iter().enumerate().map(|(l, w)| (w, (call, l))));
            self.chain.insert(clear(&cap));
            if fresh {
                self.head = Some((x, cap))
            }
        } else {
            let h = self.goes_on.remove(&x[CAP0..]).unwrap_or(self.hashes.len());
            if h == self.hashes.len() {
                // A call off the chain must start the hash of a row or a node, under the salt.
                let salted = |s: &[E; SALT_WORDS]| (0..SALT_WORDS).all(|i| s[i].0[0] == x[salt_lane(i)]);
                self.strayed |= !self.c.salt().is_some_and(salted);
                let of_tree = [dom::LEAF, dom::NODE].contains(&(x[IV_LANE] >> 16 & 0xff_ffff));
                self.strayed |= !of_tree && !dom::REGISTRY.contains(&(x[IV_LANE] >> 16 & 0xff));
                self.tags.extend(of_tree.then_some(x[IV_LANE] & 0xffff));
                self.hashes.push(Default::default())
            }
            self.hashed.get_mut().extend(out.o.iter().map(|v| v.0));
            self.hashes[h].0.extend(&x[..n]);
            self.hashes[h].1 = plain(&out.o);
            self.goes_on.insert(cap, h);
        }
        self.hashed.get_mut().extend(out.cap.iter().map(|v| v.0));
        out
    }
    fn and(&mut self, a: &E, b: &E) -> E {
        self.and_wires(a, b)[2]
    }
    fn and_wires(&mut self, a: &E, b: &E) -> [E; 3] {
        self.uses(a);
        self.uses(b);
        self.row(&[&[*a, *b]], "");
        self.c.and_wires(a, b)
    }
    fn stmt_word(&mut self, _: usize, v: u64) -> E {
        E::from_k(v)
    }
}
/// Distinct words.
fn words(seed: u64, n: usize) -> Vec<u64> {
    (1..=n as u64).map(|i| (seed << 24 | i).wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect()
}
/// What a verifier reads: the counts of proof words that the transcript absorbs, that lie under a path to a cap alone,
/// and that do neither, the count of drawn words, and a sum over the count of absorbed words before each.
type Reads = ([usize; 3], usize, u32);
/// The reads of a run, and the place of the first proof word that the transcript does not absorb. None if a cap is
/// not absorbed, a statement word is not absorbed before the first challenge, the transcript is not one chain, or a
/// tree of the opening has another tag than the transcript.
fn reads(statement: &[u64], proof: &[u64], run: impl FnOnce(&mut Spy)) -> Option<(Reads, usize)> {
    let mut spy = Spy::default();
    spy.set_salt(core::array::from_fn(|i| E::from_k(64 * (i as u64 + 1))));
    run(&mut spy);
    let (rooted, drawn) = (spy.rooted(), spy.drawn.take());
    let kind =
        |w: &u64| [spy.absorbed.contains_key(w), rooted.contains(w), true].iter().position(|x| *x).unwrap();
    let counts = [0, 1, 2].map(|k| proof.iter().filter(|w| kind(w) == k).count());
    let order = drawn.iter().fold(0u32, |s, x| s.wrapping_mul(0x0100_0193) ^ spy.counts[x.0] as u32);
    let early = |w: &u64| spy.absorbed.get(w).is_some_and(|&call| drawn.first().is_some_and(|x| call <= x.0));
    let one_chain = !spy.strayed && spy.tags.len() == 1;
    (one_chain && statement.iter().all(early) && spy.caps.iter().all(|w| kind(w) == 0)).then(|| {
        ((counts, drawn.len(), order), proof.iter().position(|w| kind(w) != 0).unwrap_or(proof.len()))
    })
}
fn wires(seed: u64, n: usize) -> Vec<E> {
    words(seed, n).into_iter().map(E::from_k).collect()
}
/// The pinned reads of each verifier. A change of the count of words before a challenge moves its line.
const PINNED: [(&str, Reads); 17] = [
    ("module each 8", ([29287, 57655, 0], 3664, 871876667)),
    ("module each 10", ([32269, 69978, 0], 3961, 4196082269)),
    ("module each 12", ([37403, 87466, 0], 4305, 2273285228)),
    ("ring each 8", ([21943, 57255, 0], 3664, 2524229307)),
    ("ring each 10", ([24925, 69434, 0], 3961, 1247725325)),
    ("ring each 12", ([30059, 86666, 0], 4305, 7528380)),
    ("ring one 8", ([21943, 57255, 0], 3664, 1435161403)),
    ("ring one 10", ([24925, 69434, 0], 3961, 3428031165)),
    ("ring any 6", ([21886, 62176, 0], 3759, 329723272)),
    ("ring any 8", ([24772, 72755, 0], 4020, 2675680421)),
    ("ring any 10", ([29786, 80438, 0], 4312, 1716365992)),
    ("ring middle 8", ([6063, 17152, 0], 900, 2221367333)),
    ("ring middle 10", ([6063, 17572, 0], 900, 2926584597)),
    ("ring middle 14", ([6063, 17572, 0], 900, 1976190741)),
    ("ring fold 8", ([364, 0, 0], 184, 1185712608)),
    ("ring fold 10", ([364, 0, 0], 184, 1185712608)),
    ("ring fold 14", ([364, 0, 0], 184, 1185712608)),
];
fn pinned(name: String, found: Reads) {
    let name = format!("{} {name}", if cfg!(feature = "module") { "module" } else { "ring" });
    assert!(PINNED.contains(&(&name, found)), "{name}: {found:?}")
}
/// The reads of an inner proof on a statement, whose parts have the given seeds and lengths. The digest words enter
/// the transcript.
fn inner_reads(
    name: String,
    parts: &[(u64, usize)],
    count: u64,
    len: usize,
    run: impl FnOnce(&mut Spy, &[u64]),
) {
    let statement: Vec<u64> = parts.iter().flat_map(|p| words(p.0, p.1)).chain([count]).collect();
    let proof = words(4, len);
    let (found, first) =
        reads(&statement, &proof, |c| run(c, &proof)).expect("caps and statement are absorbed");
    assert!(found.0[2] == 0 && first > crate::lattice::inner::digest::WORDS);
    pinned(name, found)
}
/// The reads of the two-layer inner verifier over shards of 2^ln indices.
fn reads_each(ln: usize) {
    let s = InnerSystem::registered(ln);
    let parts = [(2, com_words(&s)), (3, (1 << ln) / 64), (8, 7)];
    let [com, bits, digest] = parts.map(|p| wires(p.0, p.1));
    inner_reads(format!("each {ln}"), &parts, 200, crate::forms::common::inner_words(&s), |c, proof| {
        let _ = crate::forms::inner::verify_each(&s, c, &digest, &com, &bits, 200, proof, |_, _| E::ZERO);
    })
}
/// The circuit of the two-layer form over one inner proof, in its pinned layout.
fn two_layer_circuit(class: two_layer::Class) -> Circuit {
    use crate::outer::place::{Goal, Memo, place_with};
    let label = two_layer::forms(class)[0].label();
    let pin = &two_layer_pins().iter().find(|p| p.pin.label == label).unwrap().pin;
    let (st, k) = shapes(pin.prefix()).unwrap();
    let (sys, ty0) = (InnerSystem::registered(class.ln), crate::forms::systems::DATA_CODE);
    let base = crate::forms::inner::wirings::StackedInner { sys, st, ty0 };
    place_with(two_layer::record(class, 1, &base), &Goal::default(), Some(k[0].lay), &mut Memo::default())
        .unwrap()
}

/// A toy verifier in the right order, and with nineteen faults: words in no call, words hashed under no path, a
/// challenge before its message, a statement word after the first challenge, a new start after the statement, a row
/// under another tag, and further buffers under one counter, past the next, past 31, on another word (in each lane),
/// under counters past 31 after a later call (twice), with a change in other lanes of the capacity (four times, one of
/// them in each salt lane but the counter's), the hash of a row under another salt (in each lane), a late repeat of
/// the first call under another domain, and a call on other words under another domain.
#[test]
fn faults_of_reading_are_found() {
    use crate::outer::opening::hash_row;
    let (proof, statement) = (words(1, 40), words(2, 1));
    let on = |fault: usize, lane: usize| {
        let found = reads(&statement, &proof, |c| {
            let mut tr = Verifier::new_const(c, &proof, 1);
            let state = |c: &mut Spy, tr: &mut Verifier<Spy>| tr.absorb(c, &E::from_k(statement[0]));
            if fault != 4 {
                state(c, &mut tr)
            }
            if fault == 5 {
                tr.boundary(c);
                tr = Verifier::new_const(c, &proof, 1)
            }
            tr.read_ks(c, 15);
            tr.chal(c);
            let first = c.head.as_ref().unwrap().0;
            let further = |c: &mut Spy, counters: &[u64]| {
                for j in counters {
                    let last = if fault == 20 { first } else { c.head.as_ref().unwrap().0 };
                    let (mut x, id) = (last, c.open_call());
                    let lanes = [CTR_LANE, CTR_LANE - 1, IV_LANE, IV_LANE, CTR_LANE];
                    x[*lanes.get(fault.saturating_sub(14)).unwrap_or(&IV_LANE)] ^= j;
                    x[lane] ^= u64::from([10, 18, 19].contains(&fault));
                    x[3] ^= u64::from(fault == 16 || fault == 22);
                    (0..MSG).chain(CAP0..25).for_each(|l| c.slot_fix(id, l, &E::from_k(x[l])));
                    c.run_call(id);
                }
            };
            // Runs 13 and 14 draw further buffers as they should, and run 21 hashes a row.
            let all: Vec<u64> = (1..=32).collect();
            match fault {
                7 => further(c, &[1, 1]),
                8 => further(c, &[1, 3]),
                9 => further(c, &all),
                10 | 18 => further(c, &[1]),
                13 => further(c, &all[..31]),
                16 => further(c, &[1 << 40]),
                17 | 22 => further(c, &[1 << 16]),
                19 | 21 => further(c, &[(dom::TRANSCRIPT ^ dom::LEAF) << 16]),
                _ => {}
            }
            if fault == 4 {
                state(c, &mut tr)
            }
            match fault {
                1 => _ = tr.hints(3),
                2 | 6 => _ = hash_row(c, &E::from_k(fault as u64 / 2), 1, &tr.hints(3)),
                _ => _ = tr.read_ks(c, 3),
            }
            tr.read_ks(c, 6);
            if fault == 3 {
                tr.chal(c);
            }
            tr.read_ks(c, 16);
            if fault != 3 {
                tr.chal(c);
            }
            match fault {
                11 => further(c, &[1 << 63, 1 << 63]),
                12 => further(c, &[1, 33, 33]),
                14 => further(c, &all[..31]),
                15 => further(c, &[1, 1]),
                20 => further(c, &[1 << 16]),
                _ => {}
            }
            tr.boundary(c)
        });
        found.map(|x| x.0)
    };
    let run = |fault: usize| on(fault, 0);
    let right = run(0).unwrap();
    assert_eq!((right.0, right.1), ([40, 0, 0], 8));
    assert_eq!([1, 2].map(|f| run(f).unwrap().0), [[37, 0, 3]; 2]);
    assert!(run(3).is_some_and(|x| (x.0, x.1) == (right.0, right.1) && x.2 != right.2));
    assert_eq!([13, 14, 21].map(run), [Some(right); 3]);
    assert_eq!([4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 20, 22].map(run), [None; 13]);
    for lane in (0..SALT_WORDS).map(salt_lane) {
        assert!((lane == CTR_LANE || on(18, lane).is_none()) && on(19, lane).is_none(), "lane {lane}")
    }
    assert!((0..MSG).all(|lane| on(10, lane).is_none()))
}
/// A step of a path may read a digest, but not as a selector. Each other kind of row may read neither a digest nor a
/// capacity, nor what sums, multiples, joins, limbs and bits make of them.
#[test]
fn draws_from_a_hash_are_found() {
    use crate::outer::opening::{hash_row, select_cap};
    type Read = fn(&mut Spy, [E; 3]);
    // Each kind of row, with the count of values that it reads.
    let rows: [(usize, Read); 10] = [
        (1, |c, x| c.assert_mul(&x[0], &x[1], &x[2], "merkle node")),
        (2, |c, x| c.assert_dot(&x[..2], &[E::ONE; 2], &x[2], "merkle cap")),
        (3, |c, x| c.assert_mul(&x[0], &x[1], &x[2], "")),
        (3, |c, x| c.assert_dot(&x[..1], &x[1..2], &x[2], "")),
        (3, |c, x| c.put_group(&x[..1], &x[1..2], &x[2])),
        (2, |c, x| c.assert_eq_k(&x[0], &x[1], "")),
        (2, |c, x| _ = c.and(&x[0], &x[1])),
        (1, |c, x| c.assert_zero(&x[0], "")),
        (1, |c, x| c.assert_zero_k(&x[0], "")),
        (1, |c, x| _ = c.bits(&x[0])),
    ];
    let made: [fn(&Spy, E) -> E; 7] = [
        |_, x| x,
        |c, x| c.add(&E::ONE, &x),
        |c, x| c.add(&x, &E::ONE),
        |c, x| c.scale(&x, E::from_k(2)),
        |c, x| c.scale(&E::from_k(2), x),
        |c, x| c.join(&[E::ONE, x]),
        |c, x| c.limbs(&c.add(&x, &E([1; ED])))[0],
    ];
    let (proof, statement) = (words(1, 2 * HW + 3), words(2, 1));
    let run = |source: usize, make: fn(&Spy, E) -> E, at: usize, read: Read| {
        reads(&statement, &proof, |c| {
            let mut tr = Verifier::new_const(c, &proof, 1);
            tr.absorb(c, &E::from_k(statement[0]));
            let cap = tr.read_digests(c, 2);
            let challenge = tr.chal_k(c);
            c.uses(&challenge);
            let digest = hash_row(c, &E::ONE, dom::LEAF, &tr.hints(3)).1;
            select_cap(c, &cap, 1, &digest);
            let capacities = [&c.head.as_ref().unwrap().1, c.goes_on.keys().next().unwrap()];
            let [chain, hash] = capacities.map(|x| E::from_k(x[0]));
            let mut x = [E::ONE; 3];
            x[at] = make(c, [challenge, digest[HW - 1], chain, hash][source]);
            read(c, x)
        })
    };
    for (i, (count, read)) in rows.into_iter().enumerate() {
        for (at, make) in (0..count).flat_map(|at| made.map(|m| (at, m))) {
            let taken = [0, 1, 2, 3].map(|source| run(source, make, at, read).is_some());
            assert_eq!(taken, [true, false, false, false], "row {i}, value {at}")
        }
    }
    assert_eq!(run(1, made[0], 0, |_, _| {}).unwrap().0.0, [2 * HW, 3, 0])
}
#[test]
fn the_calls_over_one_inner_proof() {
    let starts = over_inner("stated", "stated", 65534, (8, 8));
    calls(&two_layer_circuit(two_layer::Class { lc: 8, ln: 8 }), &starts, None, 1)
}
#[test]
fn all_two_layer_systems() {
    for (lc, ln) in [(8, 8), (10, 10), (14, 12)] {
        for q in pinned_two_layer(two_layer::Class { lc, ln }).unwrap() {
            calls(&q.sys.circs()[0], &over_inner("stated", "stated", 65534, (lc, ln)), None, q.form.k)
        }
        reads_each(ln)
    }
}
#[cfg(not(feature = "module"))]
#[test]
fn all_tree_systems() {
    use crate::outer::fold::{Fixed, fold_acc_fixed};
    use crate::outer::system::{Claim, Proof, SystemProve, verify_inner_format};
    for class in tree::CLASSES {
        let (a, tops) = pinned_tree(class).unwrap();
        calls(
            &a.sys.circs()[tree::WRAP_CODE],
            &over_inner("stated", "stated", 64, (class.lc, class.ln)),
            None,
            1,
        );
        calls(&a.sys.circs()[tree::JOIN_CODE], &over_middle(("own level +", 1)), None, 2);
        for (t, children) in tops.iter().zip(tree::CHILDREN) {
            calls(&t.sys.circs()[0], &over_middle(("const", 65534)), None, children)
        }
        let (k, st) = (&a.sys.kinds[0], a.sys.st);
        // The fast evaluator at points with no Boolean coordinate, as an accumulator has them.
        let mut rng = crate::outer::field::CheckRng::new(class.lc as u64);
        let points = [rng.es(st.vars()), rng.es(st.vars())];
        assert!(points.iter().all(|p| a.sys.table_value_fast(p) == a.sys.table_value(p)));
        let mut pf = Proof { ty: 0, stmt: words(5, k.fmt.len()), words: vec![] };
        (pf.stmt[0], pf.stmt[Format::LEVEL]) = (1, 67);
        pf.words = words(6, verify_inner_format(&st, k, &mut Native::new(), 1, tree::JOIN_CODE, &pf).1);
        let stated: Vec<u64> = (1..pf.stmt.len()).filter(|&i| !k.fmt.is_pad(i)).map(|i| pf.stmt[i]).collect();
        let found = reads(&stated, &pf.words, |c| {
            let _ = verify_inner_format(&st, k, c, 1, tree::JOIN_CODE, &pf);
        });
        pinned(format!("middle {}", class.lc), found.unwrap().0);
        // A fold absorbs each word of its claims and of its proof.
        let (n, proof) = (st.vars(), words(7, ED * (2 * st.vars() + 1)));
        let stated: Vec<u64> = words(10, 4 * ED * (n + 1)).into_iter().chain(words(9, 7)).collect();
        let elements: Vec<E> = stated.as_chunks().0.iter().map(|w| E(*w)).collect();
        let claims: Vec<_> = elements.chunks_exact(n + 1).map(|x| (x[..n].to_vec(), x[n])).collect();
        let found = reads(&stated, &proof, |c| {
            fold_acc_fixed(&st, c, &E::from_k(67), Fixed::NONE, &wires(9, 7), &claims, |_: &[Claim<E>], _| {
                proof.clone()
            })
        });
        pinned(format!("fold {}", class.lc), found.unwrap().0);
        let s = &a.base.sys;
        let parts = [(2, com_words(s)), (3, (1 << class.ln) / 64), (8, 27)];
        let ([com, bits, lanes], len) =
            (parts.map(|p| wires(p.0, p.1)), crate::forms::common::inner_words(s));
        inner_reads(format!("one {}", class.ln), &parts, 200, len, |c, proof| {
            let _ = crate::forms::inner::verify(s, c, &lanes, &com, &bits, 200, proof);
        })
    }
}
#[cfg(not(feature = "module"))]
#[test]
fn all_systems_for_unregistered_keys() {
    let salt = crate::lattice::inner::key_table::table_salt();
    for q in pinned_any().unwrap() {
        let at = q.sys.kinds[0].fmt.payload_at() + 8;
        let more = Some(((at, any_keys::SHOWN, q.form.k), salt));
        calls(
            &q.sys.circs()[0],
            &over_inner("constant", "own", 65534, (q.form.ln, q.form.ln)),
            more,
            q.form.k,
        )
    }
    for n in [6, 8, 10] {
        let s = InnerSystem::any(n);
        let parts = [(2, com_words(&s)), (8, 7)];
        let [com, digest] = parts.map(|p| wires(p.0, p.1));
        inner_reads(format!("any {n}"), &parts, 40, any_keys::inner_words(&s), |c, proof| {
            let _ =
                crate::forms::inner_any_keys::verify(&s, c, &digest, &com, &E::from_k(40), proof, |_, _| {
                    E::ZERO
                });
        })
    }
}
#[cfg(not(feature = "module"))]
#[test]
fn all_systems_near_category_3() {
    use crate::forms::common::ParamSet;
    for f in crate::forms::level3::FORMS.into_iter().filter(|f| f.param_set == ParamSet::Small) {
        let starts = over_inner("stated", "stated", 65534, (f.ln, f.ln));
        calls(&pinned_level3(f).unwrap().sys.circs()[0], &starts, None, 1)
    }
}

/// The two decoders give one list for each pin, and the encoder gives the file back.
#[cfg(not(feature = "module"))]
#[test]
fn the_two_decoders_agree() {
    use crate::outer::terms::{Pack, Terms};
    use aggregate_verify::prover as read;
    let outer = [read::pins_module(), read::pins_ring(), read::pins_tree(), read::pins(), read::any::pins()];
    let all: Vec<_> = outer.into_iter().flatten().map(|p| &p.pin).chain(read::pins_middle()).collect();
    let plain = |file: &[u8]| Terms::decode(file).map(|t| crate::outer::plain_lists::write(&t));
    for p in &all {
        assert!(plain(p.terms()).ok() == read::plain_terms(p));
        assert!(Terms::decode(p.terms()).unwrap().encode() == p.terms())
    }
    assert!(all.len() == 59 && plain(all[0].terms()).ok() != read::plain_terms(all[58]))
}
