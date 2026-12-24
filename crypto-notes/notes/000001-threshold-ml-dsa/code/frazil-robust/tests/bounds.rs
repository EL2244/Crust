//! The sizes that a dispute meets at the caps of the specification (proofs/frazil-robust-disputes.md).
#![cfg(feature = "lab")]

use frazil::items::MOST;
use frazil::key::GROUP_BYTES;
use frazil::profile::{CIRCLE, MOST_POSITIONS};
use frazil::view::COMMITMENT;
use frazil_robust::audit::{self, SUMS, Sums};
use frazil_robust::batch::{self, DESCRIBED, Layout, Opening};
use frazil_robust::items::{Order, Source, Told};
use frazil_robust::story::{self, Open, Position, Quarrel, Step, Story};
use frazil_robust::{Abort, Group, Profile, case, key_for_claims};
use seed_engine::Set;
use seed_engine::firm::account::{MOST as STATEMENT, MOST_BYTES, MOST_VIEWS, Record, Sent, Sheet, summarize};
use seed_engine::firm::claims::Roster;
use seed_engine::firm::dispute::{Basic, MOST_QUESTIONS};
use seed_engine::firm::mirror::Mirror;
use seed_engine::firm::spot::ENDS;
use seed_engine::firm::tally::Birth;
use seed_engine::firm::{Data, Fault, Lam};
use seed_engine::fq::F;
use seed_engine::k::K;
use seed_engine::keys::{Long, Terms};
use seed_engine::large::Six;
use seed_engine::program::{Plan, Ring};
use seed_engine::relay::Relay;
use std::collections::BTreeSet;

/// The number after a word in a text, if the word is there.
fn maybe(text: &str, word: &str) -> Option<usize> {
    let rest = &text[text.find(word)? + word.len()..];
    rest[..rest.find(|c: char| !c.is_ascii_digit())?].parse().ok()
}

fn after(text: &str, word: &str) -> usize {
    maybe(text, word).unwrap()
}

/// The text between two words.
fn between<'a>(text: &'a str, from: &str, to: &str) -> &'a str {
    let rest = &text[text.find(from).unwrap() + from.len()..];
    &rest[..rest.find(to).unwrap()]
}

/// The entries of one list of a printed plan.
fn entries<'a>(text: &'a str, from: &str, to: &str, head: &'a str) -> Vec<&'a str> {
    between(text, from, to).split(head).skip(1).collect()
}

fn is(x: &str, key: &str, any: &[&str]) -> bool {
    let rest = &x[x.find(key).unwrap() + key.len()..];
    any.iter().any(|k| rest.starts_with(k))
}

/// The numbers of the wires in a text.
fn wires(x: &str) -> Vec<usize> {
    x.split("Wire(").skip(1).map(|w| after(w, "")).collect()
}

/// 0 for bits, n for values modulo 2^n, and nothing for whole values.
fn small(x: &str) -> Option<usize> {
    if is(x, "ring: ", &["Bit"]) { Some(0) } else { maybe(x, "ring: Z(") }
}

struct Setting {
    p: Profile,
    group: Group,
    terms: Terms,
    m: usize,
}

impl Setting {
    fn slots(&self) -> usize {
        self.m - 2 * self.p.f
    }

    /// A batch among the lowest or the highest m holders.
    fn source(&self, high: bool, [attempts, kits]: [usize; 2], short: bool, tag: u8) -> Source {
        let body = Order { attempts, kits, coins: MOST[2], short, late: [tag; 32] }.encode();
        let preparers: Set = ((1 << self.m) - 1) << (high as usize * (self.p.n - self.m));
        let (kid, setup) = (self.group.kid, self.group.setup);
        Source::new(&self.group, Birth { kid, setup, preparers, body, held: [0; 64], salts: [0; 64] })
            .unwrap()
    }
}

/// Each f from 1 to 8 with each count of preparers.
fn settings() -> Vec<Setting> {
    let one = |f: usize, m| {
        let p = Profile::robust(f).unwrap();
        let group = Group::decode(&[&p.encode()[..], &[0; GROUP_BYTES - 5]].concat()).unwrap();
        let terms = Terms { n: p.n, f, holders: [0; 64], long: Long::Aes, slots: p.slots };
        Setting { p, group, terms, m }
    };
    (1..=8).flat_map(|f| (2 * f + 1..=3 * f + 1).map(move |m| one(f, m))).collect()
}

/// For bits and for values modulo 2^n: rows, terms of X or Y, terms of Z. Then by round the bits, the places of bits and
/// the units at places of small values.
#[derive(Clone)]
struct Counts {
    sums: [[usize; 3]; 2],
    rounds: Vec<[usize; 3]>,
}

fn counts(text: &str) -> Counts {
    let mut out = Counts { sums: [[0; 3]; 2], rounds: vec![[0; 3]; 256] };
    for x in entries(text, "lines: [", "regions: [", "Line {") {
        let (count, products) = (after(x, "count: "), wires(between(x, "products: [", "linear:")).len() / 2);
        let linear = x.contains("linear: Some") as usize + x.contains(" wire: Some") as usize;
        let sums = &mut out.sums[(small(x).unwrap() > 0) as usize];
        *sums = [sums[0] + count, sums[1] + count * products, sums[2] + count * linear];
    }
    for x in entries(text, "steps: [", "publics: [", "Step {") {
        let (Some(n), false) = (small(x), is(x, "kind: ", &["Note"])) else { continue };
        let (count, at) = (after(x, "count: "), &mut out.rounds[after(x, "round: ")]);
        let more = if n == 0 { [count, 1, 0] } else { [0, 0, count * n.div_ceil(16)] };
        *at = core::array::from_fn(|i| at[i] + more[i]);
    }
    out
}

/// The entries that stand an odd number of times.
fn odd(mut all: Vec<usize>) -> Vec<usize> {
    all.sort_unstable();
    all.chunk_by(|a, b| a == b).filter(|x| x.len() % 2 == 1).map(|x| x[0]).collect()
}

/// The kinds of wires, places and lines, and the most lanes in a sum of bits.
fn explained(s: &Setting, layout: &Layout, plan: &Plan, text: &str) -> usize {
    let nodes = entries(text, "nodes: [", "steps: [", "Node {");
    let given: BTreeSet<_> = layout.kits.iter().map(|k| k.covered.number()).collect();
    let (mut leaves, mut most): (Vec<Vec<usize>>, _) = (Vec::new(), 0);
    for (w, x) in nodes.iter().enumerate() {
        let kinds: &[&str] = match small(x) {
            Some(0) => &["Drawn", "Shown", "Sum", "Low"],
            Some(_) => &["Drawn", "Given"],
            None => &["Drawn", "Shown"],
        };
        assert!(is(x, "op: ", kinds) && is(x, "ring: ", &["Bit", "Z(", "K", "L(22)"]));
        assert_eq!(is(x, "op: ", &["Given"]), given.contains(&w));
        assert!(!given.contains(&w) || small(x) == Some(CIRCLE));
        // Drawn wires and their low bits are basic, and have an origin.
        let origin = plan.basic(w, 0).map(|b| (plan.origin(b.0).len(), b.2));
        assert_eq!(origin, is(x, "op: ", &["Drawn", "Low"]).then_some((31, None)));
        let mut own = vec![w];
        if is(x, "op: ", &["Sum"]) {
            own = odd(wires(x).iter().flat_map(|&a| leaves[a].iter().copied()).collect());
        }
        most = most.max(own.len());
        leaves.push(own);
    }
    // The factor of a lift clears the bits in which its points are not held.
    for kits in &layout.kits {
        assert_eq!(kits.circle.len() + kits.low.len(), 37);
        for i in 0..37 {
            let (lift, weight) = batch::weighed(kits, i);
            assert!(weight.trailing_zeros() as usize + small(nodes[lift.drawn.number()]).unwrap() >= CIRCLE);
        }
    }
    let none = "ties: [], numbers: [], factors: [],";
    assert!(text.contains(none) && text.contains("link: None") && text.contains("summed: [], owners: [],"));
    assert!(text.matches("gap: []").count() == 2 && text.matches("whole: [],").count() == 2);
    assert!(!text.contains("given: true") && !text.contains("dot: Some") && !text.contains("star: Some"));
    assert_eq!(plan.last_tally().1, [Ring::K, Ring::L(22)]);
    // Each place of small values but a note has its line, and travels in a bundle on two or more slots.
    let key =
        |x: &str, wire| maybe(x, wire).map_or_else(|| (1, after(x, "public: Some(Public(")), |w| (0, w));
    let (mut places, mut notes) = (Vec::new(), 0);
    for x in entries(text, "steps: [", "publics: [", "Step {") {
        // All see each reply, each mask is basic, and no place of whole values travels in a bundle.
        assert!(x.contains("parts: [], also: [], unseen: 0,"));
        assert!(maybe(x, "mask: Some(Wire(").is_none_or(|w| plan.basic(w, 0).is_some()));
        assert!(small(x).is_some() || x.contains("packed: None"));
        if is(x, "kind: ", &["Note"]) {
            notes += 1;
        } else if let Some(n) = small(x) {
            assert!(is(x, "kind: ", &[if n == 0 { "Kept" } else { "Open" }]));
            assert_eq!(x.contains("packed: Some"), s.slots() > 1);
            places.push(key(x, "out: Some(Wire("));
        }
    }
    let lines = entries(text, "lines: [", "regions: [", "Line {");
    assert!(notes == s.m && lines.iter().map(|x| key(x, " wire: Some(Wire(")).eq(places));
    most
}

/// The questions that cut a range down to one lane.
fn cuts(len: usize) -> usize {
    (1..).find(|&k| 81usize.pow(k) >= len).unwrap() as usize
}

/// Numbers that repeat from run to run.
struct Dice(u64);

impl Dice {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// Orders at the caps, with one kind alone, on each set of slots for f up to 2, and at random.
fn orders(s: &Setting, dice: &mut Dice) -> Vec<[usize; 2]> {
    let slots = s.slots();
    let mut out = vec![[MOST[0], MOST[1]], [MOST[0], 0], [0, MOST[1]], [MOST[0] - 1, MOST[1] - 1]];
    let few = if s.p.f < 3 { slots + 2 } else { 0 };
    out.extend((1..few * few).map(|i| [i % few, i / few]));
    out.extend([
        [dice.below(slots + 1), dice.below(slots) + 1],
        [dice.below(MOST[0]) + 1, dice.below(MOST[1])],
    ]);
    out
}

#[test]
fn batches_are_admitted_explained_and_short() {
    let (mut bound, mut seen, mut most, mut dice) = ([0; 8], [0; 2], [0; 3], Dice(1));
    for (s, short) in settings().iter().flat_map(|s| [(s, false), (s, true)]) {
        let laid = |high, n| Layout::new(&s.p, &s.terms, &s.source(high, n, short, 0)).unwrap();
        let [one, kit] = [[1, 0], [0, 1]].map(|n| counts(&format!("{:?}", laid(false, n).1)));
        // The six sums and both streams, from those of one attempt and one kit, with fill and the check.
        let sum = |[a, k]: [usize; 2]| -> [usize; 8] {
            let at = |r: usize, i: usize| a * one.rounds[r][i] + k * kit.rounds[r][i];
            let bits = (0..256).map(|r| at(r, 0) + 7 * (one.rounds[r][1] + kit.rounds[r][1])).max().unwrap();
            let units = (0..256).map(|r| at(r, 2) + 294).max().unwrap();
            let sums =
                |i: usize| a * one.sums[i / 3][i % 3] + k * kit.sums[i / 3][i % 3] + (i % 3 == 1) as usize;
            core::array::from_fn(|i| if i < 6 { sums(i) } else { [bits.max(3584), units.max(7168)][i - 6] })
        };
        bound = core::array::from_fn(|i| bound[i].max(sum([MOST[0], MOST[1]])[i]));
        for (i, n) in orders(s, &mut dice).into_iter().enumerate() {
            let (layout, plan) = laid(i % 2 == 1, n);
            let text = format!("{plan:?}");
            let (these, reach, found) = (counts(&text), plan.reach(), explained(s, &layout, &plan, &text));
            assert!((0..6).all(|i| these.sums[i / 3][i % 3] <= sum(n)[i]), "{} {} {n:?}", s.p.f, s.m);
            assert!(reach[0] <= sum(n)[6] && reach[3] <= sum(n)[7] && reach[1] + reach[2] == 0);
            assert!(plan.rounds() <= plan.weighed() + 12);
            seen = [seen[0].max(reach[0]), seen[1].max(reach[3])];
            most = [most[0].max(found), most[1].max(plan.weighed()), most[2].max(plan.rounds())];
        }
    }
    println!("rows, X or Y and Z on bits and modulo 2^n, bits and units of a stream: {bound:?}");
    println!("streams seen {seen:?}; lanes of a sum of bits, rounds before the check and in all {most:?}");
    assert_eq!(bound[..3], [28_018_688, 54_826_497, 29_791_232]);
    assert!(bound[3..6].iter().all(|&x| x <= 2_017_792) && most == [127, 59, 71]);
    assert!(bound[6..] == [6_754_918, 2_351_398] && bound[6] <= ENDS[0] && bound[7] <= ENDS[3]);
    // Kinds 0 and 1, the cut of the rows, kinds 4, 5 and 4, and the cut of a lane. Or the cut of X, Y or Z and of a
    // lane, or kinds 4, 5 and 8 after the rows.
    let (rows, lane) = (2 + cuts(bound[0].max(bound[3])), cuts(most[0].max(38)));
    let paths = [rows + 3 + lane, 2 + cuts(*bound[..6].iter().max().unwrap()) + lane, rows + 3];
    println!("questions {paths:?}");
    assert!(paths == [11, 9, 9] && paths[0] <= MOST_QUESTIONS);
}

/// Zeros in place of all messages of a run, up to its commit at the coordinator.
struct Zeros(Relay, Vec<u8>);

impl Sent for Zeros {
    fn closed(&self) -> bool {
        true
    }

    fn message(&self, r: usize, j: usize) -> &[u8] {
        &self.1[..self.0.plan().sent(r, j)]
    }

    fn shadow(&self, done: usize) -> Result<(Mirror, Record), Abort> {
        self.0.shadow(done)
    }
}

/// Whether a statement has at most so many rows and products. The engine counts: with rows up to its cap for this
/// count, the coordinator still forms the statement, and so names the sender of an account with no bytes.
fn within(s: &Setting, j: usize, (case, mut shadow): (&[u8], Sheet), most: usize) -> bool {
    let roster = Roster::new(&s.group.kid, &[key_for_claims(&[1; 32]).unwrap()]).unwrap();
    shadow.plain(Ring::K, STATEMENT - most, &Data::K(vec![K::ZERO; STATEMENT - most])).unwrap();
    let found = summarize(&roster, &s.group.kid, case, shadow, &[]);
    assert!(matches!(found, Err(Fault::Order)) || matches!(found, Err(Fault::Named(x)) if x == 1 << j));
    !matches!(found, Err(Fault::Order))
}

/// The same as a test. It gives the bytes of the case.
fn formed(s: &Setting, (case, shadow): (Vec<u8>, Sheet), most: usize) -> usize {
    assert!(within(s, 0, (&case, shadow), most));
    case.len()
}

/// The rows and products of the statement on a run for u.
fn statement(s: &Setting, attempts: usize, text: &str) -> usize {
    let (slots, blocks) = (s.slots().min(attempts), between(text, "blocks: [", "]"));
    let points = (256 * attempts.div_ceil(s.slots())).div_ceil(s.terms.small().m);
    let (mut len, mut all) = (2817usize, points + 2816 * slots + 1);
    if blocks.is_empty() {
        return all + slots * (2816 + 2);
    }
    for b in blocks.split(", ").map(|b| b.parse::<usize>().unwrap()) {
        len = len.div_ceil(b);
        all += (2 * b - 2) * (slots * len + 1);
    }
    all + 3 * slots
}

#[test]
fn runs_are_admitted_and_their_statements_formed() {
    let (mut commit, mut most, mut bytes, mut replies) = (0, 0, 0, 0);
    for s in settings() {
        for (attempts, high) in (1..=MOST[0]).flat_map(|a| [(a, false), (a, true)]) {
            let plan = Opening::new(&s.terms, &s.source(high, [attempts, 0], false, 0)).unwrap().1;
            assert_eq!(plan.last_tally().1, [Ring::L(17)]);
            let text = format!("{plan:?}");
            commit = commit.max(plan.last_tally().0);
            most = most.max(statement(&s, attempts, &text));
            replies = replies.max(text.matches("Last {").count() * Ring::L(17).bytes(1));
        }
        if s.p.f == 1 || s.p.f == 8 && [1, 8, 9].contains(&s.slots()) {
            let source = s.source(false, [MOST[0], 0], false, 0);
            let plan = Opening::new(&s.terms, &source).unwrap().1;
            let mut sent = Zeros(Relay::open(plan.clone(), &[3; 64]), vec![0; 1 << 20]);
            for r in 1..=plan.last_tally().0 {
                let all: Vec<_> = (0..s.m).map(|j| sent.message(r, j).to_vec()).collect();
                let set = audit::put_set(MOST[0], &[0]);
                let taken = if r == 1 { sent.0.round_with(&all, &set) } else { sent.0.round_firm(&all) };
                assert!(taken.is_ok());
            }
            let beside = vec![0; DESCRIBED * MOST[0]];
            let (case, mut rows) = case::check(&s.terms, (&source, &[4; 64]), &beside, &sent).unwrap();
            // The formula is the count of the engine.
            let (j, count) = (s.m - 1, statement(&s, MOST[0], &format!("{plan:?}")));
            let mut holds = |most| within(&s, j, (&case, rows.sheet(j, None, &sent).unwrap()), most);
            assert!(holds(count) && !holds(count - 1));
            bytes = bytes.max(case.len());
        }
    }
    println!(
        "commit {commit}, rows and products {most}, bytes of case 5 {bytes} and of its replies {replies}"
    );
    assert_eq!((commit, most, bytes, replies), (7, 68_381, 5168, 4352));
    assert!(commit < MOST_VIEWS && most <= STATEMENT && bytes <= MOST_BYTES && replies < 1 << 16);
}

/// The longest list: each item from a batch of its own, and one position in each step.
fn longest(s: &Setting) -> (Story, Quarrel) {
    let mut out = Story::new((1 << s.p.t) - 1);
    let mut item =
        |tag: usize, index| (out.source(&s.source(false, [MOST[0], MOST[1]], false, tag as u8)), index);
    let coin = item(0, MOST[2] - 1);
    let one = |i| [item(2 * i + 1, MOST[0] - 1), item(2 * i + 2, MOST[1] - 1)];
    let all: Vec<_> = (0..MOST_POSITIONS).map(one).collect();
    (out.coin, out.shown) = (coin, vec![0; 64]);
    for [attempt, kit] in all {
        out.positions.push(Position { attempt, kit, shown: vec![0; 256], told: Told::default() });
        out.steps.extend([(1, 0), (0, 1)].map(|(masked, released)| Step { d: [0; 64], masked, released }));
        out.hashes.push([0; 48]);
        out.numbers.push(0);
    }
    (out, Quarrel { d: [0; 64], height: MOST_POSITIONS, dl: [0; 64] })
}

#[test]
fn cases_keep_their_caps() {
    let (mut bytes, mut elements, mut keys) = ([0; 5], [0; 2], 0);
    for s in settings() {
        let (of, m, (story, q)) = ((&s.group, &s.terms, 0), s.terms.small().m, longest(&s));
        let [k, p] = story::counts(&story.bunches(&s.group, q.height));
        let zeros = |k, p| Open { k: vec![K::ZERO; k], p: vec![Six::default(); p] };
        let first = case::dispute(of, (&story, &q), &zeros(k, p), &zeros(s.p.t - 1, s.p.t - 1)).unwrap();
        assert!(
            Story::decode(&s.group, &first.0[1..])
                .is_ok_and(|x| x.0.steps.len() == 32 && x.0.sources.len() == 33)
        );
        let second = case::lanes(of, &story, (q.height - 1, &[0; 32]), &vec![F::ZERO; s.p.lanes()]).unwrap();
        let (source, set) =
            (s.source(false, [MOST[0], MOST[1]], false, 0), (0..audit::MOST).collect::<Vec<_>>());
        let sums = |_| Sums { x: [vec![0; m * SUMS], vec![0; m * SUMS]], mu: F::ZERO, keys: K::ZERO };
        let (sent, beside): (Vec<_>, _) = (set.iter().map(sums).collect(), vec![0; DESCRIBED * set.len()]);
        let third = case::sums(of, (&source, &[0; 64], &[0; 32]), (&set, &beside), &sent).unwrap();
        let single = vec![K::ZERO; set.len() * s.p.t * (s.p.t + 1) / 2];
        let fourth = case::keys(of, &source, &set, &single).unwrap();
        for (i, (x, most)) in [first, second, third, fourth].into_iter().zip([36, 9, 1040, 1224]).enumerate()
        {
            bytes[i] = bytes[i].max(formed(&s, x, most));
        }
        (elements, keys) = ([elements[0].max(k), elements[1].max(p)], keys.max(single.len()));
        // Each set with a key for covers has one member more than there are slots.
        let covers = Terms { n: s.m, slots: s.slots(), ..s.terms }.covers();
        assert!(covers.iter().all(|b| b.count_ones() as usize == s.slots() + 1));
        // Case 6 on Join, both words, a carried value and the first basic wire of each ring.
        let plan = Layout::new(&s.p, &s.terms, &source).unwrap().1;
        let claim = |ring| match ring {
            Ring::Bit => Data::Words(vec![0; m]),
            Ring::K => Data::K(vec![K::ZERO]),
            Ring::L(_) => Data::L(vec![Lam::ZERO]),
            _ => Data::Wide(vec![(1 << CIRCLE) - 1; m]),
        };
        let mut rows =
            vec![(Basic::Join, Ring::K), (Basic::Carried(Ring::Z(CIRCLE), MOST[1] - 1), Ring::Z(CIRCLE))];
        rows.extend([Ring::K, Ring::L(22)].map(|ring| (Basic::Word(ring), ring)));
        for (w, ring, _) in (0..1 << 16).filter_map(|w| plan.basic(w, 0)) {
            if !rows.iter().any(|x| matches!(x.0, Basic::Lane(..)) && x.1 == ring) {
                rows.push((Basic::Lane(w, plan.count(w) - 1), ring));
            }
        }
        assert_eq!(rows.len(), 4 + 3 + CIRCLE);
        for (row, ring) in rows {
            let read = case::row(&source, &plan, &case::ask(row), &mut frazil_robust::letter::Reader(0));
            assert!(read.is_ok_and(|x| x == row));
            let made = case::basic((&s.terms, 0), (&source, &plan, &[0; 64]), row, &claim(ring)).unwrap();
            bytes[4] = bytes[4].max(formed(&s, made, 1));
        }
    }
    println!("bytes of the cases 1 to 4 and 6 {bytes:?}, open elements {elements:?}, keys {keys}");
    assert!(bytes == [6791, 318, 348, 188, 245] && elements == [291, 160] && keys == 1224);
    // The longest parts with a length: descriptions beside a case, and commitments.
    assert!(DESCRIBED * MOST[0] == 3_936_256 && COMMITMENT < DESCRIBED && DESCRIBED * MOST[0] < 1 << 24);
}

/// SampleInBall on 256 bytes places fewer than 49 coefficients, and the draw of the audited set takes over 4,096 bytes.
#[test]
fn draws_end_early() {
    let mut ball = [0.0f64; 50];
    ball[0] = 1.0;
    for _ in 8..256 {
        for i in (0..49).rev() {
            let moved = ball[i] * (208 + i) as f64 / 256.0;
            (ball[i], ball[i + 1]) = (ball[i] - moved, ball[i + 1] + moved);
        }
    }
    let short = ball[..49].iter().sum::<f64>().log2();
    // A byte serves with chance 1/8 or more, so one of eight blocks of 512 bytes has no byte that serves.
    let serves = |count: usize, size: usize| 8 * (count - size + 1) >= count.next_power_of_two();
    assert!((2..=MOST[0]).all(|count| (1..count.min(audit::MOST + 1)).all(|size| serves(count, size))));
    let long = 3.0 + 512.0 * (7.0f64 / 8.0).log2();
    println!("log2 of the chances: {short:.2} {long:.2}");
    assert!(short < -425.0 && long < -95.0);
}
