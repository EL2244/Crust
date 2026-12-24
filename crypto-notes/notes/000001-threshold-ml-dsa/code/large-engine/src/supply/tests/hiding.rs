//! Lemma 2 and Lemma 3 of the proof on the built code. All steps are linear in the streams, modulo 2 or q. So the
//! difference of two plays with the same known keys is a uniform element of the image of the hidden streams, and ranks on
//! many such elements show which values are uniform and independent.
use super::*;
use crate::base::on_ring;
use crate::keys::{self, Keys, Request, Salt};
use crate::program::{Form, Program, To, Wire};
use crate::relay::Relay;
use crate::run::Run;

/// Values modulo 2 or q, one column for each value of a sample.
type Columns = Vec<Vec<u64>>;

/// Appends the columns of a plane whose value (t samples + n) run + k belongs to sample n.
fn add<B: Base>(out: &mut Columns, x: &[B::Word], count: usize, (samples, run): (usize, usize)) {
    let (first, low) = (out.len(), if B::RING == Ring::Q { u64::MAX } else { 1 });
    out.resize(first + count / samples, vec![0; samples]);
    for i in 0..count {
        out[first + i / (run * samples) * run + i % run][i / run % samples] = B::get(x, i) & low;
    }
}

fn add_all(out: &mut Columns, x: &Data, count: usize, shape: (usize, usize)) {
    fn on<B: Base>(out: &mut Columns, x: &Planes<B>, count: usize, shape: (usize, usize)) {
        (0..x.planes).for_each(|c| add::<B>(out, x.plane(c), count, shape));
    }
    match x {
        Data::Bit(x) => on(out, x, count, shape),
        Data::Wide(x) => on(out, x, count, shape),
        Data::Small(x) => on(out, x, count, shape),
        Data::Q(x) => on(out, x, count, shape),
        Data::Huge(x) => on(out, x, count, shape),
        Data::None => unreachable!(),
    }
}

/// A message, read plane by plane.
struct Reader(Text, usize);

impl Reader {
    fn of(b: &[u8]) -> Reader {
        Reader(Text::of(b), 8 * b.len())
    }

    /// Reads this many planes, or all that are left.
    fn read(
        &mut self,
        out: &mut Columns,
        (ring, bits): (Ring, usize),
        x: (usize, usize),
        shape: (usize, usize),
    ) {
        let (planes, count) = (x.0.min(self.1 / (x.1 * bits)), x.1);
        self.1 -= planes * count * bits;
        let x = on_any!(ring, B, B::hold(self.0.take_all::<B>(planes, count, bits).unwrap()));
        add_all(out, &x, count, shape);
    }
}

/// For each part the rank that it adds to the parts before it.
fn gains(prime: bool, parts: &[Columns]) -> Vec<usize> {
    let (mut bits, mut residues) = (Vec::new(), Vec::<(usize, Vec<u64>)>::new());
    let mut new = |x: &Vec<u64>| {
        if !prime {
            let word = |w: &[u64]| w.iter().rev().fold(0, |s, b| s << 1 | b);
            return independent(&mut bits, x.chunks(64).map(word).collect());
        }
        let mut x = x.clone();
        for (at, row) in &residues {
            let by = Q::neg(x[*at]);
            x.iter_mut().zip(row).for_each(|(a, b)| *a = Q::add(*a, Q::mul(by, *b)));
        }
        let Some(at) = x.iter().position(|a| *a != 0) else { return false };
        let by = Q::inverse(x[at]);
        residues.push((at, x.iter().map(|a| Q::mul(*a, by)).collect()));
        true
    };
    let total: usize = parts.iter().map(Vec::len).sum();
    assert!(parts[0][0].len() >= total + if prime { 2 } else { 40 }, "{total} columns");
    parts.iter().map(|part| part.iter().filter(|x| new(x)).count()).collect()
}

/// The differences of the plays 1 to runs from play 0, sample after sample.
fn differences(prime: bool, runs: u32, play: impl Fn(u32) -> Vec<Columns>) -> Vec<Columns> {
    let base = play(0);
    let mut out: Vec<Columns> = base.iter().map(|part| vec![Vec::new(); part.len()]).collect();
    for next in (1..=runs).map(play) {
        for (i, k) in (0..base.len()).flat_map(|i| (0..base[i].len()).map(move |k| (i, k))) {
            let less = |(a, b): (&u64, &u64)| if prime { Q::add(*a, Q::neg(*b)) } else { a ^ b };
            out[i][k].extend(next[i][k].iter().zip(&base[i][k]).map(less));
        }
    }
    out
}

fn key(parts: &[usize], seed: u32) -> Key {
    let parts: Vec<u8> = parts.iter().map(|x| *x as u8).collect();
    hash::short(&[1; 32], "large-engine/test", &[&seed.to_le_bytes(), &parts])
}

/// Keys that change with the seed if hidden says so of their holders. The own key stands at the own place.
fn world(t: &Terms, seed: u32, hidden: impl Fn(&[usize]) -> bool) -> Vec<Keys> {
    let of = |members: &[usize]| key(members, if hidden(members) { seed } else { 0 });
    let mut out = keys::deal(t, &[0; 64]);
    for k in &mut out {
        k.pairs = (0..t.n).map(|l| of(&[l.min(k.me), l.max(k.me)])).collect();
        k.groups = crate::groups::of(t.n, k.me).iter().map(|g| of(&g.map(usize::from))).collect();
    }
    out
}

const CODES: [Code; 37] = [
    Code::Source(Ring::Bit, Shape::Lanes),
    Code::Source(Ring::Bit, Shape::Whole),
    Code::Source(Ring::Bit, Shape::Equal),
    Code::Source(Ring::Bit, Shape::OneLanes),
    Code::Source(Ring::Bit, Shape::OneWhole),
    Code::Source(Ring::Bit, Shape::OnePlain),
    Code::Source(Ring::Small, Shape::OneTrace),
    Code::Source(Ring::Small, Shape::Lanes),
    Code::Source(Ring::Q, Shape::Whole),
    Code::Source(Ring::Q, Shape::Equal),
    Code::Source(Ring::Q, Shape::Low(1)),
    Code::Source(Ring::Q, Shape::OneWhole),
    Code::Gate(Ring::Bit),
    Code::Gate(Ring::Small),
    Code::Gate(Ring::Q),
    Code::Lift(Ring::Small),
    Code::Zero(Ring::Bit, false),
    Code::Zero(Ring::Small, false),
    Code::Zero(Ring::Bit, true),
    Code::Zero(Ring::Q, true),
    Code::Source(Ring::Bit, Shape::Plain),
    Code::Source(Ring::Small, Shape::Level),
    Code::Source(Ring::Wide, Shape::Lanes),
    Code::Source(Ring::Wide, Shape::Whole),
    Code::Gate(Ring::Wide),
    Code::Lift(Ring::Wide),
    Code::Zero(Ring::Wide, false),
    Code::Zero(Ring::Wide, true),
    Code::Source(Ring::Wide, Shape::Plain),
    Code::Source(Ring::Wide, Shape::Level),
    Code::Source(Ring::Wide, Shape::Equal),
    Code::Source(Ring::Wide, Shape::OneLanes),
    Code::Source(Ring::Wide, Shape::OneWhole),
    Code::Source(Ring::Wide, Shape::OnePlain),
    Code::Source(Ring::Wide, Shape::OneTrace),
    Code::Source(Ring::Huge, Shape::Whole),
    Code::Source(Ring::Huge, Shape::Level),
];

/// The rank of the words of a code that vanish on f holders.
fn rank(t: &Terms, code: Code) -> usize {
    let (ring, honest) = (ring(code), (t.n - t.f) * ring(code).planes());
    match code {
        Code::Source(_, shape) => on_ring!(ring, B, Kind::Wire(shape).unknowns::<B>(t, &[]).len()),
        Code::Zero(_, false) => honest - t.values(ring),
        Code::Zero(_, true) => honest - t.slots * ring.planes(),
        _ => honest,
    }
}

/// The words s of a deal of the wedge, or 1 for a code on pair keys.
fn span(t: &Terms, code: Code, wedge: bool) -> usize {
    match parts(code)[0].1 {
        Some(kind @ (Kind::Wire(_) | Kind::Gate)) if wedge => t.n - t.f - kind.slots(t) - 1,
        _ => 1,
    }
}

/// The columns of the lists of dealer p, which deals this many words.
fn lists(
    out: &mut Columns,
    t: &Terms,
    (code, p, s): (Code, usize, usize),
    b: &[u8],
    (words, samples): (usize, usize),
) {
    let (ring, mut text, w) = (ring(code), Reader::of(b), ring(code).planes());
    for i in 1..s {
        text.read(out, (ring, ring.bits()), (w, words / s * i), (samples, i));
    }
    if let Code::Lift(_) = code {
        let frame = Frame::new(t, ring, Kind::Wire(Shape::Lanes), (p + 1) % t.n);
        let left = frame.left[..frame.left.len() - 1].iter().map(|x| x.count_ones() as usize).sum();
        let planes = if s > 1 { t.slots * w - t.values(ring) } else { left };
        text.read(out, (ring, ring.bits()), (planes, words), (samples, s));
        return text.read(out, (Ring::Bit, 1), (usize::MAX, words), (samples, s));
    }
    text.read(out, (ring, ring.bits()), (usize::MAX, words), (samples, s));
}

/// All deal a pool. It gives the lists of the dealers outside the set, and the drafts of the holders there.
fn pool(
    t: &Terms,
    (code, count, wedge): (Code, usize, bool),
    set: &[usize],
    seed: u32,
    rules: u64,
) -> Vec<Columns> {
    let (keys, s) = (world(t, seed, |x| x.iter().all(|j| !set.contains(j))), span(t, code, wedge));
    let (g, mut out) = (groups(t, ring(code), count), vec![Vec::new(), Vec::new()]);
    for p in (0..t.n).filter(|p| !set.contains(p)) {
        let (mut streams, mut text, mut b) =
            (Streams::new((t, p), &keys[p].pairs, &keys[p].pairs[p], &[0; 64]), Text::default(), Vec::new());
        if wedge {
            streams.groups = wedge::streams(&keys[p].groups, t, p, &[0; 64]);
        }
        let drafts = deal(t, p, &mut streams, (code, (count, 0)), &mut text, rules);
        text.end(&mut b);
        if p < dealers(t, ring(code), count) {
            lists(&mut out[0], t, (code, p, s), &b, (ring(code).planes() * g, g / s));
        }
        drafts.iter().for_each(|x| add_all(&mut out[1], x, count, (g / s, s)));
    }
    out
}

fn each(count: usize, case: &(dyn Fn(usize) + Sync)) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        let take = || Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).filter(|i| *i < count);
        std::iter::from_fn(take).for_each(case)
    };
    std::thread::scope(|s| {
        (0..4).for_each(|_| {
            drop(std::thread::Builder::new().stack_size(1 << 24).spawn_scoped(s, work).unwrap())
        })
    });
}

/// With the mix, among seven, on pair keys and on keys of three.
#[test]
fn lists_are_uniform_and_drawn_words_are_hidden() {
    let t = Terms::most(7, 2);
    let play = |code, wedge, set: &[usize], rules| {
        let (s, rows, prime) = (span(&t, code, wedge), 5 * ring(code).planes(), ring(code) == Ring::Q);
        let size = pool(&t, (code, rows * s * 8, wedge), set, 0, 0).iter().map(Vec::len).sum::<usize>() + 40;
        let parts = differences(prime, 1, |seed| pool(&t, (code, rows * s * size, wedge), set, seed, rules));
        (gains(prime, &parts), vec![parts[0].len(), rows * s * rank(&t, code)])
    };
    each(2 * CODES.len(), &|i| {
        let (code, wedge, set) = (CODES[i / 2], i % 2 == 1, [[0, 5], [2, 3], [6, 1], [4, 6], [5, 6]][i % 5]);
        if !wedge || !(i >= 40 || matches!(code, Code::Zero(..) | Code::Gate(Ring::Small))) {
            let (got, want) = play(code, wedge, &set, 0);
            assert_eq!(got, want, "{code:?} {wedge} {set:?}");
        }
    });
    for (set, rules) in [(&[0, 5][..], rule::MIX), (&[0, 1, 5], 0)] {
        let (got, want) = play(CODES[0], false, set, rules);
        assert!(got[1] < want[1]);
    }
}

/// Pools with one or two rows, whose dealers are three or four.
#[test]
fn small_pools_are_hidden() {
    let t = Terms::most(7, 2);
    each(8, &|i| {
        let (code, count, set) =
            (CODES[[0, 12, 8, 15][i / 2]], [5, 2][i % 2], [[0, 1], [1, 2], [2, 6]][i % 3]);
        let (count, prime) = (
            if i == 0 {
                11
            } else if i == 4 {
                1
            } else {
                count
            },
            ring(code) == Ring::Q,
        );
        let size = pool(&t, (code, count, false), &set, 0, 0).iter().map(Vec::len).sum::<usize>() + 40;
        let parts = differences(prime, size as u32, |seed| pool(&t, (code, count, false), &set, seed, 0));
        assert_eq!(gains(prime, &parts), [parts[0].len(), count * rank(&t, code)], "{code:?} {count}");
    });
}

/// Streams in which only those of dealer p toward holders outside the set change.
fn from_one(t: &Terms, (p, me): (usize, usize), set: &[usize], seed: u32) -> Streams {
    let of = |a: usize, b: usize| {
        let key = key(&[a, b], if a == p && !set.contains(&b) { seed } else { 0 });
        hash::prf(&key, "large-engine/test", &[])
    };
    let (to, from) = ((0..t.n).map(|l| of(me, l)).collect(), (0..t.n).map(|l| of(l, me)).collect());
    Streams { to, from, groups: Vec::new() }
}

/// A dealer outside a set of f holders, which lies in an arc, or takes every third holder.
fn cast(t: &Terms, i: usize) -> (usize, Vec<usize>) {
    let set: Vec<_> = (0..t.f).map(|k| (i + k * [1, 3][i % 2]) % t.n).collect();
    ((0..t.n).map(|k| (5 * i + k) % t.n).find(|p| !set.contains(p)).unwrap(), set)
}

/// One dealer on pair keys, with each code and with chosen values.
#[test]
fn the_words_of_each_dealer_are_hidden() {
    each(6 * CODES.len(), &|i| {
        let (t, code) = (Terms::most([13, 25][i % 2], [4, 8][i % 2]), CODES[i / 6]);
        let ((p, set), w, prime) = (cast(&t, i / 2), ring(code).planes(), ring(code) == Ring::Q);
        let words = w * (4 * t.n + 8);
        let play = |seed| {
            let mut out = vec![Vec::new(), Vec::new()];
            for me in (0..t.n).filter(|j| !set.contains(j)) {
                let (mut text, mut b, count) = (Text::default(), Vec::new(), (t.n - t.f) * words);
                let drafts =
                    deal(&t, me, &mut from_one(&t, (p, me), &set, seed), (code, (count, p)), &mut text, 0);
                text.end(&mut b);
                if me == p {
                    lists(&mut out[0], &t, (code, p, 1), &b, (words, words));
                }
                drafts.iter().for_each(|x| add_all(&mut out[1], x, words, (words, 1)));
            }
            out
        };
        let parts = differences(prime, 1, play);
        assert_eq!(gains(prime, &parts), [parts[0].len(), rank(&t, code)], "{code:?} {p} {set:?}");
    });
    each(12, &|i| {
        let (t, ring, shape) = (
            Terms::most(13, 4),
            [Ring::Bit, Ring::Small, Ring::Q][i % 3],
            [Shape::Lanes, Shape::Equal][i % 2],
        );
        let ((p, set), count) = (cast(&t, i), 256);
        let planes = if shape == Shape::Equal { 1 } else { t.values(ring) };
        let runs: Vec<Runs> =
            (0..13).map(|j| if j == p { (vec![(0, count)], count) } else { (vec![], 0) }).collect();
        let play = |seed: u32| {
            let mut out = vec![Vec::new(); 3];
            on_ring!(ring, B, {
                let (mut values, mut s) =
                    (Planes::<B>::new(planes, count), hash::prf(&key(&[], seed), "large-engine/test", &[]));
                (0..planes).for_each(|v| B::draw(&mut s, values.plane_mut(v), count, ring.bits()));
                for me in (0..t.n).filter(|j| !set.contains(j)) {
                    let (mut text, mut b, mut streams) =
                        (Text::default(), Vec::new(), from_one(&t, (p, me), &set, seed));
                    let drafts = choose((&t, me), &mut streams, (shape, &runs), &values, &mut text);
                    text.end(&mut b);
                    Reader::of(&b).read(&mut out[0], (ring, ring.bits()), (usize::MAX, count), (count, 1));
                    add_all(&mut out[2], &B::hold(drafts), count, (count, 1));
                }
                add_all(&mut out[1], &B::hold(values), count, (count, 1));
            });
            out
        };
        let parts = differences(ring == Ring::Q, 1, play);
        assert_eq!(gains(ring == Ring::Q, &parts), [parts[0].len(), planes, 0], "{ring:?} {shape:?}");
    });
}

/// One dealer on keys of three, among thirteen.
#[test]
fn the_wedge_of_each_dealer_is_hidden() {
    let t = Terms::most(13, 4);
    each(42, &|i| {
        let (code, (p, set)) = (CODES[i / 3 + if i < 36 { 0 } else { 10 }], cast(&t, i));
        let (Code::Source(ring, shape), s) = (code, span(&t, code, true)) else { return };
        let (w, kind) = (ring.planes(), Kind::Wire(shape));
        let g = s * (s * (t.n + 4) + 8);
        let play = |seed| {
            let keys = world(&t, seed, |x| x.contains(&p) && x.iter().all(|j| !set.contains(j)));
            let mut out = vec![Vec::new(), Vec::new()];
            for me in (0..t.n).filter(|j| !set.contains(j)) {
                on_ring!(ring, B, {
                    let (mut streams, mut text, mut b) =
                        (wedge::streams(&keys[me].groups, &t, me, &[0; 64]), Text::default(), Vec::new());
                    let mut dealt = Dealt::<B>::new(&t, w, ((t.n - t.f) * w * g, p));
                    let slots = wedge::deal((&t, me), &mut streams, (kind, &mut dealt), &mut text);
                    let mut drafts = Planes::<B>::new(w, w * g);
                    for k in 0..w * w {
                        B::add_lanes(
                            drafts.plane_mut(k % w),
                            k / w * g,
                            dealt.head.plane(k / w),
                            k % w * g,
                            g,
                        );
                    }
                    add_all(&mut out[1], &B::hold(drafts), w * g, (w * g / s, s));
                    if me == p {
                        wedge::list((&t, p), (kind, slots.unwrap()), None, &mut text);
                        text.end(&mut b);
                        lists(&mut out[0], &t, (code, p, s), &b, (w * g, w * g / s));
                    }
                });
            }
            out
        };
        let parts = differences(ring == Ring::Q, 1, play);
        assert_eq!(
            gains(ring == Ring::Q, &parts),
            [parts[0].len(), s * rank(&t, code)],
            "{code:?} {p} {set:?}"
        );
    });
}

/// Two rounds of a batch with one place on a source: the lists for both, the messages of the place from outside the set,
/// and the values of the source. At a load the lists are those of the source alone, without the masks.
fn place(t: &Terms, (ring, kind, g): (Ring, usize, usize), set: &[usize], seed: u32) -> Vec<Columns> {
    let (count, mut p) = ((t.n - t.f) * ring.planes() * g, Program::new(t));
    if kind == 3 || kind == 4 {
        p.by_values();
    }
    let single = if ring == Ring::Q { Shape::OnePlain } else { Shape::OneLanes };
    let shape = if kind == 6 { single } else { Shape::Lanes };
    let x = p.source(if kind == 2 || kind == 4 { Ring::Bit } else { ring }, shape, count);
    let form = Form { linear: Some(x), ..Form::default() };
    let _: Wire = match kind {
        0 | 3 => p.keep(form),
        5 => p.keep_values(form, if ring == Ring::Bit { To::Packed } else { To::Coordinates(1) }),
        1 => p.keep_values(form, if ring == Ring::Q { To::Plain } else { To::Slots }),
        6 => p.keep_values(form, To::Load),
        _ => p.lift(ring, 1, Some(form), count).bit,
    };
    if let (5, Some(wider)) = (kind, ring.wider()) {
        // With the blind of the test of form, these fill the groups of the pool of masks.
        p.source(wider, Shape::Whole, count - 32);
    }
    let (plan, mut keys) = (p.finish().unwrap(), world(t, seed, |x| x.iter().all(|j| !set.contains(j))));
    let fresh: Vec<Key> = keys.iter_mut().map(|k| core::mem::take(&mut k.pairs[k.me])).collect();
    let salts: Vec<_> = keys.iter().map(|k| Salt::draw(k, &[1; 64], &[2; 64])).collect();
    let bytes = salts.iter().map(Salt::bytes).collect();
    let request = Request { kid: [1; 64], setup: keys[0].name, body: vec![], salts: bytes };
    let start = |(k, salt): (&Keys, Salt)| {
        Run::start(k, plan.clone(), &request, salt, (vec![], vec![]), &fresh[k.me]).unwrap()
    };
    let (mut runs, sent): (Vec<_>, Vec<_>) = keys.iter().zip(salts).map(start).unzip();
    let (replies, mut out) =
        (Relay::new(plan.clone(), &request).unwrap().round(&sent).unwrap(), vec![Vec::new(); 3]);
    for j in 0..t.n {
        let next = runs[j].step(&keys[j], &replies[j], &[8; 32]).unwrap().unwrap();
        if set.contains(&j) {
            continue;
        }
        let (mut text, mut second) =
            (Reader::of(&sent[j][32 * (t.n - 1)..]), Reader::of(&next[32 * (t.n - 1)..]));
        for (code, words) in &plan.pools[..[2, 2, 3, 1, 2, 2, 1][kind]] {
            for (ring, kind) in parts(*code).into_iter().filter_map(|(ring, kind)| Some((ring, kind?))) {
                let (frame, words) =
                    (Frame::new(t, ring, kind, (j + 1) % t.n), ring.planes() * groups(t, ring, *words));
                let left = frame.left[..frame.left.len() - 1].iter().map(|x| x.count_ones() as usize).sum();
                text.read(&mut out[0], (ring, ring.bits()), (left, words), (g, 1));
            }
        }
        let read = if kind == 2 || kind == 4 { (Ring::Bit, 1) } else { (ring, ring.bits()) };
        second.read(&mut out[1], read, (usize::MAX, count), (g, 1));
    }
    on_ring!(plan.nodes[x.0].ring, B, {
        let mut all = Planes::<B>::new(t.n * ring.planes(), count);
        all.data = runs.iter().flat_map(|run| seen::<B>(run.peek(x)).data.clone()).collect();
        let mut read = reader::<B>(t, &all_weights::<B>(t));
        read.keep(if kind == 6 { ring.lanes() } else { read.rows });
        add_all(&mut out[2], &B::hold(read.times(&all)), count, (g, 1));
    });
    out
}

/// Slices follow from lists and messages, so they show nothing more. Among eight holders the pieces of slices end
/// at multiples of the number of samples, so all samples meet the same frames, except at a load on residues.
#[test]
fn kept_places_show_nothing_of_their_forms() {
    let part = places_hide(Terms::most(13, 2).among(&[1, 4, 5, 9, 12], 1), [[1, 4], [0, 3], [2, 3]]);
    assert!(part[2] < 3);
    let play = places_hide(Terms::most(8, 2), [[1, 4], [0, 6], [2, 3]]);
    assert_eq!(play[2], 5);
}

/// Kinds 0 and 3 are gates by elements and by values, 1 is a place by values, and 2 and 4 are lifts. It gives the ranks
/// of a gate beside one cheater too many, kind 5 keeps values in their slots and 6 is a load. On the part the samples meet several frames, so that
/// messages may gain more rank there.
fn places_hide(t: Terms, sets: [[usize; 2]; 3]) -> Vec<usize> {
    let play = |ring, kind, set: &[usize]| {
        let size = place(&t, (ring, kind, 8), set, 0).iter().map(Vec::len).sum::<usize>() + 40;
        let parts = differences(ring == Ring::Q, 1, |seed| place(&t, (ring, kind, size), set, seed));
        (gains(ring == Ring::Q, &parts), parts.iter().map(Vec::len).collect::<Vec<_>>())
    };
    // Places modulo 2^64 run on the part alone, where they take little time.
    each(if t.whole() { 16 } else { 23 }, &|i| {
        let (ring, kind) = if i > 15 {
            (Ring::Wide, i - 16)
        } else if i > 13 {
            ([Ring::Bit, Ring::Small][i - 14], 5)
        } else if i < 12 {
            ([Ring::Bit, Ring::Small, Ring::Q][i % 3], [0, 1, 3, 6][i / 3])
        } else {
            (Ring::Small, 2 * (i - 11))
        };
        let (got, mut want) = play(ring, kind, &sets[i % 3]);
        want[1] -= (kind == 2 || kind == 4) as usize * want[2];
        assert!(
            got == want || (!t.whole() && got[0] == want[0] && got[1] > want[1] && got[2] == want[2]),
            "{kind}"
        );
    });
    play(Ring::Q, 0, &[0, 1, 2]).0
}
