//! Packed places among 3f + 1 holders on f + 1 slots, beside one copy that was taken after the pass of some batches.
mod kit;
#[path = "runs/net.rs"]
mod net;
use kit::common::replay::{minus, preimage, solve};
use kit::{Rounds, gap, report, signs};
use mldsa::{Matrix, Poly, Q, ring};
use net::*;
use seed_engine::program::members;
use seed_engine::{Set, fp};
use yedoma::Party;
use yedoma::items::Name;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;
use yedoma::sign::{Facts, PARTS};

const P: u32 = fp::MOD;

/// A lane of the bundle of Fetch: attempt, part, place (h, 0), and the slot of the test.
type Lane = (usize, usize, usize, usize);

/// The lanes of each slot of the engine in the bundle of the round that is sent next.
fn lanes(run: &Run, p: &Profile) -> Vec<Vec<Lane>> {
    let (mut out, r) = (vec![Vec::new(); p.slots], run.script.done() + 1);
    for (a, t) in run.script.tries.iter().enumerate() {
        for (part, kind) in PARTS.into_iter().enumerate() {
            for (s, &w) in t.parts[part].fetched.iter().enumerate() {
                let held = t.facts.held_in(p, part, s);
                let lane = |l: usize| (a, part, (l / held.len()) << kind.shape().inner, held[l % held.len()]);
                if run.plan.round(run.plan.place_of(w)) == r {
                    out[s].extend((0..run.plan.count(w)).map(lane));
                }
            }
        }
    }
    out
}

/// The lanes that the longest slot of the engine fills with at most others further slots: their numbers, and the place
/// in the longest slot. Of each row of a place only the last slot of the test counts, which is empty but for a small
/// chance and then reads the place (h, 0).
fn tail(all: &[Vec<Lane>], others: usize) -> Vec<(usize, Lane)> {
    let mut sizes: Vec<_> = all.iter().map(Vec::len).collect();
    sizes.sort();
    let long = all.iter().max_by_key(|x| x.len()).unwrap();
    let last = |y: &Lane| long.iter().filter(|x| (x.0, x.1) == (y.0, y.1)).map(|x| x.3).max();
    let from = sizes[sizes.len() - 2 - others];
    (from..long.len()).filter(|&l| Some(long[l].3) == last(&long[l])).map(|l| (l, long[l])).collect()
}

/// Who is corrupt, which honest holder approves beside them, and the two groups of the other holders.
#[derive(Clone, Copy)]
struct Roles {
    cheaters: Set,
    approver: Set,
    groups: [Set; 2],
}

/// One view. The parties of set take made-up replies: a top of the coordinator's choice, and zeros. Recorded MACs of
/// approval serve again. For each lane of the tail it gives the values at the filled slots of the polynomial through
/// the points of the senders and zeros at the other slots.
type View<'a> = (Run<'a>, Vec<(Lane, Vec<(usize, u32)>)>);

fn view<'a>(
    (net, all): (&'a Net, &mut [Party]),
    (call, set, choice): (&Call, Set, usize),
    others: usize,
    old: Option<&Rounds>,
) -> View<'a> {
    let (p, mut run, mut out) = (net.made.p, Run::new(net, call), Vec::new());
    if p.approval {
        run.ask(all, set, old);
        run.answer(&mut truth);
    }
    for round in 1..=5 {
        let filled = lanes(&run, &p);
        run.ask(all, set, None);
        let (sent, most) = (run.unsealed(), filled.iter().map(Vec::len).max().unwrap());
        let senders = members(set).into_iter().filter(|&j| run.refused.iter().all(|x| x.0 != j));
        let points: Vec<_> = senders.map(|j| (j as u32 + 1, values(&sent[j], most, 10))).collect();
        for (l, lane) in tail(&filled, others) {
            let (full, empty): (Vec<_>, Vec<_>) = (0..p.slots).partition(|&s| l < filled[s].len());
            let zeros = empty.iter().map(|&s| (slot(s), 0));
            let known: Vec<_> = points.iter().map(|x| (x.0, x.1[l] % P)).chain(zeros).collect();
            out.push((lane, full.into_iter().map(|s| (s, through(&known, slot(s)))).collect()));
        }
        if round < 5 {
            run.made_up(choice as u64);
        }
    }
    close(all);
    (run, out)
}

/// The point of a slot.
fn slot(s: usize) -> u32 {
    (P - s as u32) % P
}

/// On five slots two are longer for K, so its index is that of the attempt less one in each second block of five.
fn kept(slots: usize, a: usize) -> usize {
    if slots == 5 { a / 5 * 5 + (a + 5 - a / 5 % 2) % 5 } else { a }
}

/// A difference of two views: the difference of the challenges, part, place and value.
type Gap = (Poly, usize, usize, u32);

/// The cheaters and the honest approver approve one message. Each request goes to the first group with one top, and to
/// the second with another. The cheaters take part in both views. It gives the differences for each request, first with
/// the honest approver as it is and then with a copy of it. Between the two the second group is set back, which only
/// undoes the first case.
fn two_views(
    (net, all): (&Net, &mut [Party]),
    r: &Roles,
    requests: &[Vec<(Name, Facts)>],
    others: usize,
    value: impl Fn(&[(usize, u32)], &[(usize, u32)]) -> u32,
) -> [Vec<Vec<Gap>>; 2] {
    let approvers = r.cheaters | r.approver;
    let call = |x: &Vec<_>| Call { approvers, ..net.call(b"approved", x, net.gates()[0]) };
    let calls: Vec<_> = requests.iter().map(call).collect();
    let one = |(i, x)| view((net, all), (x, approvers | r.groups[0], 2 * i), others, None);
    let first: Vec<_> = calls.iter().enumerate().map(one).collect();
    [r.cheaters, approvers | r.groups[1]].map(|resumed| {
        net.resume(all, resumed);
        let two = |(i, (call, old)): (usize, (&Call, &View))| {
            let new = view((net, all), (call, approvers | r.groups[1], 2 * i + 1), others, Some(&old.0.sent));
            let d = |a: usize| gap(&new.0.script.tries[a].c, &old.0.script.tries[a].c);
            new.1.iter().zip(&old.1).map(|(x, y)| (d(x.0.0), x.0.1, x.0.2, value(&x.1, &y.1))).collect()
        };
        calls.iter().zip(&first).enumerate().map(two).collect()
    })
}

/// On a lane with one filled slot.
fn single(new: &[(usize, u32)], old: &[(usize, u32)]) -> u32 {
    fp::sub(new[0].1, old[0].1)
}

fn prepared(p: &Profile, batches: usize, attempts: usize) -> (Net, Vec<Party>) {
    let mut net = Net::new(p, 9);
    let mut all = net.start();
    (0..batches).for_each(|_| net.batch(&mut all, &order(p, attempts, 1, |a| kept(p.slots, a))));
    (net, all)
}

/// True values among those read.
fn right(net: &Net, gaps: &[Vec<Gap>]) -> [usize; 2] {
    let key = net.made.secret();
    let all = gaps.iter().flatten();
    [all.clone().filter(|x| x.3 == true_shift(&key, &x.0, x.1, x.2)).count(), all.count()]
}

/// The outcomes with no copy and with one: the attempts after which the key fell, and true values among those read.
fn whole_key(p: &Profile, r: &Roles, batches: usize, at_once: usize) -> [(Option<usize>, [usize; 2]); 2] {
    let (net, mut all) = prepared(p, batches, 60);
    two_views((&net, &mut all), r, &requests(&net, at_once), 0, single).map(|gaps| {
        let mut system = System::new(net.group());
        let solved = |(i, some): (usize, &Vec<Gap>)| {
            some.iter().for_each(|x| system.shift(&x.0, x.1, x.2, x.3));
            Some((i + 1, system.solved()?))
        };
        let end = gaps.iter().enumerate().find_map(solved);
        (end.filter(|x| signs(net.group(), &x.1)).map(|x| x.0 * at_once), right(&net, &gaps))
    })
}

/// Lists of attempts on which one slot of the engine is among the longest for each attempt. Part w has 26 slots of the
/// test, so one slot of the engine is longer among five, and all but one among three or nine.
fn requests(net: &Net, at_once: usize) -> Vec<Vec<(Name, Facts)>> {
    let (k, mut out) = (net.made.p.slots, Vec::new());
    let mut by: Vec<Vec<_>> = vec![Vec::new(); k];
    net.ready().into_iter().rev().for_each(|a| by[a.1.index[0] % k].push(a));
    let kinds = if 26 % k == 1 { 1 } else { k - 1 };
    for turn in (0..k).cycle() {
        let some: Option<Vec<_>> = (0..at_once).map(|i| by[(turn + i % kinds) % k].pop()).collect();
        let Some(some) = some else { break };
        out.push(some);
    }
    out
}

const SEVEN: Roles = Roles { cheaters: 0b1000100, approver: 0b10000, groups: [0b11, 0b101000] };

#[test]
fn one_copy_joins_two_groups_among_seven() {
    let [control, play] = whole_key(&Profile::packed(2), &SEVEN, 7, 16);
    report("among 7, 16 attempts at once", play, (Some(368), [1425; 2]));
    report("control, no copy", control, (None, [0, 1425]));
}

#[test]
fn one_copy_joins_two_groups_among_thirteen() {
    let r = Roles { cheaters: 0xf, approver: 0x10, groups: [0x1e0, 0x1e00] };
    let [control, play] = whole_key(&Profile::packed(4), &r, 3, 12);
    report("among 13, twelve attempts at once", play, (Some(180), [1320; 2]));
    report("control, no copy", control, (None, [1, 1320]));
}

/// The outcome: true coefficients of the last polynomial of s_2.
#[test]
fn single_attempts_among_thirteen_give_one_polynomial() {
    let r = Roles { cheaters: 0x1122, approver: 0x8, groups: [0x55, 0xe80] };
    let (net, mut all) = prepared(&Profile::packed(4), 1, 64);
    let (requests, key): (Vec<_>, _) =
        (net.ready().into_iter().map(|a| vec![a]).collect(), net.made.secret());
    let [control, play] = two_views((&net, &mut all), &r, &requests, 0, single).map(|gaps| {
        let row = |x: &Gap| factors(&x.0, x.2 % 256).chain([lift(x.3)]).collect();
        let s = solve(gaps.iter().flatten().map(row).collect(), 256, Q as u64).unwrap();
        (gaps.len(), s.iter().zip(key.s2[5]).filter(|x| *x.0 == x.1).count())
    });
    report("among 13, single attempts", play, (64, 256));
    report("control, no copy", control, (64, 0));
}

/// The outcome: true values among those read, with one copy.
#[test]
fn a_seal_on_fetch_stops_the_copy() {
    for (form, seals, expected) in
        [("plain form", Seals::None, [171; 2]), ("lean seals", Seals::Lean, [0, 171])]
    {
        let p = Profile { approval: seals == Seals::None, ..Profile::packed(2).under(seals) };
        let (net, mut all) = prepared(&p, 1, 60);
        let gaps = two_views((&net, &mut all), &SEVEN, &requests(&net, 16), 0, single);
        report(&format!("among 7, one batch, {form}"), right(&net, &gaps[1]), expected);
    }
}

/// Among seven a view lacks two points, so on a lane with two filled slots it fixes one sum v_1 - r v_2. It gives r for
/// a view that lacks this group.
fn ratio(lacking: Set, filled: [usize; 2]) -> u32 {
    let empty = slot(3 - filled[0] - filled[1]);
    let zeros = |x: u32| {
        members(0x7f & !lacking).iter().fold(fp::sub(x, empty), |z, &j| fp::mul(z, fp::sub(x, j as u32 + 1)))
    };
    fp::mul(zeros(slot(filled[0])), fp::inverse(zeros(slot(filled[1]))))
}

/// Single attempts have 24 lanes with two filled slots, which read one place if both slots of the test are empty. The
/// masks cancel if both views have one r. The outcome: true values among those read, with no copy and with one.
#[test]
fn two_filled_slots_open_for_one_set_among_seven() {
    let sets = |size: u32| (0..0x80).filter(move |x: &Set| x.count_ones() == size);
    let splits = sets(2).flat_map(|a| sets(2).filter(move |b| a & b == 0 && a < *b).map(move |b| [a, b]));
    let all = splits.flat_map(|x| [[0, 1], [0, 2], [1, 2]].map(|filled| (x, filled)));
    let fit: Vec<_> = all.filter(|(x, filled)| ratio(x[0], *filled) == ratio(x[1], *filled)).collect();
    let named: Vec<_> = fit.iter().map(|x| (x.0.map(members), x.1)).collect();
    report("all groups and filled slots with one r", named, vec![([vec![2, 3], vec![1, 6]], [1, 2])]);
    let (groups, filled) = fit[0];
    let rest = members(0x7f & !(groups[0] | groups[1]));
    let fits = Roles { cheaters: 1 << rest[0] | 1 << rest[1], approver: 1 << rest[2], groups };
    for (what, r, expected) in
        [("this set", fits, [[0, 30], [30; 2]]), ("control, another set", SEVEN, [[0, 30]; 2])]
    {
        let (net, mut all) = prepared(&Profile::packed(2), 1, 30);
        let short = |a: &(Name, Facts)| (a.1.index[0] + 2) % 3 == 3 - filled[0] - filled[1];
        let requests: Vec<_> = net.ready().into_iter().filter(short).map(|a| vec![a]).collect();
        let k = ratio(r.groups[0], filled);
        let value = |new: &[(usize, u32)], old: &[(usize, u32)]| {
            let sum = |x: &[(usize, u32)]| fp::sub(x[0].1, fp::mul(k, x[1].1));
            fp::mul(fp::sub(sum(new), sum(old)), fp::inverse(fp::sub(1, k)))
        };
        let gaps = two_views((&net, &mut all), &r, &requests, 1, value);
        report(&format!("two filled slots among 7, {what}"), gaps.map(|x| right(&net, &x)), expected);
    }
}

/// The rows that show in one request, counted on the program with no party: for w, K and F.
fn rows(f: usize, at_once: usize) -> [usize; 3] {
    let (p, mut out) = (Profile::packed(f), [0; 3]);
    let (mut g, count) = (Net::new(&Profile::least(1), 1).made.group, 45);
    g.profile = p;
    let terms = kit::common::terms(&p, seed_engine::keys::Long::Aes);
    let kinds = if 26 % p.slots == 1 { 1 } else { p.slots - 1 };
    let one = |i: usize| {
        let a = i % kinds + p.slots * (i / kinds);
        let index = [2 * count + a, kept(p.slots, a), count + a];
        let facts = Facts { rid: [1; 64], index, bits: [0; 3], long: [0; 2] };
        (Name { batch: [2; 64], index: facts.index[0] }, facts)
    };
    let (attempts, gates) =
        ((0..at_once).map(one).collect(), vec![Name { batch: [2; 64], index: 3 * count }]);
    let approval = yedoma::Approval::new(&g, b"", b"").unwrap().into();
    let (online, approvers) = ((1 << p.n) - 1, (1 << (f + 1)) - 1);
    let call = Call { online, approvers, message: vec![], approval, attempts, gates };
    let mut run = Run::on(&g, &terms, &[3; 64], &call, kit::ALL);
    run.ask(&mut [], 0, None);
    run.answer(&mut truth);
    for _ in 1..=5 {
        tail(&lanes(&run, &p), 0).iter().for_each(|x| out[x.1.1] += 1);
        run.ask(&mut [], 0, None);
        run.made_up(0);
    }
    out
}

#[test]
fn lanes_that_one_slot_fills_alone() {
    for (f, at_once, expected) in [
        (2, 1, [0; 3]),
        (2, 16, [22, 19, 16]),
        (4, 1, [4, 0, 0]),
        (4, 12, [48, 24, 16]),
        (8, 1, [0; 3]),
        (8, 16, [16, 8, 16]),
    ] {
        report(&format!("rows that show among {}, {at_once} at once", 3 * f + 1), rows(f, at_once), expected);
    }
}

/// X^n x in the ring.
fn turned(x: &[u32], n: usize) -> Poly {
    core::array::from_fn(|i| if i >= n { x[i - n] } else { ring::sub(0, x[256 + i - n]) })
}

/// s_1, from its polynomials 0 and 3, the first polynomial of s_2, and vectors that are X^-n times a polynomial of a
/// part, for unknown polynomials and n. It guesses these for two vectors.
fn guess(g: &yedoma::key::Group, known: [&[u32]; 3], found: &[(usize, Vec<u32>)]) -> Option<Vec<u32>> {
    let numbers = |part: usize| [1..6, 1..3, 4..5][part].clone().map(move |i| (part, i));
    let row = |(part, i): (usize, usize)| {
        let mut unit = [[0; 256]; mldsa::MAX_L];
        unit[i.min(4)] = [1; 256];
        if part == 0 { g.a.rows[i] } else { unit }
    };
    let pairs = (0..found.len()).flat_map(|a| (0..a).map(move |b| (&found[a], &found[b])));
    for (x, y) in pairs {
        for (i, j) in numbers(x.0).flat_map(|i| numbers(y.0).map(move |j| (i, j))).filter(|x| x.0 != x.1) {
            let mut m = Matrix { k: 6, l: 5, rows: [[[0; 256]; mldsa::MAX_L]; mldsa::MAX_K] };
            m.rows[..5].copy_from_slice(&[row((1, 0)), row((2, 3)), row((0, 0)), row(i), row(j)]);
            let (zero, t) = ([0; 256], |i: (usize, usize)| if i.0 == 0 { g.t[i.1] } else { [0; 256] });
            let sign = |i: (usize, usize), x: &[u32]| if i.0 == 0 { minus(&zero, x) } else { x.to_vec() };
            let base = [known[0], known[1], &minus(&g.t[0], known[2]), &t(i), &t(j), &zero].concat();
            let first = [&zero[..], &zero, &zero, &sign(i, &x.1), &zero, &zero].concat();
            let second = [&zero[..], &zero, &zero, &zero, &sign(j, &y.1), &zero].concat();
            let (Some(b), Some(u), Some(v)) =
                (preimage(&m, &base), preimage(&m, &first), preimage(&m, &second))
            else {
                continue;
            };
            let sum = |n: usize, k: usize| {
                let one = |l: usize| (turned(&u[256 * l..][..256], n), turned(&v[256 * l..][..256], k));
                let add = |l: usize| (0..256).map(move |c| (l, c));
                let parts: Vec<_> = (0..5).map(one).collect();
                let at = |(l, c): (usize, usize)| {
                    ring::add(b[256 * l + c], ring::add(parts[l].0[c], parts[l].1[c]))
                };
                (0..5).flat_map(add).map(at).collect::<Vec<_>>()
            };
            let first = |x: &[u32], l: usize, n: usize| {
                if n == 0 { x[256 * l] } else { ring::sub(0, x[256 * l + 256 - n]) }
            };
            let short = |n, k, l: usize| {
                ring::centre(ring::add(b[256 * l], ring::add(first(&u, l, n), first(&v, l, k)))).abs() <= 4
            };
            for (n, k) in (0..256).flat_map(|n| (0..256).map(move |k| (n, k))) {
                if [1, 2, 4].into_iter().all(|l| short(n, k, l)) && signs(g, &sum(n, k)) {
                    return Some(sum(n, k));
                }
            }
        }
    }
    None
}

/// Four holders in the sealed form, nobody corrupt. Three are resumed again and again on two attempts, with made-up
/// replies. At the end the store of the fourth is read, and the reader plays it on these replies, from the bytes of its
/// salt, which need not be secret in this form. Only the sums of Shift are read. The outcomes before and after the
/// read: slots of the test whose sums fit a short vector, those among them that are not empty, and the key.
fn by_shift(resumptions: usize) -> [(usize, usize, bool); 2] {
    let p = Profile::packed(1).under(Seals::All);
    let mut net = Net::new(&p, 10);
    let mut all = net.start();
    net.batch(&mut all, &order(&p, 2, 1, |a| a));
    let call = net.call(b"approved", &net.ready(), net.gates()[0]);
    let blind = |all: &mut [Party], set: Set, choice: usize, old: Option<&Rounds>| {
        let (mut run, mut sums) = (Run::new(&net, &call), Vec::new());
        for _ in 1..=4 {
            run.ask(all, set, old);
            let sent = run.unsealed();
            for (a, t) in run.script.tries.iter().enumerate() {
                for (part, s, &v) in
                    (0..3).flat_map(|k| t.parts[k].shift.iter().enumerate().map(move |x| (k, x.0, x.1)))
                {
                    let (place, held) = (run.plan.place_of_public(v), t.facts.held_in(&p, part, s));
                    if run.plan.round(place) == run.script.done() + 1 {
                        let term = |j: usize| values(&sent[j][run.plan.sent_at(place, j)], held.len(), 10);
                        let terms: Vec<_> = (0..4).map(term).collect();
                        let sum = |i: usize| terms.iter().map(|x| x[i]).sum::<u32>() % P;
                        sums.extend(held.iter().enumerate().map(|(i, &j)| ((a, part, j), sum(i))));
                    }
                }
            }
            run.made_up(choice as u64);
        }
        let challenges: Vec<_> = run.script.tries.iter().map(|t| t.c).collect();
        (run.sent, challenges, sums)
    };
    let mut record = vec![blind(&mut all, 0b1111, 0, None)];
    for k in 1..=resumptions {
        net.resume(&mut all, 0b111);
        let new = blind(&mut all, 0b111, k, Some(&record[0].0));
        record.push(new);
    }
    let before = from_shifts(net.group(), &record);
    let size = resumptions.div_ceil(3);
    each(&mut record[1..].chunks_mut(size).collect::<Vec<_>>(), |c, some| {
        for (i, x) in some.iter_mut().enumerate() {
            let mut twin = [(); 4].map(|_| net.party(3));
            twin[3] = net.copy(3);
            *x = blind(&mut twin, 0b1000, 1 + c * size + i, Some(&x.0));
        }
    });
    [before, from_shifts(net.group(), &record)]
}

/// The messages of a view, its challenges, and the sums of Shift by attempt, part and slot of the test.
type Blind = (Rounds, Vec<Poly>, Vec<((usize, usize, usize), u32)>);

/// Each slot of the test reads one hidden place in all views, so 256 differences fix its polynomial up to a rotation.
fn from_shifts(g: &yedoma::key::Group, record: &[Blind]) -> (usize, usize, bool) {
    let mut found = Vec::new();
    for (i, &((a, part, j), first)) in record[0].2.iter().enumerate() {
        let row = |x: &Blind| {
            let d = gap(&x.1[a], &record[0].1[a]);
            factors(&d, 0).chain([lift(fp::sub(x.2[i].1, first))]).collect()
        };
        let x = solve(record[1..].iter().map(row).collect(), 256, Q as u64);
        found.extend(x.filter(|x| x.iter().all(|&v| ring::centre(v).abs() <= 4)).map(|x| (a, part, j, x)));
    }
    let last = |part: usize| {
        found.iter().find(|x| (x.1, x.2 + 1) == (part, PARTS[part].shape().slots)).map(|x| &x.3[..])
    };
    let (Some(w), Some(k), Some(f)) = (last(0), last(1), last(2)) else { return (found.len(), 0, false) };
    let live: Vec<_> = found.iter().filter(|x| x.3 != [w, k, f][x.1]).map(|x| (x.1, x.3.clone())).collect();
    (found.len(), live.len(), guess(g, [k, f, w], &live).is_some())
}

#[test]
fn sums_of_shift_give_the_key_after_a_later_read() {
    let [before, after] = by_shift(256);
    report("Shift among 4, 256 resumptions and one later read", after, (116, 10, true));
    report("control, before the read", before, (0, 0, false));
}
