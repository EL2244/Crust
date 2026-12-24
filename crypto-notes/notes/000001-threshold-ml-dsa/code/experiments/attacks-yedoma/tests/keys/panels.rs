//! Panels of f + 1 neighbours open t on a false rho, and D on false cubes. Kept squares take a changed reply.
use crate::again::{Shown, no_hook, record, resume};
use crate::algebra::{Rows, kept, key_from_residues, known_part, solve, values};
use crate::kit::common::replay::{minus, plus, put, recorded, scaled};
use crate::kit::{Made, report, signs};
use harness::seed::Seeds;
use mldsa::{Q, Set::MlDsa65, ring};
use seed_engine::program::{Place, Plan, Public, Wire, members};
use seed_engine::{Set, fq, wire};
use std::collections::HashMap;
use yedoma::ideal::open;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

fn senders(plan: &Plan, place: Place) -> Set {
    plan.places(plan.round(place)).iter().find(|x| x.0 == place).unwrap().1
}

/// The pieces whose senders pass a test, each with its first lane and its length.
fn pieces(plan: &Plan, all: &[(Wire, Public)], test: impl Fn(Set) -> bool) -> Vec<(usize, Public, usize)> {
    let (mut at, mut out) = (0, Vec::new());
    for &(w, p) in all {
        if test(senders(plan, plan.place_of_public(p))) {
            out.push((at, p, plan.count(w)));
        }
        at += plan.count(w);
    }
    out
}

/// The part of j at an open place of residues. A seal that stays shut leaves noise, which is read too.
fn part(plan: &Plan, seen: &Shown, p: Public, count: usize, j: usize) -> Vec<u32> {
    let place = plan.place_of_public(p);
    values(&seen.sent[plan.round(place)][j][plan.sent_at(place, j)], count, 23)
        .iter()
        .map(|x| x % Q)
        .collect()
}

/// The sum of all parts.
fn summed(plan: &Plan, seen: &Shown, p: Public, count: usize) -> Vec<u32> {
    let all = members(senders(plan, plan.place_of_public(p)));
    all.into_iter().fold(vec![0; count], |sum, j| plus(&sum, &part(plan, seen, p, count, j)))
}

/// Ten false cubes for each line of these pieces. A residue a is its root s times a cube root of one, a trit is
/// (a / s - a^2 / s^2) / 1898495, and a false cube puts another root in the place of s.
struct Cubes {
    lines: usize,
    told: Vec<u32>,
    /// For trit number d of a line and each root of one: the true trit and the false one.
    trits: [[(u32, u32); 3]; 10],
}

impl Cubes {
    fn new(m: &Made, pieces: &[(usize, Public, usize)]) -> Cubes {
        let (plan, l) = m.host.layout();
        let (slot, one) = (&l.slots[0], (2..).map(|x| fq::power(x, (Q - 1) / 3)).find(|&x| x != 1).unwrap());
        let (lines, mut told) =
            (slot.lines[0].count(), recorded(plan, &m.rec, slot.trits.2, plan.count(slot.trits.0), 23));
        assert!(told.iter().all(|&x| x != 0));
        let factor =
            |d: usize| fq::power(1 + u32::from_le_bytes(Seeds::Fixed("cube").get("r", d, 0)) % (Q - 1), 3);
        let trit = |x: u32| ring::mul(ring::sub(x, ring::mul(x, x)), fq::inverse(1898495));
        let both = |d: usize, k: usize| {
            let x = fq::power(one, k as u32);
            (trit(x), trit(ring::mul(x, fq::inverse(fq::power(factor(d), 1862315)))))
        };
        for line in pieces.iter().flat_map(|x| x.0..x.0 + x.2) {
            (0..10).for_each(|d| told[d * lines + line] = ring::mul(told[d * lines + line], factor(d)));
        }
        Cubes { lines, told, trits: core::array::from_fn(|d| core::array::from_fn(|k| both(d, k))) }
    }

    /// Tells them in their round.
    fn tell(&self, m: &Made, r: usize, replies: &mut [Vec<u8>]) {
        let (plan, l) = m.host.layout();
        let (place, mut b) = (plan.place_of_public(l.slots[0].trits.2), Vec::new());
        if r == plan.round(place) {
            wire::put_values(&mut b, &self.told, 23);
            put(plan, replies, place, &b);
        }
    }

    /// The true and the false candidates of a line, for the roots of one that the digits of k name.
    fn candidates(&self, k: usize) -> [(u32, u32); 5] {
        let at = |d: usize| self.trits[d][k / 3usize.pow(d as u32) % 3];
        core::array::from_fn(|i| {
            let (low, high) = (at(i), at(5 + i));
            (ring::add(low.0, ring::mul(3, high.0)), ring::add(low.1, ring::mul(3, high.1)))
        })
    }

    /// All k by the change of D that they cause.
    fn table(&self) -> HashMap<u32, Vec<usize>> {
        let mut out: HashMap<u32, Vec<usize>> = HashMap::new();
        for k in 0..3usize.pow(10) {
            let term = |(i, x): (usize, &(u32, u32))| ring::mul(ring::sub(x.1, x.0), 1 << (4 * i));
            out.entry(self.candidates(k).iter().enumerate().map(term).fold(0, ring::add))
                .or_default()
                .push(k);
        }
        out
    }
}

/// What the adversary knows of the 2,816 coefficients: the true values, the values in the run on false cubes, and the
/// coefficients whose cubes were false.
struct Known {
    real: Vec<Option<u32>>,
    bent: Vec<Option<u32>>,
    moved: Vec<bool>,
}

impl Known {
    fn nothing() -> Known {
        Known { real: vec![None; 2816], bent: vec![None; 2816], moved: vec![false; 2816] }
    }

    /// From the change of D on the lines of these pieces. A line with more than one fit stays unknown.
    fn read(m: &Made, cubes: &Cubes, pieces: &[(usize, Public, usize)], seen: &Shown) -> Known {
        let (mut out, table, mut lines) = (Known::nothing(), cubes.table(), vec![None; cubes.lines]);
        for &(at, p, count) in pieces {
            let plan = m.host.layout().0;
            let change = minus(&summed(plan, seen, p, count), &recorded(plan, &m.rec, p, count, 23));
            let fit = |x| table.get(x).filter(|all| all.len() == 1).map(|all| cubes.candidates(all[0]));
            change.iter().enumerate().for_each(|(i, x)| lines[at + i] = Some(fit(x)));
        }
        for (n, lane) in kept(m).into_iter().enumerate() {
            let line = lines[lane % cubes.lines];
            out.moved[n] = line.is_some();
            (out.real[n], out.bent[n]) = line.flatten().map(|x| x[lane / cubes.lines]).unzip();
        }
        out
    }
}

/// Resumptions on a false rho each, the first also on false cubes if asked. It gives the count after which the key signs.
fn false_rho(m: &Made, (cheaters, hit): (Set, Set), with_cubes: bool, most: usize) -> Option<usize> {
    let ((plan, l), set) = (m.host.layout(), cheaters | hit);
    let rho_at = plan.place_of_public(l.rho);
    let (a, t, mut known) = (Rows::of(&m.group.a), m.group.t.as_flattened(), Known::nothing());
    let (mut rows, mut free, mut extra) = (Vec::new(), Vec::new(), Vec::new());
    for k in 1..=most {
        let (rho, false_cubes) = ([k as u8; 32], with_cubes && k == 1);
        let lines = pieces(plan, &l.slots[0].opened, |x| x & !set == 0);
        let cubes = false_cubes.then(|| Cubes::new(m, &lines));
        let mut lie = |r, replies: &mut [Vec<u8>]| {
            cubes.iter().for_each(|x| x.tell(m, r, replies));
            if r == plan.round(rho_at) {
                put(plan, replies, rho_at, &rho);
            }
        };
        let seen = resume(m, (cheaters, hit), plan.round(rho_at) + 1, &mut lie, &mut no_hook).unwrap();
        if let Some(cubes) = &cubes {
            known = Known::read(m, cubes, &lines, &seen);
        }
        if k == 1 {
            // The unknowns: the coefficients of s_1 that have not shown, and the false ones of lines with two fits.
            free = (0..1280).filter(|&c| known.real[c].is_none()).collect();
            extra = (0..1280).filter(|&c| known.moved[c] && known.real[c].is_none()).collect();
            for n in (0..1536).filter(|&n| known.real[1280 + n].is_some()) {
                let row = a.row(n);
                let right =
                    ring::sub(ring::sub(t[n], known.real[1280 + n].unwrap()), known_part(&row, &known.real));
                rows.push(
                    free.iter().map(|&c| row[c]).chain(extra.iter().map(|_| 0)).chain([right]).collect(),
                );
            }
        }
        let other = Rows::of(&mldsa::sample::expand_a(MlDsa65, &rho));
        for (at, p, count) in pieces(plan, &l.t, |x| x & !set == 0) {
            for (n, shown) in (at..).zip(summed(plan, &seen, p, count)) {
                // shown is A' s_1' + s_2'. Where s_2' is s_2, it is t - A s_1.
                let (new, moved) = (other.row(n), |c: usize| false_cubes && known.moved[c]);
                let (old, rest) = match (moved(1280 + n), known.bent[1280 + n]) {
                    (false, _) => (a.row(n), t[n]),
                    (true, Some(x)) => (vec![0; 1280], x),
                    (true, None) => continue,
                };
                let values = if false_cubes { &known.bent } else { &known.real };
                let sum = ring::sub(known_part(&new, values), known_part(&old, &known.real));
                let left = free.iter().map(|&c| ring::sub(if moved(c) { 0 } else { new[c] }, old[c]));
                let more = extra.iter().map(|&c| if false_cubes { new[c] } else { 0 });
                rows.push(
                    left.chain(more).chain([ring::sub(ring::sub(shown, rest), sum)]).collect::<Vec<_>>(),
                );
            }
        }
        if let Some(x) = solve(&rows, free.len() + extra.len(), Q) {
            let mut s1: Vec<u32> = known.real[..1280].iter().map(|x| x.unwrap_or(0)).collect();
            free.iter().zip(x).for_each(|(&c, x)| s1[c] = x);
            return signs(&m.group, &s1).then_some(k);
        }
    }
    None
}

/// The f + 1 holders from first on. The one with this rank is hit, and the others cheat.
fn panel(p: &Profile, first: usize, rank: usize) -> (Set, Set) {
    let all: Set = (0..=p.f).map(|i| 1 << ((first + i) % p.n)).sum();
    let hit = 1 << ((first + rank) % p.n);
    (all & !hit, hit)
}

/// A piece of t holds 1,536 / N equations, so s_1 takes 5N / 6 resumptions. False cubes show one coefficient in N,
/// which leaves (5N - 11) / 6. On slots D is packed, and no panel opens it.
fn plays(p: Profile, panels: &[(usize, usize)], alone: usize, with_cubes: Option<usize>) {
    let (m, n) = (Made::new(&p, 1).1, p.n);
    assert!(alone == (5 * n).div_ceil(6) && with_cubes.is_none_or(|x| x == (5 * n - 11).div_ceil(6)));
    for &(first, rank) in panels {
        let who = panel(&p, first, rank);
        let text = format!("N = {n}, cheaters {:b}, hit {:b}: resumptions to the key", who.0, who.1);
        report(&format!("false rho, {text}"), false_rho(&m, who, false, alone + 1), Some(alone));
        if with_cubes.is_some() {
            report(&format!("false rho and cubes, {text}"), false_rho(&m, who, true, alone + 1), with_cubes);
        }
    }
    report(
        &format!("false rho, N = {n}, all hit, no cheater"),
        false_rho(&m, (0, (1 << n) - 1), false, 1),
        Some(1),
    );
}

#[test]
fn panels_among_three() {
    plays(Profile::least(1), &[(0, 0), (1, 1), (2, 0)], 3, Some(1));
}

#[test]
fn panels_among_four_on_slots() {
    plays(Profile::packed(1), &[(0, 1), (3, 0)], 4, None);
}

#[test]
fn panels_among_five() {
    plays(Profile::least(2), &[(0, 0), (3, 1)], 5, Some(3));
}

#[test]
fn panels_among_nine() {
    plays(Profile::least(4), &[(2, 4)], 8, Some(6));
}

#[test]
#[ignore = "five minutes"]
fn panels_among_seventeen() {
    plays(Profile::least(8), &[(3, 0)], 15, Some(13));
}

/// One resumption of three rounds on false cubes. It gives the coefficients of the key that are read rightly.
fn false_cubes(m: &Made, (cheaters, hit): (Set, Set)) -> usize {
    let (plan, l) = m.host.layout();
    let lines = pieces(plan, &l.slots[0].opened, |x| x & !(cheaters | hit) == 0);
    let (cubes, last) = (Cubes::new(m, &lines), plan.round(plan.place_of_public(lines[0].1)));
    let seen = resume(m, (cheaters, hit), last, &mut |r, replies| cubes.tell(m, r, replies), &mut no_hook);
    let (known, key) = (Known::read(m, &cubes, &lines, &seen.unwrap()), m.secret());
    let truth = key.s1[..5].iter().chain(&key.s2[..6]).flatten();
    known.real.iter().zip(truth).filter(|x| *x.0 == Some(*x.1)).count()
}

#[test]
fn false_cubes_show_one_coefficient_in_n() {
    for (f, shown) in [(1, 965), (2, 576), (4, 325)] {
        let p = Profile::least(f);
        let text = format!("false cubes, N = {}, one resumption: coefficients of 2,816", p.n);
        report(&text, false_cubes(&Made::new(&p, 1).1, panel(&p, 0, 0)), shown);
    }
}

/// A resumption up to the opened cubes, in which the reply to the kept squares of slot 0 grows by 1. So the cubes grow
/// by the residues under them.
fn grown(m: &Made, who: (Set, Set)) -> (Shown, Shown) {
    let (plan, l) = m.host.layout();
    let (a, squares, cubes) = l.slots[0].trits;
    let (place, last) = (plan.place_of(squares), plan.round(plan.place_of_public(cubes)));
    let mut lie = |r, replies: &mut [Vec<u8>]| {
        if r == plan.round(place) {
            let (old, mut b) = (values(&replies[0][plan.reply_at(place, 0)], plan.count(a), 23), Vec::new());
            wire::put_values(&mut b, &old.iter().map(|&x| ring::add(x, 1)).collect::<Vec<_>>(), 23);
            put(plan, replies, place, &b);
        }
    };
    (resume(m, who, last, &mut lie, &mut no_hook).unwrap(), record(m, last))
}

#[test]
fn a_changed_reply_shows_a_wire_if_all_are_hit() {
    for p in [Profile::least(1), Profile::least(2), Profile::least(2).under(Seals::All)] {
        let (m, form) = (Made::new(&p, 2).1, if p.sealed() { "sealed" } else { "plain" });
        let ((plan, l), (new, old)) = (m.host.layout(), grown(&m, (0, (1 << p.n) - 1)));
        let (cubes, count) = (l.slots[0].trits.2, plan.count(l.slots[0].trits.0));
        let shown = minus(&summed(plan, &new, cubes, count), &summed(plan, &old, cubes, count));
        let text =
            format!("a changed reply, N = {}, {form}, all hit, one resumption of two rounds: key", p.n);
        report(&text, signs(&m.group, &key_from_residues(&m, &shown)), true);
    }
}

/// The same on one slot with a good holder left. Each own message is read against the recorded one, and all are joined.
fn own_cubes(m: &Made, hit: Set) -> bool {
    let ((plan, l), (new, old)) = (m.host.layout(), grown(m, (0, hit)));
    let (cubes, count) = (l.slots[0].trits.2, plan.count(l.slots[0].trits.0));
    let point = |j| {
        let change = minus(&part(plan, &new, cubes, count, j), &part(plan, &old, cubes, count, j));
        scaled(&change, fq::inverse(fq::lagrange((1 << m.p.n) - 1, j)))
    };
    let points: Vec<_> = members(hit).into_iter().map(point).collect();
    signs(&m.group, &key_from_residues(m, &open(hit, 0, &points.iter().map(|x| &x[..]).collect::<Vec<_>>())))
}

/// Two resumptions on a false rho each. In each piece of holder j its message and those of the cheaters are read
/// against the recorded ones, so that only pads toward good holders are left. It gives the points of its share of s_1
/// that are read rightly. Beside the shares of f cheaters they are the key.
fn own_rho(m: &Made, cheaters: Set, j: usize) -> usize {
    let ((plan, l), mut rows) = (m.host.layout(), Vec::new());
    let (rho_at, a) = (plan.place_of_public(l.rho), Rows::of(&m.group.a));
    let (last, own) = (plan.round(rho_at) + 1, pieces(plan, &l.t, |x| x >> j & 1 == 1));
    let old = record(m, last);
    for k in 1..=2 {
        let mut lie = |r, replies: &mut [Vec<u8>]| {
            if r == plan.round(rho_at) {
                put(plan, replies, rho_at, &[k; 32]);
            }
        };
        let new = resume(m, (cheaters, 1 << j), last, &mut lie, &mut no_hook).unwrap();
        let other = Rows::of(&mldsa::sample::expand_a(MlDsa65, &[k; 32]));
        for &(at, p, count) in &own {
            let (panel, zero) = (senders(plan, plan.place_of_public(p)), vec![0; 1280]);
            let change = |x| minus(&part(plan, &new, p, count, x), &part(plan, &old, p, count, x));
            let sum = members(panel & (cheaters | 1 << j))
                .into_iter()
                .fold(vec![0; count], |s, x| plus(&s, &change(x)));
            let term = |c: usize| scaled(&m.shares[c].opened().0[..1280], fq::lagrange(panel, c));
            let known = members(panel & cheaters).into_iter().fold(zero, |s, c| plus(&s, &term(c)));
            for (n, x) in (at..).zip(sum) {
                let row = minus(&other.row(n), &a.row(n));
                let rest = row.iter().zip(&known).fold(x, |s, (&a, &b)| ring::sub(s, ring::mul(a, b)));
                rows.push([row, vec![ring::mul(rest, fq::inverse(fq::lagrange(panel, j)))]].concat());
            }
        }
    }
    solve(&rows, 1280, Q).unwrap().iter().zip(m.shares[j].opened().0).filter(|x| x.0 == x.1).count()
}

/// Among three each cheater fills a panel with the hit holder, so it is hit with no cheater there.
#[test]
fn pads_that_read_the_view_hide_own_messages() {
    for p in [Profile::least(1), Profile::packed(1), Profile::least(2), Profile::least(4)] {
        let (m, (cheaters, j)) =
            (Made::new(&p, 1).1, if p.n == 3 { (0, 0) } else { ((1 << p.f) - 1, p.f + 1) });
        let text = format!("false rho twice, N = {}, hit holder {j}: points of 1,280", p.n);
        report(
            &format!("control, cheaters {cheaters:b}, a good holder in each panel, {text}"),
            own_rho(&m, cheaters, j),
            0,
        );
        report(&format!("all others cheat, {text}"), own_rho(&m, ((1 << p.n) - 1) & !(1 << j), j), 1280);
    }
    for p in [Profile::least(1), Profile::least(2), Profile::least(2).under(Seals::All)] {
        let (m, form) = (Made::new(&p, 2).1, if p.sealed() { "sealed" } else { "plain" });
        let text = format!("control, a changed reply, N = {}, one slot, {form}, all hit but one: key", p.n);
        report(&text, own_cubes(&m, (1 << (p.n - 1)) - 1), false);
    }
}

/// Among four on two slots the cubes are packed. Holder j has the point x = j + 1, and the slots have 0 and -1. Its
/// bundle changes by (x + 1) a(x) for a line a, and by covers, which are x (x + 1) times a line. So three bundles give
/// a(0).
fn packed_cubes(m: &Made, who: (Set, Set)) -> bool {
    let ((plan, l), (new, old)) = (m.host.layout(), grown(m, who));
    let (count, r) = (plan.count(l.slots[0].trits.0), new.sent.len() - 1);
    let bundle = |seen: &Shown, j: usize| {
        // The bundle of residues is the last one. Parts that are not packed follow it, and then tags.
        let tags = seen.sent[r][j].len() - 32 * (plan.sealers(r).0 & !(1 << j)).count_ones() as usize;
        let others = plan.places(r).into_iter().filter(|x| !x.2 && x.1 >> j & 1 == 1);
        let end = others.map(|x| plan.sent_at(x.0, j).start).min().unwrap_or(tags);
        let sent = values(&seen.sent[r][j][end - wire::bytes(count, 23)..end], count, 23);
        sent.iter().map(|x| x % Q).collect::<Vec<_>>()
    };
    let three: Vec<u32> = members(who.0 | who.1)[..3].iter().map(|&j| j as u32 + 1).collect();
    let term = |x: u32| {
        let under =
            three.iter().filter(|&&y| y != x).fold(x * (x + 1), |s, &y| ring::mul(s, ring::sub(x, y)));
        scaled(&minus(&bundle(&new, x as usize - 1), &bundle(&old, x as usize - 1)), fq::inverse(under))
    };
    let sum = three.iter().fold(vec![0; count], |s, &x| plus(&s, &term(x)));
    signs(&m.group, &key_from_residues(m, &scaled(&sum, three.iter().product())))
}

/// Lean seals are claimed for two holders among four that are corrupt or hit.
#[test]
fn packed_cubes_open_to_three_of_four() {
    let p = Profile::packed(1);
    let forms = [
        (p, "plain", true),
        (p.under(Seals::Lean), "lean seals", true),
        (p.under(Seals::All), "sealed", false),
    ];
    for (p, form, key) in forms {
        let m = Made::new(&p, 1).1;
        let text = format!(
            "packed cubes, N = 4, {form}, one resumption: key with a cheater and two hit, three hit, four hit"
        );
        report(
            &text,
            [(1, 0b110), (0, 0b1101), (0, 0b1111)].map(|who| packed_cubes(&m, who)),
            [key, key, true],
        );
    }
    let lean = Made::new(&p.under(Seals::Lean), 1).1;
    report(
        "control, false rho, N = 4, lean seals, a cheater and one hit",
        false_rho(&lean, (1, 2), false, 5),
        None,
    );
}

#[test]
fn sealed_panels_need_all_holders() {
    for p in [Profile::least(1).under(Seals::All), Profile::packed(1).under(Seals::All)] {
        let (m, n) = (Made::new(&p, 1).1, p.n);
        let but_one = false_rho(&m, (1, (1 << (n - 1)) - 2), false, 5);
        report(
            &format!("control, false rho, sealed, N = {n}, one cheater, and all hit but one"),
            but_one,
            None,
        );
        report(
            &format!("false rho, sealed, N = {n}, all hit"),
            false_rho(&m, (0, (1 << n) - 1), false, 1),
            Some(1),
        );
    }
    // Noise fits a line now and then.
    for (f, control, all) in [(1, 3, 2812), (2, 2, 2803), (4, 0, 2802)] {
        let p = Profile::least(f).under(Seals::All);
        let (m, text) =
            (Made::new(&p, 1).1, format!("false cubes, sealed, N = {}: coefficients of 2,816", p.n));
        report(&format!("control, {text}, one panel"), false_cubes(&m, panel(&p, 0, 0)), control);
        report(&format!("{text}, all hit"), false_cubes(&m, (0, (1 << p.n) - 1)), all);
    }
}
