//! Frazil with no slots: Open of the check shows a nonce, e_o shows the masks of kits, and masked numbers on both give
//! the key. Set-up, key generation, batches and lists are those of the crates. A copy is a new process on the stored
//! forms and the old bytes of its salt. The adversary is the coordinator, with its record and the stores of the cheaters.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod replay;

use attacks_frazil::{each, forges, outcome, solve};
use common::World;
use common::play::Play;
use frazil::coordinator::entry;
use frazil::items::Order;
use frazil::key::Group;
use frazil::profile::{Form, Profile};
use frazil::view::{self, Name};
use mldsa::{Poly, Set::MlDsa65, ring};
use replay::{Cell, Record, Roles, generated, masks, name, open, record, row};
use seed_engine::large::{self, P};
use seed_engine::rule::ROUND_VIEW;

const NONCE: Order = Order { attempts: 1, kits: 0, coins: 0, short: true, turn: 0 };

/// Holders 0 to f send e_o and Open. In each setting: its words, the roles and the rules of the engine that are left out.
fn settings(p: &Profile) -> [(&'static str, Roles, u64); 5] {
    let f = p.f;
    let (filled, alone) =
        (Roles { cheaters: p.arc(0, f), hit: 1 << f }, Roles { cheaters: p.arc(0, f), hit: 0 });
    // Holder 0 is good, holder 1 is copied, and one cheater stands outside the panel.
    let beside = |last: usize| Roles { cheaters: p.arc(2, f - 1) | 1 << last, hit: 1 << 1 };
    let odd = |last: &usize| replay::factors(p, p.arc(0, f + 1), beside(*last)).0[0] & 1 == 1;
    let beside = beside((f + 1..p.n).find(odd).unwrap());
    [
        ("f cheaters and a copy fill the panel", filled, 0),
        ("f + 1 copies fill the panel, no cheater", Roles { cheaters: 0, hit: p.arc(0, f + 1) }, 0),
        ("control, f cheaters and a good holder fill the panel, no copy", alone, 0),
        ("control, a copy beside a good holder in the panel, f cheaters", beside, 0),
        ("twin of this control, on pads that read no view", beside, ROUND_VIEW),
    ]
}

/// False views on which Open shows a nonce. Each is one resumption of each copy.
const VIEWS: usize = 17;

fn nonces(cell: Cell) -> Vec<String> {
    let p = row(Form::Three, cell);
    let one = |(i, (words, roles, rules)): (usize, (&str, Roles, u64))| {
        let mut w = generated(&p);
        let x = record(&mut w, NONCE, rules);
        let views = open::views(&w, &x, roles, VIEWS);
        let shown = |k: usize| match open::places(&x, &views[..=k]) {
            Ok(found) => {
                format!("{k} false views show {} of 2816 places of the nonce", open::right(&w, &x, &found))
            }
            Err(why) => format!("{k} false views {why}"),
        };
        let all: Vec<_> = (VIEWS - (i == 0) as usize..=VIEWS).map(shown).collect();
        format!("{}, {words}: {}", name(&p), all.join(", "))
    };
    settings(&p).into_iter().enumerate().map(one).collect()
}

#[test]
fn open_shows_the_nonce() {
    outcome("batch-open", &nonces((3, 3, 1)));
}

#[test]
#[ignore = "two minutes on four cores"]
fn open_shows_the_nonce_among_five_and_nine() {
    outcome("batch-open-more", &[nonces((5, 5, 2)), nonces((9, 9, 4))].concat());
}

fn kits(cell: Cell) -> Vec<String> {
    let p = row(Form::Three, cell);
    let one = |(words, roles, rules): &(&str, Roles, u64)| {
        let mut w = generated(&p);
        let x = record(&mut w, Order { attempts: 0, kits: 256, coins: 0, short: true, turn: 0 }, *rules);
        // Each scaled piece of a mask errs by under one step.
        let (gaps, most) = (masks::gaps(&w, &x, &masks::guesses(&w, &x, *roles)), p.sets() as u64 + 1);
        format!(
            "{}, {words}: one false view shows {} of 256 masks modulo P / 4 within {most} steps of P / 2^22, and the \
             largest gap has {}",
            name(&p),
            gaps.iter().filter(|&&gap| gap <= most).count(),
            gaps.iter().max().unwrap()
        )
    };
    each(&settings(&p), one)
}

#[test]
fn e_o_shows_the_masks_of_kits() {
    outcome("batch-masks", &[(3, 3, 1), (5, 5, 2), (9, 9, 4)].map(kits).concat());
}

/// The names of the first items of a kind.
fn items(x: &Record, count: usize) -> Vec<Name> {
    let batch = x.last();
    (0..count).map(|index| Name { batch, index }).collect()
}

/// A masked number D that has opened, with its attempt, its kit and its challenge c with cc*. The number itself is kept
/// for the judge.
struct Masked {
    attempt: Name,
    kit: Name,
    d: u64,
    c: [i64; 256],
    cc: [i64; 256],
    behind: bool,
    number: u64,
}

/// The entry that is out goes to all signers, side by side. List alone takes an approval.
fn round(w: &mut World, play: &mut Play) {
    let approval = |_| play.approval(w).filter(|_| play.shown.is_empty());
    let (approvals, out): (Vec<_>, _) = ((0..w.p.t).map(approval).collect(), &play.out);
    play.answers = std::thread::scope(|s| {
        let all =
            w.parties.iter_mut().zip(approvals).map(|(x, approval)| s.spawn(|| x.sign(approval, out).ok()));
        all.collect::<Vec<_>>().into_iter().map(|x| x.join().unwrap()).collect()
    });
    assert!(play.read(w));
}

/// One approved list. The coordinator has one position after another masked and released, up to the first pass. It then
/// has all further positions masked, and shows the pass. It gives the masked numbers and the count of spent attempts.
fn list(w: &mut World, coin: Name, positions: &[(Name, Name)]) -> (Vec<Masked>, usize) {
    let (mut play, mut out) = (Play::new(w, w.p.all(), b"approved", coin, positions), Vec::new());
    round(w, &mut play);
    play.shown = play.reply.clone();
    let pick = |&i: &usize| w.coordinator.challenge((&play.mu, &play.shown, &play.first), i, &positions[i].0);
    let picks = each(&(0..positions.len()).collect::<Vec<_>>(), pick);
    // Play::step on true replies, with the picks at hand.
    let step = |w: &mut World, play: &mut Play, count: usize| {
        let from = play.named + play.asked;
        let d = view::step(&play.d, count, &picks[from..from + count].concat(), &play.reply);
        (play.named, play.asked, play.d) = (from, count, d);
        play.out = entry(view::STEP, &play.coin, &[&[count as u8], &play.reply]);
        round(w, play);
    };
    let mut mask = |w: &mut World, play: &mut Play, from: usize, count: usize, behind| {
        step(w, play, count);
        for (i, d) in (from..).zip(large::take(&play.reply, count).unwrap()) {
            let c = mldsa::sample::challenge(MlDsa65, &picks[i][..48]).map(|x| ring::centre(x) as i64);
            let turned = |k: usize, a: usize| if a + k < 256 { c[a + k] } else { -c[a + k - 256] };
            let cc = core::array::from_fn(|k| (0..256).map(|a| c[a] * turned(k, a)).sum());
            let ((attempt, kit), number) = (positions[i], number(w, &positions[i].0, &c, &cc));
            out.push(Masked { attempt, kit, d, c, cc, behind, number });
        }
    };
    for i in 0..positions.len() {
        mask(w, &mut play, i, 1, false);
        step(w, &mut play, 0);
        if play.passed().is_some() {
            if i + 1 < positions.len() {
                mask(w, &mut play, i + 1, positions.len() - i - 1, true);
            }
            (0..w.p.t).for_each(|j| drop(w.parties[j].sign(None, &play.show(i, j)).unwrap()));
            return (out, i + 1);
        }
    }
    (out, positions.len())
}

/// D less a guess of its mask, in units of P / 2^17, modulo 2^15 and centred. In these units the number of the test is
/// <c, u> plus a form in Gamma, where u is the product of nonce and key.
fn unmasked(d: u64, guess: u64) -> f64 {
    (large::sub(d, guess) as f64 * 131072.0 / P as f64 + 16384.0).rem_euclid(32768.0) - 16384.0
}

/// The judge's value of the number of the test, from the points of f + 1 holders that hold the attempt.
fn number(w: &World, attempt: &Name, c: &[i64; 256], cc: &[i64; 256]) -> u64 {
    let (panel, signed) = (w.p.arc(0, w.p.f + 1), |v: i64| v.rem_euclid(P as i64) as u64);
    let point = |j: usize| {
        let (u, gamma) = (&w.parties[j].attempt(attempt).unwrap().2.u, w.parties[j].secrets().0.points().2);
        let first = (0..256).map(|i| large::mul(signed(c[i]), u[i]));
        let second = (0..128).map(|i| large::mul(signed(cc[i] * (1 + (i > 0) as i64)), gamma[i]));
        large::mul(first.chain(second).fold(0, large::add), large::lagrange(panel, j))
    };
    (0..=w.p.f).map(point).fold(0, large::add)
}

#[test]
fn masked_numbers_show_behind_a_pass() {
    let play = |&cell: &Cell| {
        let p = row(Form::Three, cell);
        let mut w = generated(&p);
        let x = record(&mut w, Order { attempts: 16, kits: 64, coins: 4, short: true, turn: 0 }, 0);
        let [filled, alone] = [0, 2].map(|i| masks::guesses(&w, &x, settings(&p)[i].1));
        let (mut free, mut kits, mut shown) = (items(&x, 16), items(&x, 64), [0; 5]);
        for coin in items(&x, 4) {
            let positions: Vec<_> = free.iter().map(|a| (*a, kits.remove(0))).collect();
            let (masked, spent) = list(&mut w, coin, &positions);
            for y in &masked {
                let near =
                    |guess: &[u64]| unmasked(large::sub(y.d, y.number), guess[y.kit.index]).abs() < 0.5;
                let freed = w.parties.iter().all(|party| party.free(&y.attempt, &y.kit) == [true, false]);
                let all = [true, y.behind, y.behind && freed, near(&filled), near(&alone)];
                (0..5).for_each(|i| shown[i] += all[i] as usize);
            }
            free.drain(..spent);
        }
        let [all, behind, freed, filled, alone] = shown;
        format!(
            "{}: four lists mask {all} numbers, {behind} of them behind a pass, where all holders free {freed} attempts. \
             A copy beside f cheaters shows {filled} numbers modulo P / 4 within P / 2^18. Control, no copy: {alone}",
            name(&p)
        )
    };
    outcome("batch-behind", &each(&[(3, 3, 1), (5, 5, 2), (9, 9, 4)], play));
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    let (mut sums, (x, y)) = ([0.0; 8], (a.as_chunks::<8>(), b.as_chunks::<8>()));
    x.0.iter().zip(y.0).for_each(|(u, v)| (0..8).for_each(|i| sums[i] += u[i] * v[i]));
    sums.iter().sum::<f64>() + x.1.iter().zip(y.1).map(|(u, v)| u * v).sum::<f64>()
}

/// Least squares for each right side, by the columns of the system.
fn least_squares(mut columns: Vec<Vec<f64>>, sides: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let (n, sizes): (_, Vec<_>) = (columns.len(), columns.iter().map(|x| dot(x, x).sqrt()).collect());
    columns.iter_mut().zip(&sizes).for_each(|(x, size)| x.iter_mut().for_each(|v| *v /= size));
    let row = |&i: &usize| (0..=i).map(|k| dot(&columns[i], &columns[k])).collect::<Vec<_>>();
    let mut l = each(&(0..n).collect::<Vec<_>>(), row);
    for from in (0..n).step_by(64) {
        let to = n.min(from + 64);
        let (done, rest) = l.split_at_mut(from);
        let ahead = |row: &Vec<f64>| {
            let mut row = row.clone();
            (from - from.min(64)..from)
                .for_each(|k| row[k] = (row[k] - dot(&row[..k], &done[k][..k])) / done[k][k]);
            row
        };
        let moved = each(rest, ahead);
        l.truncate(from);
        l.extend(moved);
        for i in from..to {
            let (done, rest) = l.split_at_mut(i);
            let row = &mut rest[0];
            (from..i).for_each(|k| row[k] = (row[k] - dot(&row[..k], &done[k][..k])) / done[k][k]);
            row[i] = (row[i] - dot(&row[..i], &row[..i])).sqrt();
        }
    }
    let solve = |side: &Vec<f64>| {
        let mut x: Vec<_> = columns.iter().map(|c| dot(c, side)).collect();
        (0..n).for_each(|i| x[i] = (x[i] - dot(&l[i][..i], &x[..i])) / l[i][i]);
        (0..n).rev().for_each(|i| x[i] = (x[i] - (i + 1..n).map(|k| l[k][i] * x[k]).sum::<f64>()) / l[i][i]);
        x.iter().zip(&sizes).map(|(v, size)| v / size).collect()
    };
    sides.iter().map(solve).collect()
}

/// p(1/X).
fn turned(p: &[i64]) -> Poly {
    core::array::from_fn(|i| ring::reduce_signed(if i == 0 { p[0] } else { -p[256 - i] }))
}

/// Whether five nonces with their products u give the key. Since s_2 = t - A s_1, each gives 256 equations on s_1.
fn key(g: &Group, nonces: &[Vec<i64>], products: &[f64]) -> bool {
    let column = |l: usize| {
        let (mut unit, mut out) = ([[0; 256]; 5], [[0; 256]; 6]);
        unit[l][0] = 1;
        g.matrix().times(&unit, &mut out);
        out
    };
    let (a, mut m, mut b): ([_; 5], _, _) = (core::array::from_fn(column), Vec::new(), Vec::new());
    for (x, u) in nonces.iter().zip(products.chunks(256)) {
        let less = |mut from: Poly, by: &[Poly; 6]| {
            (0..6).for_each(|i| {
                ring::sub_assign(&mut from, &ring::multiply(&turned(&x[1280 + 256 * i..]), &by[i]))
            });
            from
        };
        let factors: Vec<_> = (0..5).map(|l| less(turned(&x[256 * l..]), &a[l])).collect();
        let entry = |v: &Poly, r, k| if k <= r { v[r - k] } else { ring::sub(0, v[256 + r - k]) };
        m.extend((0..256).map(|r| (0..1280).map(|k| entry(&factors[k / 256], r, k % 256)).collect()));
        b.extend(less(turned(&u.iter().map(|v| v.round() as i64).collect::<Vec<_>>()), g.t()));
    }
    solve(m, b).is_some_and(|s| forges(g.pk(), g.t(), &s))
}

#[test]
#[ignore = "three minutes on four cores"]
fn masked_numbers_on_shown_nonces_give_the_key() {
    const NONCES: usize = 5;
    // A nonce stands once in a list, and the values must outnumber the 256 unknowns of each u and the 128 of Gamma.
    const LISTS: usize = 285;
    const FRONT: usize = 16 - NONCES;
    let p = row(Form::Three, (3, 3, 1));
    let (mut w, [filled, _, alone, ..]) = (generated(&p), settings(&p).map(|x| x.1));
    let batches: Vec<_> = (0..NONCES).map(|_| record(&mut w, NONCE, 0)).collect();
    let views: Vec<_> = batches.iter().map(|x| (x, open::views(&w, x, filled, VIEWS))).collect();
    let nonces = each(&views, |(x, views)| open::places(x, views).unwrap());
    let known: Vec<_> = batches.iter().map(|x| items(x, 1)[0]).collect();
    let (mut fresh, mut coins, mut kits, mut hit) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut columns, mut sides) = (vec![Vec::new(); 256 * NONCES + 128], [Vec::new(), Vec::new()]);
    let (mut resumptions, step) = (0, p.factor() as f64 * 131072.0 / P as f64);
    for _ in 0..LISTS {
        if fresh.len() < FRONT || kits.len() < FRONT || coins.is_empty() {
            let x = record(&mut w, Order { attempts: 80, kits: 506, coins: 46, short: true, turn: 0 }, 0);
            fresh.extend(items(&x, 80));
            kits.extend(items(&x, 506));
            coins.extend(items(&x, 46));
        }
        if hit.len() < NONCES {
            let x = record(&mut w, Order { attempts: 0, kits: 512, coins: 0, short: true, turn: 0 }, 0);
            let [a, b] = [filled, alone].map(|roles| masks::guesses(&w, &x, roles));
            hit.extend(items(&x, 512).into_iter().map(|kit| (kit, [a[kit.index], b[kit.index]])));
            resumptions += 1;
        }
        // Other attempts stand in front until one passes, and the known ones stand behind them on kits that are hit.
        let used: Vec<_> = hit.drain(..NONCES).collect();
        let front = fresh[..FRONT].iter().copied().zip(kits.drain(..FRONT));
        let positions: Vec<_> = front.chain(known.iter().zip(&used).map(|(a, kit)| (*a, kit.0))).collect();
        let (masked, spent) = list(&mut w, coins.remove(0), &positions);
        assert!(spent <= FRONT);
        fresh.drain(..spent);
        // The number is <c, u> plus a linear form in Gamma. One near the end of the range may have wrapped.
        for (i, x) in
            masked[FRONT..].iter().enumerate().filter(|(i, x)| unmasked(x.d, used[*i].1[0]).abs() < 14e3)
        {
            let of_u = (0..256 * NONCES).map(|k| if k / 256 == i { x.c[k % 256] as f64 } else { 0.0 });
            let of_gamma = (0..128).map(|k| step * (x.cc[k] * (1 + (k > 0) as i64)) as f64);
            columns.iter_mut().zip(of_u.chain(of_gamma)).for_each(|(column, v)| column.push(v));
            (0..2).for_each(|k| sides[k].push(unmasked(x.d, used[i].1[k])));
        }
    }
    let (count, found, g) = (sides[0].len(), least_squares(columns, &sides), w.parties[0].group());
    let word = |x: bool| if x { "the key" } else { "no key" };
    let lines = [
        format!(
            "{}, one cheater, and one holder that is copied in {} batches",
            name(&p),
            NONCES + resumptions
        ),
        format!(
            "Open shows {NONCES} nonces in {} resumptions, and e_o the masks of kits in {resumptions}",
            VIEWS * NONCES
        ),
        format!(
            "{LISTS} approved lists, which are enough, mask {} numbers on these nonces and kits behind a pass, and {count} \
             of them are used",
            LISTS * NONCES
        ),
        format!(
            "least squares for each u, and then linear algebra modulo q: {}",
            word(key(g, &nonces, &found[0]))
        ),
        format!("control, with no copy in the batches of kits: {}", word(key(g, &nonces, &found[1]))),
    ];
    outcome("batch-values-key", &lines);
}
