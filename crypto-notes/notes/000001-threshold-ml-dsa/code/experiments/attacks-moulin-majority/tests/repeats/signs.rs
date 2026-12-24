//! Route C, at 3 of 3 and four attempts: place 0 repeats once, place 1 is curious, and nobody discloses.
use crate::routes::{Running, audit, masks, shift, weight};
use attacks_moulin_majority::algebra::{minus, put, solve, values};
use attacks_moulin_majority::desk::{Branch, Record};
use attacks_moulin_majority::each;
use attacks_moulin_majority::world::{Process, World};
use moulin_core::dist::{BLOCK, COORDINATES, M, NOISE_BITS, NUMBER_BITS, NUMBERS, V};
use moulin_core::field::Fp;
use moulin_core::hadamard::on_blocks;
use moulin_core::hash::g;
use moulin_core::ntt::{self, N, forward_each};
use moulin_core::pack::read_values;
use moulin_core::secret::Secret;
use moulin_core::shamir::{Fit, lagrange, numbers};
use moulin_majority::coins::{COIN_BITS, Coins, STEPS, TIED, Work};
use moulin_majority::engine::{Engine, HALF, Sizes, bits};
use moulin_majority::extension::K;
use moulin_majority::fold::{first_fold, first_weights, pieces};
use moulin_majority::plain::{RUNS, correlation};
use moulin_majority::relations::{Claim, Relations};
use moulin_majority::wire::Landed;

const ATTEMPTS: usize = 4;
// The counts for each attempt, here and in own_points, are those of Plain::new in the crate.
const SIGNS: usize = 62_716 * ATTEMPTS;
const COINS: usize = RUNS * BLOCK;
const PRODUCTS: usize = 72_329 * ATTEMPTS;
const FINE: usize = NUMBERS * NUMBER_BITS;
const MASK: usize = 2 * ATTEMPTS * COORDINATES;

/// Whether a sign is a bit of the fine noise, which enters no product.
fn fine(n: usize) -> bool {
    n >= COINS && (FINE..FINE + NOISE_BITS).contains(&((n - COINS) % COIN_BITS))
}

/// The working and output points of the curious party.
fn own_points(record: &Record, curious: &Process) -> [Vec<Fp>; 2] {
    let (task, k) = (&record.session.task, ATTEMPTS);
    let kept = [6_130 * k + COORDINATES, 2 * COORDINATES * k];
    let sizes = Sizes { signs: SIGNS, masks: 3_981 * k, kept, first: MASK + COORDINATES, products: PRODUCTS };
    let (mut engine, ch, round) = (Engine::new(sizes), curious.channel_inside(task), &record.rounds[1]);
    engine.deal(&ch);
    engine.squares(&ch, &Landed::cut(round.fields.clone(), &task.group, 1, &round.reply.to(1)).unwrap());
    [engine.work.plain.to_vec(), engine.kept.0.to_vec()]
}

fn half_sum(signs: &[Fp], weights: &[i64]) -> Vec<Fp> {
    let at = |g: usize| {
        (0..14).fold(Fp::ZERO, |sum, i| sum + HALF * Fp::from_i64(weights[i]) * signs[BLOCK * i + g])
    };
    (0..BLOCK).map(at).collect()
}

/// Rounds 3 to 10 on given points and opened values, as far as they fix the factors of the check. It gives the
/// relations, the place of the first product with the mask of the key, and each relation's value less what opened. If
/// the points are the values at 0 with all masks left at 0, the last are the masks.
fn factors(
    record: &Record,
    [plain, kept]: [&[Fp]; 2],
    slots: &[Fp],
    opened: &[Vec<Fp>],
    at_zero: bool,
) -> (Relations, usize, Vec<Vec<Fp>>) {
    let (mut work, mut masks, live) = (Work::default(), Vec::new(), audit(record).live);
    (work.plain, work.next) = (Secret::new(plain.to_vec()), SIGNS);
    let mut land = |work: &mut Work| {
        let (values, back) = (work.relations.waiting(), &opened[masks.len()]);
        masks.push(minus(&values, back));
        work.relations.land(if at_zero { &values } else { back }).to_vec()
    };
    for &a in &plain[..SIGNS] {
        work.relations.product(a, a);
        work.relations.close(Fp::ZERO, Fp::ZERO);
    }
    land(&mut work);
    let signs = Vec::from_iter(Fp::inverse_roots(&opened[0]).iter().zip(plain).map(|(&root, &a)| a * root));
    let (left, counted) = (half_sum(&signs, &V), bits(&signs[14 * BLOCK..21 * BLOCK]));
    for g in 0..BLOCK {
        work.times(left[g], (0..7).fold(Fp::ZERO, |sum, i| sum + counted[BLOCK * i + g]));
    }
    let mut coins = Coins::new(bits(&signs[COINS..]));
    coins.open(0, &mut work);
    let mut first = SIGNS + BLOCK + STEPS[0] * ATTEMPTS;
    for step in 0..6 {
        let out = land(&mut work);
        let lead = out.len() - STEPS[step] * ATTEMPTS;
        coins.land(step, &out[lead..]);
        if step == 0 {
            let mut mixed = Vec::from_iter(half_sum(&signs, &M).iter().zip(&out).map(|(&a, &b)| a + b));
            on_blocks(&mut mixed);
            for g in 0..BLOCK {
                work.relations.product(signs[21 * BLOCK + g], mixed[g]);
                work.relations.close(Fp::ZERO, kept[COORDINATES * live[g / COORDINATES] + g % COORDINATES]);
            }
            first += BLOCK + STEPS[1] * ATTEMPTS;
        } else if step == 1 {
            let mut nonces = out[..lead].to_vec();
            forward_each(&mut nonces);
            for n in 0..N * ATTEMPTS {
                let nonce = &nonces[COORDINATES * (n / N)..][..COORDINATES];
                correlation(&mut work.relations, &record.session.task.params, nonce, slots, n % N);
                work.relations.close(Fp::ZERO, Fp::ZERO);
            }
        }
        if step < 5 {
            coins.open(step + 1, &mut work);
        }
    }
    (0..2 * ATTEMPTS * (1 + TIED)).for_each(|_| work.relations.close(Fp::ZERO, Fp::ZERO));
    land(&mut work);
    (work.relations, first, masks)
}

/// All sums of these seven values under signs, where bit i of the place is set for the sign -1.
fn signed_sums(start: Fp, values: &[Fp]) -> Vec<Fp> {
    let mut sums = vec![values.iter().fold(start, |sum, &x| sum + x)];
    for &x in values {
        sums.extend(Vec::from_iter(sums.iter().map(|&sum| sum - x - x)));
    }
    sums
}

/// The patterns of 21 signs of one coordinate that explain the change d, by meeting in the middle. The party's point of
/// sign i is l0 times the sign plus c[i], and the lie scaled it by scale[i].
fn decode(d: Fp, l0: Fp, c: &[Fp], scale: &[Fp]) -> Vec<usize> {
    let mut found = Vec::new();
    let part = |by: &dyn Fn(usize) -> Fp| {
        let fixed = (14..21).fold(Fp::ZERO, |sum, i| sum + HALF * (Fp::ONE + by(i) * c[i]));
        signed_sums(fixed, &Vec::from_iter((14..21).map(|i| HALF * by(i) * l0)))
    };
    let (old, new) = (part(&|_| Fp::ONE), part(&|i| scale[i]));
    for p in 0..128 {
        let factor =
            Vec::from_iter((0..14).map(|i| HALF * Fp::from_i64(V[i]) * (scale[i] * new[p] - old[p])));
        let rest = (0..14).fold(d, |rest, i| rest - factor[i] * c[i]);
        let steps = Vec::from_iter(factor.iter().map(|&x| x * l0));
        let mut low = Vec::from_iter(signed_sums(Fp::ZERO, &steps[..7]).iter().map(|x| x.value()).zip(0..));
        low.sort_unstable();
        for (high, sum) in signed_sums(Fp::ZERO, &steps[7..]).into_iter().enumerate() {
            if let Ok(at) = low.binary_search_by_key(&(rest - sum).value(), |x| x.0) {
                found.push(low[at].1 | high << 7 | p << 14);
            }
        }
    }
    found
}

/// X or Y of the second fold at some points, by these rows of Lagrange weights.
fn at_points(rows: &[Vec<Fp>], x: &[K]) -> Vec<K> {
    rows.iter().map(|row| row.iter().zip(x).fold(K::ZERO, |sum, (&w, &x)| sum + x.scale(w))).collect()
}

/// What the play found, in words, and its guess of the party's share of s1.
pub fn rescaled_signs(
    w: &World,
    record: &Record,
    curious: &Process,
    running: Running,
) -> (String, Option<Vec<Fp>>) {
    let told =
        |r: usize| read_values::<Fp>(&record.rounds[r - 1].reply.common[..record.rounds[r - 1].common_at(1)]);
    let (old, [plain, kept], dealer) =
        (Vec::from_iter((3..11).map(told)), own_points(record, curious), weight(record, 0));
    let [l0, lc] = lagrange(&numbers::<Fp>(&[0, 2]), Fp::ONE)[..] else { unreachable!() };
    let mut stream = g("scales", &[]);
    let by = Vec::from_iter((0..SIGNS).map(|n| if fine(n) { Fp::ONE } else { stream.value() }));
    let mut new = old.clone();
    new[0].iter_mut().zip(&by).for_each(|(square, &k)| *square = *square * (k * k).inv());
    (0..4).for_each(|i| new[2][(COORDINATES + N) * i] = new[2][(COORDINATES + N) * i] + Fp::ONE);

    // The one replay, and the change of each message.
    let (Some(mut branch), mut change) = (Branch::starts(w, record, running), vec![vec![]; 15]) else {
        unreachable!()
    };
    for r in 1..14 {
        let step = branch.step(record, |reply| match r {
            3 => put(&mut reply.common, 0, &new[0]),
            5 => shift(record, &[0, 1, 2, 3], reply),
            _ => {}
        });
        if let Err((_, abort)) = step {
            return (format!("the party stops at reply {r} ({abort:?})"), None);
        }
        let Some(read) = branch.read(record, 0) else {
            return (format!("the answer to reply {r} does not open"), None);
        };
        let count = if [3, 4, 5, 13].contains(&r) { record.rounds[r].fields[0].entry[0][0].len() } else { 0 };
        let moved =
            minus(&read_values::<Fp>(&read[..count]), &read_values(&record.rounds[r].sent[0][..count]));
        change[r + 1] = moved.into_iter().map(|x| x * dealer.inv()).collect();
    }

    // Round 4 gives 21 signs of each coordinate and two bits of the coins for each product, and round 5 the last sign.
    let (roots, moved) = (Fp::inverse_roots(&old[0]), Fp::inverse_roots(&new[0]));
    let scale = Vec::from_iter((0..SIGNS).map(|n| moved[n] * roots[n] * old[0][n]));
    let c = Vec::from_iter((0..SIGNS).map(|n| lc * plain[n] * roots[n]));
    let column = |x: &[Fp], g: usize| Vec::from_iter((0..21).map(|i| x[BLOCK * i + g]));
    let one = |g: usize| decode(change[4][g], l0, &column(&c, g), &column(&scale, g));
    let found = each(0..4, |t| Vec::from_iter((BLOCK / 4 * t..BLOCK / 4 * (t + 1)).map(one))).concat();
    let (single, mut signs) = (found.iter().filter(|x| x.len() == 1).count(), vec![Fp::ZERO; SIGNS]);
    if single < BLOCK {
        return (format!("{single} of {BLOCK} coordinates decode"), None);
    }
    let sign = |minus: bool| if minus { -Fp::ONE } else { Fp::ONE };
    (0..21 * BLOCK).for_each(|n| signs[n] = sign(found[n % BLOCK][0] >> (n / BLOCK) & 1 == 1));
    let paired = Vec::from_iter((COINS..SIGNS).filter(|&n| !fine(n)));
    for (pair, &d) in paired.chunks(2).zip(&change[4][BLOCK..]) {
        let bit = |n: usize, s: Fp, k: Fp| HALF * (Fp::ONE + k * (l0 * s + c[n]));
        let ([a, b], both) = ([pair[0], pair[1]], (0..4).map(|p| [sign(p & 1 == 1), sign(p & 2 == 2)]));
        let fits = |&[s, t]: &[Fp; 2]| {
            bit(a, s, scale[a]) * bit(b, t, scale[b]) - bit(a, s, Fp::ONE) * bit(b, t, Fp::ONE) == d
        };
        [signs[a], signs[b]] = both.into_iter().find(fits).unwrap();
    }
    let sources = |signs: &[Fp]| {
        let mut at_zero = vec![Fp::ZERO; plain.len()];
        (0..SIGNS).for_each(|n| at_zero[n] = signs[n] * roots[n] * old[0][n]);
        at_zero
    };
    let (no_kept, no_slots) = (vec![Fp::ZERO; kept.len()], vec![Fp::ZERO; COORDINATES]);
    let products = factors(record, [&sources(&signs), &no_kept], &no_slots, &old, true).2.remove(1);
    let mixed = |by: &dyn Fn(usize) -> Fp| {
        let points = Vec::from_iter((0..14 * BLOCK).map(|n| by(n) * (l0 * signs[n] + c[n])));
        let more = |g: usize| l0 * products[g] + lc * plain[SIGNS + g] + old[1][g];
        let mut sum = Vec::from_iter(half_sum(&points, &M).iter().enumerate().map(|(g, &x)| x + more(g)));
        on_blocks(&mut sum);
        sum
    };
    let (before, after) = (mixed(&|_| Fp::ONE), mixed(&|n| scale[n]));
    for (g, n) in (21 * BLOCK..COINS).enumerate() {
        signs[n] = (change[5][g] * (scale[n] * after[g] - before[g]).inv() - c[n]) * l0.inv();
    }
    let last = signs[21 * BLOCK..COINS].iter().filter(|&&s| s * s == Fp::ONE).count();

    // The party's points of all sources and masks follow, but for the fine noise and the mask of the key.
    let (mut at_zero, mut held) = (sources(&signs), no_kept.clone());
    let (found, live) = (factors(record, [&at_zero, &no_kept], &no_slots, &old, true).2, audit(record).live);
    let working =
        [&found[1], &found[2][BLOCK..], &found[3][N * ATTEMPTS..], &found[4], &found[5], &found[6]].concat();
    at_zero[SIGNS..SIGNS + working.len()].copy_from_slice(&working);
    let mut points = Vec::from_iter(at_zero.iter().zip(&plain).map(|(&x, &y)| l0 * x + lc * y));
    (0..SIGNS).filter(|&n| fine(n)).for_each(|n| points[n] = Fp::ZERO);
    for g in 0..BLOCK {
        let at = COORDINATES * live[g / COORDINATES] + g % COORDINATES;
        held[at] = l0 * found[2][g] + lc * kept[at];
    }
    let mut mask = masks(record, &change[6], &[0, 1, 2, 3], Fp::ONE);
    let mut slots = [mask.clone(), vec![Fp::ZERO; 7 * N]].concat();
    forward_each(&mut slots);

    // Under the old coins the change of round 14 is linear in what is left.
    let coin = |r: usize| {
        let (round, size) = (&record.rounds[r - 1], record.rounds[r - 1].reply.common.len() / 3);
        let rows = (0..3).flat_map(|i| values::<Fp>(&round.reply.common, size * i, 8));
        K::at(&Fit::at_zero(&[1, 2, 3], 1).open(&Vec::from_iter(rows)).unwrap(), 0)
    };
    let ([k1, k2], r0, r1) = (pieces(PRODUCTS), coin(11), coin(13));
    let nodes = Vec::from_iter((0..=k2 as i64).map(Fp::from_i64));
    // The last 300 of the points give more equations than unknowns.
    let from = 2 * k2 - 299;
    let rows = Vec::from_iter((from..=2 * k2).map(|e| lagrange(&nodes, Fp::from_i64(e as i64))));
    let folded = |opened: &[Vec<Fp>]| {
        let (relations, first, _) = factors(record, [&points, &held], &slots, opened, false);
        let claim: Claim = relations.join(r0, r0);
        (first_fold([k1, k2], r1, &claim, [K::ZERO; 2]).map(|x| at_points(&rows, &x)), first)
    };
    let (([x, y], first), ([new_x, new_y], _), piece) = (folded(&old), folded(&new), first_weights(k1, r1));
    let unit = |u: usize| K::at(&Vec::from_iter((0..8).map(|c| Fp::from_i64((c == u).into()))), 0);
    // An unknown enters X and Y at some entries of the second fold, each with a weight.
    let mut unknowns: Vec<[Vec<(usize, K)>; 2]> = Vec::new();
    let entry = |place: usize, times: K| (place % k2 + 1, piece[place / k2] * times);
    for slot in 4 * N..COORDINATES {
        let place = |a: usize| first + 11 * (N * a + N - 1 - slot % N) + slot / N;
        unknowns.push([vec![], (0..ATTEMPTS).map(|a| entry(place(a), K::ONE)).collect()]);
    }
    for n in (0..SIGNS).filter(|&n| fine(n)) {
        unknowns.push([vec![entry(n, r0.pow(n as u64 + 1))], vec![entry(n, K::ONE)]]);
    }
    (0..8).for_each(|u| unknowns.extend([[vec![(0, unit(u))], vec![]], [vec![], vec![(0, unit(u))]]]));
    let equations = |e: usize| {
        let (dx, dy) = (new_x[e] - x[e], new_y[e] - y[e]);
        let sum = |at: &[(usize, K)]| at.iter().fold(K::ZERO, |sum, &(i, w)| sum + w.scale(rows[e][i]));
        let mut row = Vec::from_iter(unknowns.iter().map(|[in_x, in_y]| dy * sum(in_x) + dx * sum(in_y)));
        row.push(K::at(&change[14], from + e - 1) - (new_x[e] * new_y[e] - x[e] * y[e]));
        (0..8).map(move |c| Vec::from_iter(row.iter().map(|v| v.0[c])))
    };
    let (all, (rank, solved)) = (8 * (2 * k2 - 1), solve((0..rows.len()).flat_map(equations).collect()));
    let words = format!(
        "{single} of {BLOCK} coordinates decode, {last} last signs, {} of {all} equations, rank {rank} of {}",
        8 * rows.len(),
        unknowns.len()
    );
    let Some(solved) = solved else { return (words, None) };
    let mut fifth = solved[..N].to_vec();
    ntt::inverse(&mut fifth);
    mask.extend(fifth);
    (words, Some(record.loaded(0).iter().zip(mask).map(|(&a, b)| a + b).collect()))
}
