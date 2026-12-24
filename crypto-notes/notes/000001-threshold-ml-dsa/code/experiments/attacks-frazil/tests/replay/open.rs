//! On one slot Open of the check opens again in a batch of one nonce, each time after another false e_u. Open shows X,
//! a sum of the left factors of all products under public weights and one mask (section 5 of specs/seed-engine.md).
use super::*;
use seed_engine::k::K;
use seed_engine::lab::Lam;
use seed_engine::program::Ring;

/// An element of the check ring, cut to 16 bits. Lifted bits enter at the six lowest powers of two.
type Big = [u16; 256];

fn times(a: &Big, b: &Big) -> Big {
    let mut w = [0u16; 512];
    for i in (0..256).filter(|&i| a[i] != 0) {
        let row: &mut Big = w[i..].first_chunk_mut().unwrap();
        *row = plus(row, b, a[i] as i64);
    }
    for i in (256..512).rev() {
        [0, 2, 5, 10].iter().for_each(|s| w[i - 256 + s] = w[i - 256 + s].wrapping_sub(w[i]));
    }
    w[..256].try_into().unwrap()
}

/// a + k b.
fn plus(a: &Big, b: &Big, k: i64) -> Big {
    let mut out = *a;
    for i in 0..256 {
        out[i] = out[i].wrapping_add(b[i].wrapping_mul(k as u16));
    }
    out
}

/// a modulo 2.
fn low(a: &Big) -> K {
    K::decode(&a.chunks(8).map(|c| c.iter().rev().fold(0, |s, x| s << 1 | (x & 1) as u8)).collect::<Vec<_>>())
}

/// x a.
fn up(a: &Big) -> Big {
    let mut out = [0u16; 256];
    out[1..].copy_from_slice(&a[..255]);
    [0, 2, 5, 10].iter().for_each(|&s| out[s] = out[s].wrapping_sub(a[255]));
    out
}

/// The element with the bits of m as coefficients.
fn node(m: usize) -> Big {
    core::array::from_fn(|i| (i < 16 && m >> i & 1 == 1) as u16)
}

/// The product of the gaps between at and the nodes under b, but node i.
fn gaps(at: &Big, b: usize, i: usize) -> Big {
    (0..b).filter(|&m| m != i).fold(node(1), |x, m| times(&x, &plus(at, &node(m), -1)))
}

/// One over the gaps between each node under b and the others.
fn denominators(b: usize) -> Vec<Big> {
    let inverse = |a: Big| {
        let low = (0..255).map(|_| &a).fold(node(1), |y, a| times(&times(&y, a), &times(&y, a)));
        (0..4).fold(low, |y, _| times(&y, &plus(&plus(&[0; 256], &node(1), 2), &times(&a, &y), -1)))
    };
    (0..b).map(|i| inverse(gaps(&node(i), b, i))).collect()
}

/// All solutions modulo 2 of rows of bits whose bit n is the right side, or the count of free bits if it is over six.
fn solve_bits(mut rows: Vec<Vec<u64>>, n: usize) -> Result<Vec<Vec<bool>>, usize> {
    let bit = |row: &Vec<u64>, c: usize| row[c / 64] >> (c % 64) & 1 == 1;
    let (mut fixed, mut free) = (Vec::new(), Vec::new());
    for c in 0..n {
        let r = fixed.len();
        let Some(at) = (r..rows.len()).find(|&k| bit(&rows[k], c)) else {
            free.push(c);
            continue;
        };
        rows.swap(r, at);
        let (top, rest) = rows.split_at_mut(r + 1);
        for row in rest.iter_mut().filter(|x| bit(x, c)) {
            row[c / 64..].iter_mut().zip(&top[r][c / 64..]).for_each(|(x, y)| *x ^= y);
        }
        fixed.push(c);
    }
    if rows[fixed.len()..].iter().any(|row| bit(row, n)) {
        return Ok(Vec::new());
    }
    if free.len() > 6 {
        return Err(free.len());
    }
    let one = |pick: u64| {
        let mut found = vec![0u64; n / 64 + 1];
        free.iter().enumerate().for_each(|(i, &c)| found[c / 64] |= (pick >> i & 1) << (c % 64));
        for (r, &c) in fixed.iter().enumerate().rev() {
            let met = rows[r].iter().zip(&found).fold(0, |s, (x, y)| s ^ (x & y)).count_ones() & 1;
            found[c / 64] |= (met as u64 ^ bit(&rows[r], n) as u64) << (c % 64);
        }
        (0..n).map(|c| bit(&found, c)).collect()
    };
    Ok((0..1 << free.len()).map(one).collect())
}

/// What Open sums on one view: the factors of the groups of squares, of their lanes, of the places of the nonce and of
/// the mask, and the sum less all that is known so far. Five lifts on five polynomials and six on six make 61 groups.
#[derive(Clone)]
pub struct Opened {
    groups: Vec<Big>,
    lanes: Vec<Big>,
    places: Vec<Big>,
    mask: Big,
    rest: Big,
}

impl Opened {
    /// From the digest before the round of the weights and the replies from this round on.
    fn new(plan: &Plan, under: &[Vec<Big>], mut g: Digest, replies: &[Vec<u8>], rest: Big) -> Opened {
        let mut coins = |i: usize, skip: usize, count: usize| -> Vec<Big> {
            let mut stream;
            (g, stream) = hash::close(hash::chain(plan.weighed() + i, &g).with(&replies[i]));
            stream.squeeze(&mut vec![0; 32 * skip]);
            (0..count).map(|_| Lam::draw(&mut stream, 17).0.map(|x| x as u16)).collect()
        };
        let (weights, in_k) = (coins(0, plan.rows().0 / 256, 62), plan.levels(Ring::K).0.len());
        let mut near = Vec::new();
        for (i, all) in under.iter().enumerate() {
            let at = coins(i + 1, (i < in_k) as usize, 1)[0];
            near.push((0..all.len()).map(|m| times(&all[m], &gaps(&at, all.len(), m))).collect::<Vec<_>>());
        }
        // Weight 61 is that of e_u. The first level has eight blocks. Each holds up to eight groups, or 2,048 lanes, and up to
        // 353 of the 2,816 places with the mask behind them.
        let (mut lengths, mut left) = (vec![2048 + 353usize], vec![node(1)]);
        near[1..].iter().for_each(|x| lengths.push(lengths.last().unwrap().div_ceil(x.len())));
        for i in (1..near.len()).rev() {
            left =
                (0..lengths[i - 1]).map(|k| times(&near[i][k / lengths[i]], &left[k % lengths[i]])).collect();
        }
        let star: Vec<_> = near[0].iter().map(|x| times(x, &weights[61])).collect();
        let (mut places, turn) = (Vec::new(), node(1 << 10 | 1 << 5 | 1 << 2));
        for l in 0..11 {
            let all: Vec<_> =
                (256 * l..256 * (l + 1)).map(|k| times(&star[k / 353], &left[2048 + k % 353])).collect();
            let mut sum = all.iter().fold([0; 256], |s, x| plus(&up(&s), x, -1));
            for x in &all {
                sum = plus(&up(&sum), &times(&turn, x), -1);
                places.push(sum);
            }
        }
        let groups = (0..61).map(|k| times(&near[0][k / 8], &weights[k])).collect();
        let mask = times(&near[0][7], &left[2048 + 2816 % 353]);
        let lanes = (0..2048).map(|k| (0..k % 256).fold(left[k], |x, _| up(&x))).collect();
        Opened { groups, lanes, places, mask, rest }
    }

    /// Takes values off the sum: one for each lane of a group of squares, and one for each of its places of the nonce.
    fn take(&mut self, (group, place): (usize, usize), values: &[(i64, i64)]) {
        let mut sum = [0; 256];
        for (a, x) in values.iter().enumerate() {
            sum = plus(&sum, &self.lanes[256 * (group % 8) + a], x.0);
            self.rest = plus(&self.rest, &self.places[place + a], -x.1);
        }
        self.rest = plus(&self.rest, &times(&self.groups[group], &sum), -1);
    }

    /// The factors modulo 2 of the bits in the lanes of a group.
    fn factors(&self, (group, place): (usize, usize)) -> impl Iterator<Item = K> {
        let (by, lanes) = (low(&self.groups[group]), &self.lanes[256 * (group % 8)..][..256]);
        lanes.iter().zip(&self.places[place..]).map(move |(x, y)| by.times(&low(x)).plus(&low(y)))
    }
}

/// The true view, and one view for each resumption of the hit members of the panel of Open.
pub fn views(w: &World, x: &Record, roles: Roles, resumptions: usize) -> Vec<Opened> {
    let (p, plan, l) = (w.p, &x.plan, &x.layout.nonces[0]);
    let (_, blocks, open) = plan.levels(Ring::L(17));
    let (open, weighed) = (open.unwrap().1, plan.weighed());
    let (last, panel, powers) = (plan.round(open), senders(plan, open, p.n), Lam::powers(p.small(), 17));
    let under: Vec<_> = blocks.iter().map(|&b| denominators(b)).collect();
    let view = |number: usize, j: usize| {
        let mut replies = x.to(j, last + 1);
        replies[weighed][plan.reply_at(plan.place_of_public(l.shown), j).start] ^= number as u8;
        replies
    };
    let whole = |v: Vec<u64>| Lam(v.try_into().unwrap());
    let term = |message: &[u8], replies: &[Vec<u8>], j| {
        whole(x.unpadded(w, (open, j), (message, replies), roles.cheaters, 17))
    };
    // A cheater takes the recorded reply to Open on each view, and reads its point of X less this reply.
    let ring = plan.rings().iter().position(|r| *r == Ring::L(17)).unwrap();
    let point = |number, c| {
        x.inside(w, c, &view(number, c), |run, keys| {
            run.send(keys).unwrap();
            run.tested_points()[ring].l()[0]
        })
    };
    let old: Vec<_> = members(roles.cheaters).into_iter().map(|c| point(0, c)).collect();
    let (unit, by) = factors(&p, panel, roles);
    let over = Lam::embed(&powers, &gr::inverse(p.small(), &unit), 17);
    let shown = whole(values(&x.replies[last][0][plan.reply_at(open, 0)], 256, 17));
    let before = (0..weighed).fold(x.rid, |g, r| chain(&g, r, &x.replies[r][0]));
    let one = |&number: &usize| {
        let mut sum = Lam::ZERO;
        for j in members(roles.hit & (panel * (number > 0) as Set)) {
            let replies = view(number, j);
            let new = term(&x.resume(w, j, &replies[..last]), &replies, j);
            sum = sum.plus(&new.minus(&term(&x.sent[last][j], &view(0, j), j), 17), 17);
        }
        for (i, c) in members(roles.cheaters * (number > 0) as Set).into_iter().enumerate() {
            let change = point(number, c).minus(&old[i], 17);
            sum = sum.minus(&change.times(&Lam::embed(&powers, &by[i], 17), 17), 17);
        }
        let rest = shown.plus(&sum.times(&over, 17), 17).0.map(|v| v as u16);
        Opened::new(plan, &under, before, &view(number, 0)[weighed..], rest)
    };
    attacks_frazil::each(&(0..=resumptions).collect::<Vec<_>>(), one)
}

/// The places of x_1 and 2 x_2, if the views leave one candidate.
pub fn places(x: &Record, views: &[Opened]) -> Result<Vec<i64>, String> {
    match from_power(x, views.to_vec(), vec![0; 2816], 0) {
        Ok(mut all) if all.len() == 1 => Ok(all.remove(0)),
        Ok(all) => Err(format!("fit {} nonces", all.len())),
        Err(free) => Err(format!("leave {free} bits free at one power of two, where this solver stops")),
    }
}

/// All candidates, from the power of two 2^at up.
fn from_power(
    x: &Record,
    mut views: Vec<Opened>,
    mut found: Vec<i64>,
    at: usize,
) -> Result<Vec<Vec<i64>>, usize> {
    if at == 6 {
        return Ok(vec![found]);
    }
    let (plan, l) = (&x.plan, &x.layout.nonces[0]);
    // For each lane the drawn number and the place under the bit 0, and what the bit 1 adds to them.
    let (mut groups, mut known, mut added) = (Vec::new(), Vec::new(), Vec::new());
    for (a, i) in (0..5).map(|i| (0, i)).chain((0..6).map(|i| (1, i))) {
        // The last lift of part a is the sign. A lift has a power of two, and a weight above this power.
        let (lift, (power, weight)) =
            (&l.lifts[a][i], if i < 4 + a { (a + i, 1) } else { (a, 1 - (16 << a)) });
        if power == at {
            let (count, kept) = (plan.count(lift.drawn), lift.kept.map(|k| x.public(k, 1)));
            for (y, &square) in x.public(lift.square.unwrap(), 17 - at)[..count].iter().enumerate() {
                let (kept, root) =
                    (kept.as_ref().map_or(0, |v| v[y]) as i64, even_root(square, 17 - at) as i64);
                known.push((root << at, (kept * weight) << at));
                added.push(((-1 - 2 * root) << at, (weight * (1 - 2 * kept)) << at));
            }
            groups.extend((0..5 + a).map(|g| (25 * a + (5 + a) * i + g, 1280 * a + 256 * g)));
        }
    }
    let take = |views: &mut [Opened], found: &mut [i64], values: &[(i64, i64)]| {
        for (&g, part) in groups.iter().zip(values.chunks(256)) {
            views.iter_mut().for_each(|v| v.take(g, part));
            part.iter().enumerate().for_each(|(a, x)| found[g.1 + a] += x.1);
        }
    };
    take(&mut views, &mut found, &known);
    let (n, mut rows) = (known.len() + 256, Vec::new());
    for v in &views {
        let (mut bytes, masks) = (Vec::new(), core::iter::successors(Some(v.mask), |x| Some(up(x))));
        let all = groups.iter().flat_map(|&g| v.factors(g)).chain(masks.take(256).map(|x| low(&x)));
        all.chain([low(&v.rest.map(|x| x >> at))]).for_each(|x| x.encode(&mut bytes));
        let word = |i: usize, c: &[u8]| {
            c.chunks(32).rev().fold(0u64, |s, x| s << 1 | (x[i / 8] >> (i % 8) & 1) as u64)
        };
        rows.extend((0..256).map(|i| bytes.chunks(64 * 32).map(|c| word(i, c)).collect()));
    }
    let next = |bits: Vec<bool>| {
        let (mut views, mut found, mut added) = (views.clone(), found.clone(), added.clone());
        added.iter_mut().zip(&bits).filter(|x| !x.1).for_each(|x| *x.0 = (0, 0));
        take(&mut views, &mut found, &added);
        let digit: Big = core::array::from_fn(|a| bits[n - 256 + a] as u16);
        views.iter_mut().for_each(|v| v.rest = plus(&v.rest, &times(&digit, &v.mask), -1 << at));
        from_power(x, views, found, at + 1)
    };
    Ok(solve_bits(rows, n)?.into_iter().map(next).collect::<Result<Vec<_>, _>>()?.concat())
}

/// The judge counts the places that agree with the nonce of the recorded batch.
pub fn right(w: &World, x: &Record, found: &[i64]) -> usize {
    let (wire, after) = (x.layout.nonces[0].x, x.plan.ready(x.layout.nonces[0].x) + 1);
    let point = |j| (j, x.inside(w, j, &x.to(j, after), |run, _| run.wide(wire).to_vec()));
    let nonce = value(&w.p, &(0..=w.p.f).map(point).collect::<Vec<_>>(), 17);
    nonce.iter().zip(found).filter(|(a, b)| (**a ^ **b as u64) & gr::mask(17) == 0).count()
}
