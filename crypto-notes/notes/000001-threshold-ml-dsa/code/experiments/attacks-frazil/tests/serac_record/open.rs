//! With no slots Open of the check opens again in a batch of one nonce, each time after another false e_u.
use super::common::{World, copies};
use super::{Messages, Record};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::lab::Lam;
use seed_engine::program::{Plan, Public, Ring, members};
use seed_engine::{Set, wire};
use serac::nonces;
use serac::order::Order;
use serac::view::Limits;

/// An element of the check ring, cut to 16 bits. Lifted bits enter at the five lowest powers of two.
type Big = [u16; 256];

/// a + k b.
fn plus(a: &Big, b: &Big, k: i64) -> Big {
    core::array::from_fn(|i| a[i].wrapping_add(b[i].wrapping_mul(k as u16)))
}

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

fn inverse(a: Big) -> Big {
    let low = (0..255).map(|_| &a).fold(node(1), |y, a| times(&times(&y, a), &times(&y, a)));
    (0..4).fold(low, |y, _| times(&y, &plus(&plus(&[0; 256], &node(1), 2), &times(&a, &y), -1)))
}

/// The one solution modulo 2 of rows of bits whose bit n is the right side.
fn solve_bits(mut rows: Vec<Vec<u64>>, n: usize) -> Result<Vec<bool>, &'static str> {
    let bit = |row: &Vec<u64>, c: usize| row[c / 64] >> (c % 64) & 1 == 1;
    for c in 0..n {
        let at = (c..rows.len()).find(|&r| bit(&rows[r], c)).ok_or("too few equations")?;
        rows.swap(c, at);
        let (top, rest) = rows.split_at_mut(c + 1);
        for row in rest.iter_mut().filter(|x| bit(x, c)) {
            row[c / 64..].iter_mut().zip(&top[c][c / 64..]).for_each(|(x, y)| *x ^= y);
        }
    }
    if rows[n..].iter().any(|row| bit(row, n)) {
        return Err("no solution");
    }
    let mut found = vec![0u64; n / 64 + 1];
    for c in (0..n).rev() {
        let met = rows[c].iter().zip(&found).fold(0, |s, (x, y)| s ^ (x & y)).count_ones() & 1;
        found[c / 64] |= (met as u64 ^ bit(&rows[c], n) as u64) << (c % 64);
    }
    Ok((0..n).map(|c| bit(&found, c)).collect())
}

pub fn even_root(y: u64, bits: usize) -> u64 {
    (1..bits).fold(0u64, |x, b| x | (x.wrapping_mul(x).wrapping_add(x) ^ y) & 1 << b)
}

/// What Open sums on one view: the factors of the 30 groups of squares, of their lanes, of the places of the nonce and of
/// the mask, and the sum less all that is known so far.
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
        let (weights, in_k) = (coins(0, plan.rows().0 / 256, 31), plan.levels(Ring::K).0.len());
        let mut near = Vec::new();
        for (i, all) in under.iter().enumerate() {
            let at = coins(i + 1, (i < in_k) as usize, 1)[0];
            near.push((0..all.len()).map(|m| times(&all[m], &gaps(&at, all.len(), m))).collect::<Vec<_>>());
        }
        // The first level, on eight blocks, leaves four groups of 256 lanes and 161 whole entries.
        let (mut lengths, mut left) = (vec![1024 + 161usize], vec![node(1)]);
        near[1..].iter().for_each(|x| lengths.push(lengths.last().unwrap().div_ceil(x.len())));
        for i in (1..near.len()).rev() {
            left =
                (0..lengths[i - 1]).map(|k| times(&near[i][k / lengths[i]], &left[k % lengths[i]])).collect();
        }
        let star: Vec<_> = near[0].iter().map(|x| times(x, &weights[30])).collect();
        let (mut places, turn) = (Vec::new(), node(1 << 10 | 1 << 5 | 1 << 2));
        for l in 0..5 {
            let all: Vec<_> =
                (256 * l..256 * (l + 1)).map(|k| times(&star[k / 161], &left[1024 + k % 161])).collect();
            let mut sum = all.iter().fold([0; 256], |s, x| plus(&up(&s), x, -1));
            for x in &all {
                sum = plus(&up(&sum), &times(&turn, x), -1);
                places.push(sum);
            }
        }
        let groups = (0..30).map(|k| times(&near[0][k / 4], &weights[k])).collect();
        let mask = times(&near[0][7], &left[1024 + 1280 % 161]);
        let lanes = (0..1024).map(|k| (0..k % 256).fold(left[k], |x, _| up(&x))).collect();
        Opened { groups, lanes, places, mask, rest }
    }

    /// Takes values off the sum: one for each lane of a group of squares, and one for each of its places of the nonce.
    fn take(&mut self, group: usize, values: &[(i64, i64)]) {
        let mut sum = [0; 256];
        for (a, x) in values.iter().enumerate() {
            sum = plus(&sum, &self.lanes[256 * (group % 4) + a], x.0);
            self.rest = plus(&self.rest, &self.places[256 * (group % 5) + a], -x.1);
        }
        self.rest = plus(&self.rest, &times(&self.groups[group], &sum), -1);
    }

    /// The factors modulo 2 of the bits in the lanes of a group.
    fn factors(&self, group: usize) -> impl Iterator<Item = K> {
        let (by, lanes) = (low(&self.groups[group]), &self.lanes[256 * (group % 4)..][..256]);
        lanes.iter().zip(&self.places[256 * (group % 5)..]).map(move |(x, y)| by.times(&low(x)).plus(&low(y)))
    }
}

fn layout(w: &World, x: &Record) -> (nonces::Layout, Plan) {
    let p = w.parties[0].group().profile;
    let signers = Order::decode(&p, &x.request.body).unwrap().signers;
    nonces::Layout::new(&Limits::new(&p), &w.terms, signers, x.request.preparers, 1).unwrap()
}

/// A new process of holder j on its old bytes and these replies. It gives its next message.
pub fn resume(w: &World, x: &Record, j: usize, replies: &[Vec<u8>]) -> Vec<u8> {
    let mut y = copies::copy(w, j);
    y.salt(&w.seeds.get("salt", j, x.number), &[]).unwrap();
    let first = y.join(&[0; 48], &x.request.encode()).unwrap();
    replies.iter().fold(first, |_, reply| y.step(reply).unwrap())
}

/// What the panel of Open sums on the true view and on each resumption. The members of again, cheaters or copies, run on
/// each view. For other members of the panel the recorded message stands in.
pub fn views(w: &World, x: &Record, again: Set, resumptions: usize) -> Vec<Opened> {
    let (l, plan) = layout(w, x);
    let (_, blocks, open) = plan.levels(Ring::L(17));
    let (open, weighed) = (open.unwrap().1, plan.weighed());
    let last = plan.round(open);
    let under: Vec<Vec<_>> =
        blocks.iter().map(|&b| (0..b).map(|i| inverse(gaps(&node(i), b, i))).collect()).collect();
    let chain = |g, r: usize| hash::close(hash::chain(r, &g).with(&x.replies[r][0])).0;
    let before = (1..weighed).fold(x.request.name(&[]), chain);
    let one = |number: usize| {
        let view = |j: usize| {
            let mut replies: Messages = x.replies[..last].iter().map(|r| r[j].clone()).collect();
            replies[weighed][plan.reply_at(plan.place_of_public(l.slots[0].shown), j).start] ^= number as u8;
            replies
        };
        let mut sum = vec![0; 256];
        for j in members((1 << (w.terms.f + 1)) - 1) {
            let runs = again >> j & 1 == 1 && number > 0;
            let sent = if runs { resume(w, x, j, &view(j)) } else { x.sent[last][j].clone() };
            wire::add_wide(&mut sum, &sent[plan.sent_at(open, j)], 17, true);
        }
        (view(0), core::array::from_fn(|i| sum[i] as u16))
    };
    let read = |x: &(Messages, Big)| Opened::new(&plan, &under, before, &x.0[weighed..], x.1);
    attacks_frazil::each(&(0..=resumptions).map(one).collect::<Vec<_>>(), read)
}

/// The places of the nonce, from the lowest power of two up.
pub fn places(w: &World, x: &Record, views: &[Opened]) -> Result<Vec<i64>, &'static str> {
    let ((l, plan), mut views, mut found) = (layout(w, x), views.to_vec(), vec![0i64; 1280]);
    let public = |y: Public, bits: usize| {
        let (at, mut out) = (plan.place_of_public(y), vec![0; 1280]);
        wire::add_wide(&mut out, &x.replies[plan.round(at)][0][plan.reply_at(at, 0)], bits, true);
        out
    };
    for at in 0..5 {
        // For each lane the drawn number and the place under the bit 0, and what the bit 1 adds. Lift 5 is the sign.
        let (mut groups, mut known, mut added) = (Vec::new(), Vec::new(), Vec::new());
        for i in (0..6).filter(|i| i % 5 == at) {
            let (weight, kept) =
                if i < 5 { (1, public(l.slots[0].kept[i], 1)) } else { (-31, vec![0; 1280]) };
            for (square, kept) in public(l.slots[0].lifted[i].1, 17 - at).into_iter().zip(kept) {
                let (kept, root) = (kept as i64 & 1, even_root(square, 17 - at) as i64);
                known.push((root << at, (kept * weight) << at));
                added.push(((-1 - 2 * root) << at, (weight * (1 - 2 * kept)) << at));
            }
            groups.extend(5 * i..5 * i + 5);
        }
        let mut take = |views: &mut [Opened], values: &[(i64, i64)]| {
            for (&g, part) in groups.iter().zip(values.chunks(256)) {
                views.iter_mut().for_each(|v| v.take(g, part));
                part.iter().enumerate().for_each(|(a, x)| found[256 * (g % 5) + a] += x.1);
            }
        };
        take(&mut views, &known);
        let (n, mut rows) = (known.len() + 256, Vec::new());
        for v in &views {
            let (mut bytes, masks) = (Vec::new(), core::iter::successors(Some(v.mask), |x| Some(up(x))));
            let all = groups.iter().flat_map(|&g| v.factors(g)).chain(masks.take(256).map(|x| low(&x)));
            all.chain([low(&v.rest.map(|x| x >> at))]).for_each(|x| x.encode(&mut bytes));
            let word = |i: usize, c: &[u8]| {
                c.chunks(32).rev().fold(0u64, |s, x| s << 1 | (x[i / 8] >> (i % 8) & 1) as u64)
            };
            rows.extend((0..256).map(|i| bytes.chunks(2048).map(|c| word(i, c)).collect()));
        }
        let bits = solve_bits(rows, n)?;
        added.iter_mut().zip(&bits).filter(|x| !x.1).for_each(|x| *x.0 = (0, 0));
        take(&mut views, &added);
        let digit: Big = core::array::from_fn(|a| bits[n - 256 + a] as u16);
        views.iter_mut().for_each(|v| v.rest = plus(&v.rest, &times(&digit, &v.mask), -1 << at));
    }
    Ok(found)
}
