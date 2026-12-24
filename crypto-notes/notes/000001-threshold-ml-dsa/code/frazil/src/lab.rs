//! A dealer for tests, which also gives the key in the clear.
use crate::items::Order;
use crate::key::CAPS;
use crate::key::Group;
use crate::key::Share;
use crate::profile::{BOTH, GAMMA, Profile};
use mldsa::Set::MlDsa65;
use mldsa::{Q, ring};
use seed_engine::keys::Keys;
use seed_engine::{gr, hash, large, lifts};

/// The first 128 coefficients of Gamma.
pub fn gamma(s: &[i32]) -> [i64; GAMMA] {
    core::array::from_fn(|i| {
        let one = |v: &[i32]| {
            (0..256).map(|b| (v[b] * v[(b + i) % 256]) as i64 * if b + i < 256 { 1 } else { -1 }).sum::<i64>()
        };
        s.chunks(256).enumerate().map(|(l, v)| if l < 5 { one(v) } else { 12 * one(v) }).sum::<i64>()
    })
}

/// Whether a key meets the key test.
pub fn meets(s: &[i32]) -> bool {
    let g = gamma(s);
    g[0] as u64 <= CAPS[0] && g[1..].iter().map(|x| x * x).sum::<i64>() as u64 <= CAPS[1]
}

/// The points of mu over the lanes that these keys give for attempt y of a batch.
pub fn packed(p: &Profile, keys: &Keys, rid: &hash::Digest, y: usize) -> Vec<u32> {
    let order = Order { attempts: y + 1, kits: 0, coins: 0, short: true, turn: 0 };
    core::mem::take(&mut crate::draw::batch(keys, p, &order, rid, 0).attempts[y].packed)
}

/// Shares for the holders of these keys, and the 2,816 coefficients of the key.
pub fn deal(p: &Profile, keys: &[Keys], seed: &[u8; 64]) -> (Vec<Share>, Vec<i32>) {
    deal_at(p, keys, seed, p.f)
}

/// The same, with the points of s_1 modulo q at this degree.
pub fn deal_at(p: &Profile, keys: &[Keys], seed: &[u8; 64], degree: usize) -> (Vec<Share>, Vec<i32>) {
    let (mut x, e) = (hash::oracle("frazil/lab", &[seed]), p.small());
    let (mut s1, mut s2, mut bytes) = ([[0; 256]; 5], [[0; 256]; 6], [0; 64]);
    let s = loop {
        x.squeeze(&mut bytes);
        assert!(mldsa::sample::expand_s(MlDsa65, &bytes, &mut s1, &mut s2));
        let s: Vec<i32> = s1.iter().chain(&s2).flatten().map(|&v| ring::centre(v)).collect();
        if meets(&s) {
            break s;
        }
    };
    let (mut rho, mut t) = ([0; 32], [[0; 256]; 6]);
    x.squeeze(&mut rho);
    x.squeeze(&mut bytes);
    ct::open_slice(&rho);
    mldsa::sample::expand_a(MlDsa65, &rho).times(&s1, &mut t);
    (0..6).for_each(|i| ring::add_assign(&mut t[i], &s2[i]));
    ct::open_slice(&t);
    let group = Group::new(p, [&keys[0].terms.holders, &keys[0].name, &ct::open(bytes)], &rho, &t).unwrap();
    let mut out: Vec<_> = keys.iter().map(|_| (Vec::new(), Vec::new(), vec![0; GAMMA])).collect();
    for lane in 0..p.stored_lanes() {
        let (mut points, mut next) = (vec![vec![0; 1280]; p.n], vec![0; 1280]);
        for d in 0..=degree {
            hash::residues(&mut x, &mut next);
            for (j, i) in (0..p.n).flat_map(|j| (0..1280).map(move |i| (j, i))) {
                let c = if d < degree { next[i] } else { s1[i / 256][i % 256] };
                points[j][i] =
                    ring::add(ring::mul(points[j][i], (j + lane + 2 - p.fixed() as usize) as u32 % Q), c);
            }
        }
        points.into_iter().zip(&mut out).for_each(|(v, o)| o.0.push(v));
    }
    for slot in 0..p.slots {
        let mut points = vec![vec![0u64; e.m * BOTH]; p.n];
        for d in 0..=p.f {
            let mut next: Vec<u64> = (0..e.m * BOTH).map(|_| large::draw(&mut x)).collect();
            if d == p.f {
                (0..next.len()).for_each(|i| next[i] = if i < BOTH { s[i] as u64 } else { 0 });
            }
            for j in 0..p.n {
                let (mut sum, at) = (next.clone(), gr::sub(&gr::lift(j as u8 + 1), &gr::lift(p.slot(slot))));
                gr::add_scaled(e, &mut sum, &points[j], &at, p.held());
                lifts::cut(&mut sum, p.held());
                points[j] = sum;
            }
        }
        points.into_iter().zip(&mut out).for_each(|(v, o)| o.1.push(v));
    }
    let g = gamma(&s);
    for (d, i) in (0..=p.f).flat_map(|d| (0..GAMMA).map(move |i| (d, i))) {
        let value = large::mul(p.factor(), (g[i] + large::P as i64) as u64 % large::P);
        let c = if d < p.f { large::draw(&mut x) } else { value };
        (0..p.n).for_each(|j| out[j].2[i] = large::add(large::mul(out[j].2[i], j as u64 + 1), c));
    }
    (out.into_iter().zip(keys).map(|(v, k)| Share::new(group.clone(), k, v, &[k.me as u8; 32])).collect(), s)
}
