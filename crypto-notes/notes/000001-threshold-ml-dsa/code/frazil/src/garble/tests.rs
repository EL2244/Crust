use super::*;
use crate::items::Order;
use crate::profile::Form;
use crate::{ideal, key, lab};
use seed_engine::keys::{Long, Terms, deal};

/// Points of degree f modulo m with these values at 0.
fn shared(p: &Profile, m: &Modulus, values: &[u64], s: &mut Stream) -> Vec<Vec<u32>> {
    let (mut out, mut next) = (vec![vec![0; values.len()]; p.n], vec![0; values.len()]);
    for d in 0..=p.f {
        m.draw(s, &mut next);
        for (j, i) in (0..p.n).flat_map(|j| (0..values.len()).map(move |i| (j, i))) {
            let c = if d < p.f { next[i] } else { values[i] };
            out[j][i] = m.add(m.mul(out[j][i] as u64, j as u64 + 1), c) as u32;
        }
    }
    out
}

struct World {
    p: Profile,
    shares: Vec<Share>,
    layers: Vec<Zeroizing<Vec<Key>>>,
    made: Vec<Made>,
    bits: Vec<Vec<u8>>,
    sent: Vec<Vec<u8>>,
    own: Vec<Zeroizing<Vec<[Digest; 2]>>>,
    s: Stream,
}

/// An ideal batch, and the messages of all holders.
fn world(t: usize, n: usize, f: usize, count: usize, without: u64) -> World {
    let p = Profile::row(Form::Two, t, n, f).unwrap();
    let keys =
        deal(&Terms { n, f, holders: [0; 64], long: Long::Aes, slots: p.slots }, &[5; 64], &[1; 64]).unwrap();
    let ((shares, key), s) = (lab::deal(&p, &keys, &[2; 64]), hash::oracle("frazil/test", &[]));
    let order = Order { attempts: count, kits: 0, coins: 1, short: false, turn: 1 };
    let (made, clear) = ideal::batch(&shares, &key, order, &[3; 64], &[4; 64]);
    let bits = clear.kits.into_iter().map(|k| k.1).collect();
    let layers: Vec<_> = keys.iter().map(|k| key::layer(k, &shares[0].group.kid)).collect();
    let mut sent = vec![Vec::new(); n];
    let send = |j: usize, out| send(&shares[j], &keys[j], &layers[j], &made[j], &[j as u8; 48], without, out);
    let own = sent.iter_mut().enumerate().map(|(j, out)| send(j, out)).collect();
    World { p, shares, layers, made, bits, sent, own, s }
}

impl World {
    fn left(&self, a: usize) -> Left {
        let at = |j: usize, a: usize| (0..a).map(|i| sent_bytes(&self.p, 1, i, j)).sum::<usize>();
        let parts: Vec<_> = (0..self.p.n).map(|j| self.sent[j][at(j, a)..at(j, a + 1)].to_vec()).collect();
        keep(&self.p, 1, a, &parts).unwrap()
    }

    /// The terms of the signers on dealt points of v.
    fn terms(&mut self, a: usize, signers: Set, v: u64) -> Vec<Vec<u8>> {
        let points = shared(&self.p, &Modulus::new(self.p.modulus()), &[v], &mut self.s);
        let one = |j: usize| {
            let others = members(signers & !(1 << j));
            let pad =
                |l: &usize| (hash::prf(&self.layers[j][*l], "frazil/test", &[&v.to_le_bytes()]), j < *l);
            let (garblers, mut out) = (self.p.garblers(1, a), Vec::new());
            let answer = Answer { signers, garblers, v: points[j][0] as u64 };
            let mut pads: Vec<_> = others.iter().map(pad).collect();
            terms(&self.p, j, (&self.made[j].attempts[a], &self.made[j].steps), &answer, &mut pads, &mut out);
            out
        };
        members(signers).into_iter().map(one).collect()
    }

    /// For b = 0 and 1, the holders whose true key the coordinator reads.
    fn read(&self, a: usize, left: &Left, terms: &[Vec<u8>]) -> Option<[usize; 2]> {
        let keys = open(&self.shares[0].group, (&[4; 64], a), left, terms, 0)?;
        Some([0, 1].map(|b| (0..self.p.n).filter(|&l| keys[b][l] == self.own[l][a][b]).count()))
    }
}

#[test]
fn the_walk_gives_the_keys_of_the_verdict_only() {
    for (t, n, f) in [(3, 4, 1), (5, 5, 2), (7, 10, 3), (13, 19, 6)] {
        let mut w = world(t, n, f, 6, 0);
        let (walk, mut seen) = (Walk::new(&w.p), [false; 2]);
        for i in 0..30 {
            let (a, signers) = (i % 6, w.p.arc(i, t));
            let v = [0, walk.whole.m - 1, i as u64 * 0x9e37_79b9 % walk.whole.m][i.min(2)];
            let (left, mut terms, b) = (w.left(a), w.terms(a, signers, v), w.bits[a][walk.arcs[walk.end(v)]]);
            assert_eq!(w.read(a, &left, &terms), Some([n * (1 - b as usize), n * b as usize]));
            seen[b as usize] = true;
            terms[1][0] ^= 1;
            assert_eq!(w.read(a, &left, &terms), Some([0, 0]));
            terms[1][0] ^= 1;
            assert_eq!(w.read(a, &w.left((a + 1) % 6), &terms), Some([0, 0]));
            terms[0][4 + 32] = 255;
            assert_eq!(w.read(a, &left, &terms), None);
        }
        assert_eq!(seen, [true; 2]);
    }
}

#[test]
fn the_end_of_the_walk_lies_near_the_value() {
    for (t, n, f) in [(3, 4, 1), (13, 19, 6), (17, 25, 8)] {
        let p = Profile::row(Form::Two, t, n, f).unwrap();
        let (walk, level, g) = (Walk::new(&p), p.level as f64 / 2f64.powi(40), p.cells() as f64);
        let (m, last, mut most) = (walk.whole.m as f64, p.last as f64, 0f64);
        for v in (0..walk.whole.m).step_by(997) {
            let d = walk.end(v);
            most = most.max(((d as f64 / last - v as f64 / m + 1.5) % 1.0 - 0.5).abs() * last);
            let gap = (walk.arcs[d] as f64 / g - v as f64 / m - level + 2.25) % 1.0 - 0.25;
            assert!(0.0 <= gap && gap < 1.0 / g + 5.0 / last);
        }
        assert!(1.5 < most && most <= 2.5);
        assert_eq!(walk.rows.iter().filter(|r| r.is_none()).count(), p.cells());
    }
}

#[test]
fn the_bytes_are_those_of_the_proof() {
    let bytes = |t, n, f| {
        let p = Profile::row(Form::Two, t, n, f).unwrap();
        [table_bytes(&p), garbled_bytes(&p) - table_bytes(&p), row_bytes(&p), term_bytes(&p)]
    };
    let tables = 10210;
    assert_eq!(bytes(3, 4, 1), [tables, 192, 2048, 334]);
    assert_eq!(bytes(13, 19, 6), [9122, 1152, 3584, 1159]);
    assert_eq!(bytes(17, 25, 8), [10574, 1536, 4608, 1489]);
    let w = world(3, 4, 1, 2, 0);
    assert!(keep(&w.p, 1, 0, &w.sent).is_err());
    let mut parts: Vec<_> = (0..4).map(|j| w.sent[j][..sent_bytes(&w.p, 1, 0, j)].to_vec()).collect();
    assert!(keep(&w.p, 1, 0, &parts).is_ok() && keep(&w.p, 1, 0, &parts[..3]).is_err());
    parts.push(Vec::new());
    assert!(keep(&w.p, 1, 0, &parts).is_err());
    assert_eq!(w.left(1).bytes(), 2 * (tables + 192) + 2048);
}

#[test]
fn rows_show_seeds_only_if_a_cover_is_left_out() {
    for without in [0, rule::COVERS] {
        let w = world(3, 4, 1, 1, without);
        let (left, name) = (w.left(0), Name { kid: w.shares[0].group.kid, batch: [4; 64], index: 0 });
        let read =
            |j: usize, b| keys_of(&w.p, &name, &left, &left.rows[64 * j..][..64], b)[0] == w.own[0][0][b];
        assert!((0..32).all(|j| read(j, w.bits[0][j] as usize) == (without != 0)));
    }
}

#[test]
fn a_fault_at_any_place_is_refused() {
    let mut w = world(5, 7, 2, 1, 0);
    let (walk, left, v) = (Walk::new(&w.p), w.left(0), 95_041_566);
    let terms = w.terms(0, 0b11111, v);
    assert!(w.read(0, &left, &terms).is_some() && keep(&w.p, 1, 0, &w.sent).is_ok());
    for j in 0..7 {
        let mut parts = w.sent.clone();
        parts[j].push(0);
        assert!(keep(&w.p, 1, 0, &parts).is_err());
    }
    for (j, at) in (0..5).flat_map(|j| (0..17).map(move |at| (j, at))) {
        let mut bad = terms.clone();
        match at {
            16 => bad[j].push(0),
            _ => bad[j][3 + PACKED * at] = 255,
        }
        assert_eq!(w.read(0, &left, &bad), None);
    }
    for (g, t) in (0..3).flat_map(|g| (0..5).map(move |t| (g, t))) {
        let mut bad = w.left(0);
        bad.garbled[g][walk.row(t, (v % walk.primes[t].0.m) as usize) + 32] = 255;
        assert_eq!(w.read(0, &bad, &terms), None);
    }
}
