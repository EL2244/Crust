//! The compact encoding: a proof without the siblings that other paths compute and the words that an equation
//! determines, padded with zeros to a fixed length. The decoder runs inside the verifier's reader, since the
//! challenges tell it where each word goes.
use crate::cx::Cx;
use crate::field::*;
use crate::hash::*;
use crate::node::{Asking, Claim, Frames, Object, Oracle};
use crate::pcs::{columns, message, tensor};
use crate::prove::multipliers;
use crate::shape::{Draw, Shape};
use crate::simd::{transpose16, V};
use crate::verify::{verify_from, Given, Hints, Reader};
use std::borrow::Cow;
use std::collections::HashMap;
use std::ops::Range;

/// The words of a column that are left out, and how to find them: from the points and the columns, with zeros in
/// those places. The result is None if the equations do not determine them, and otherwise any further words that follow.
pub type Solve<'a> = (Range<usize>, &'a dyn Fn(&[u64], &mut [Vec<u64>]) -> Option<Vec<u64>>);

pub struct Codec<'a> {
    /// the compact words to read, or None when encoding
    from: Option<&'a [u64]>,
    /// words read
    at: usize,
    /// the compact words written
    out: Vec<u64>,
    derived: Vec<u64>,
    ok: bool,
}
impl Codec<'_> {
    fn read(&mut self, n: usize) -> Vec<u64> {
        let w = self.from.unwrap();
        self.at += n;
        (self.at - n..self.at).map(|i| w.get(i).copied().unwrap_or(0)).collect()
    }
    pub fn message(&mut self, p: &mut Cow<[u64]>, i: usize, n: usize) {
        if self.from.is_some() {
            p.to_mut().extend(self.read(n));
        } else {
            self.out.extend(&p[i..i + n]);
        }
    }
    pub fn derived(&mut self, p: &mut Cow<[u64]>) {
        if self.from.is_some() {
            p.to_mut().append(&mut self.derived);
        }
    }
    /// The openings of a test. The compact form has the columns, and then the nodes that no path gives, from the
    /// leaves up and from left to right.
    pub fn openings(&mut self, p: &mut Cow<[u64]>, i: usize, sh: &Shape, l: usize, km: &Dg, xs: &[u64], solve: Option<Solve>) {
        let (lv, w, decode) = (sh.lv[l], sh.leaf(l), self.from.is_some());
        let (tops, path) = lv.digests();
        let gap = solve.as_ref().map_or(0..0, |s| s.0.clone());
        let (mut cols, mut sent) = (vec![], HashMap::new());
        for (j, &x) in xs.iter().enumerate() {
            let mut c;
            if decode {
                c = self.read(w - gap.len());
            } else {
                let q = &p[i + 4 * tops + j * (w + 4 * path)..];
                c = [&q[..gap.start], &q[gap.end..w]].concat();
                self.out.extend(&c);
                sent.extend((0..path).map(|h| ((h, x >> h ^ 1), &q[w + 4 * h..][..4])));
            }
            c.splice(gap.start..gap.start, gap.clone().map(|_| 0));
            cols.push(c);
        }
        sent.extend((0..tops).filter(|_| !decode).map(|u| ((path, u as u64), &p[i + 4 * u..][..4])));
        match solve.map(|s| s.1(xs, &mut cols)) {
            Some(None) => self.ok = false,
            Some(Some(w)) => self.derived = w,
            None => (),
        }
        let mut fetch = |h: usize, x: u64| -> Dg {
            if !decode {
                self.out.extend(sent[&(h, x)]);
                return [0; 4];
            }
            self.read(4).try_into().unwrap()
        };
        // the nodes on the paths, height by height
        let leaf = |(x, c): (&u64, &Vec<u64>)| match (decode, sh.compact) {
            (false, _) => (*x, [0; 4]),
            (_, true) => (*x, kh(&kx(km, 0), c)),
            _ => (*x, kh(&kx(km, 0), &[&c[..], &[(l as u64) << 40 | x]].concat())),
        };
        let mut known: Vec<(u64, Dg)> = xs.iter().zip(&cols).map(leaf).collect();
        known.sort_by_key(|e| e.0);
        known.dedup_by_key(|e| e.0);
        let mut pairs: Vec<Vec<(u64, [Dg; 2])>> = vec![];
        for h in 0..path {
            let (mut row, end) = (Vec::with_capacity(known.len()), lv.n().div_ceil(1 << h) as u64);
            for g in known.chunk_by(|a, b| a.0 ^ b.0 == 1) {
                let x = g[0].0;
                let other = if g.len() == 2 { g[1].1 } else if x ^ 1 < end { fetch(h, x ^ 1) } else { [0; 4] };
                row.push((x / 2, if x & 1 == 0 { [g[0].1, other] } else { [other, g[0].1] }));
            }
            if h + 1 < lv.height() {
                known = if decode { parents(&kx(km, h + 1), &row) } else { row.iter().map(|e| (e.0, [0; 4])).collect() };
            }
            pairs.push(row);
        }
        let top = |u: u64| known.binary_search_by_key(&u, |e| e.0).map_or_else(|_| fetch(path, u), |k| known[k].1);
        let tops: Vec<Dg> = (0..tops as u64).map(top).collect();
        if decode {
            let p = p.to_mut();
            p.extend(tops.concat());
            for (x, c) in xs.iter().zip(cols) {
                p.extend(c);
                for (h, row) in pairs.iter().enumerate() {
                    let k = row.binary_search_by_key(&(x >> (h + 1)), |e| e.0).unwrap();
                    p.extend(row[k].1[(x >> h & 1 ^ 1) as usize]);
                }
            }
        }
    }
}
/// The nodes above the pairs, sixteen at a time.
fn parents(key: &Dg, row: &[(u64, [Dg; 2])]) -> Vec<(u64, Dg)> {
    let (k, mut o) = (bcast(key), Vec::with_capacity(row.len()));
    for c in row.chunks(16) {
        let mut m: [V; 16] = std::array::from_fn(|l| unsafe { V::load(c[l.min(c.len() - 1)].1.as_ptr() as _) });
        transpose16(&mut m);
        o.extend(c.iter().zip(digests16(&compress16(&k, &m, V::zero(), V::zero(), LF)[..8])).map(|(e, d)| (e.0, d)));
    }
    o
}

/// The values at the points xs of polynomials over K, given w to a position.
pub fn values_at(rows: &[u64], w: usize, m: usize, xs: &[u64]) -> Vec<Vec<u64>> {
    let mut msg = message(rows, w);
    msg.resize(msg.len().next_multiple_of(2 * w.div_ceil(8)), V::zero());
    columns(&msg, w, &xs.iter().map(|&x| tensor(x, m)).collect::<Vec<_>>())
}
/// A clear last row: a column folds to the row's value, which gives its last entry.
pub fn clear(comb: &[F], row: &[F], m: usize, xs: &[u64], cols: &mut [Vec<u64>]) -> Option<Vec<u64>> {
    let last = comb.last().filter(|e| !e.is_zero())?.inv();
    for (c, v) in cols.iter_mut().zip(values_at(words_of(row), 3, m, xs)) {
        let n = c.len();
        let e = (F::at(&v) + dot(comb, &elems(c))) * last;
        c[n - 3..].copy_from_slice(&e.0);
    }
    Some(vec![])
}
/// What ties g_2 to a column in step P1: the weights of the row fold, the 1 / (1 + theta'), and the coordinates in
/// the basis 1, zeta, zeta^2.
pub struct Tie {
    pub comb: Vec<F>,
    pub inv: Vec<F>,
    pub basis: [[u64; 3]; 3],
}
impl Tie {
    /// The map from the folded column at point x to e_0 + e_1 Y + e_2 Y^2.
    pub fn at(&self, x: u64) -> impl Fn(F) -> u64 + '_ {
        let u = self.inv.iter().enumerate().fold(F::ONE, |s, (b, i)| s * (*i + F::k(omega(x >> b))));
        let y = omega(x >> self.inv.len());
        move |v| {
            let w = (u * v).0;
            let e = self.basis.map(|r| kmul(r[0], w[0]) ^ kmul(r[1], w[1]) ^ kmul(r[2], w[2]));
            e[0] ^ kmul(y, e[1] ^ kmul(y, e[2]))
        }
    }
}
/// The polynomial-multiplier test: the values of g and g_2 give the words of rows 0 and 1.
pub fn pinned(t: &Tie, seeds: &[u64], g: &[u64], g2: &[u64], m: usize, xs: &[u64], cols: &mut [Vec<u64>]) -> Option<Vec<u64>> {
    let (w, word) = (cols[0].len(), |v: &[u64], i: usize| v.get(i).copied().unwrap_or(0));
    let both: Vec<u64> = (0..g.len().max(g2.len())).flat_map(|i| [word(g, i), word(g2, i)]).collect();
    let z = columns(&multipliers(seeds, w), w, &xs.iter().map(|&x| tensor(x, lg(seeds.len() / 2))).collect::<Vec<_>>());
    for (((c, v), z), x) in cols.iter_mut().zip(values_at(&both, 2, m, xs)).zip(z).zip(xs) {
        let e = t.at(*x);
        let (r0, r1) = (c.iter().zip(&z).fold(v[0], |s, (a, b)| s ^ kmul(*a, *b)), v[1] ^ e(dot(&t.comb, &elems(c))));
        let (b0, b1) = (e(t.comb[0]), e(t.comb[0].muly()));
        let d = Some(kmul(z[0], b1) ^ kmul(z[1], b0)).filter(|&d| d != 0).map(kinv)?;
        (c[0], c[1]) = (kmul(d, kmul(r0, b1) ^ kmul(r1, z[1])), kmul(d, kmul(r0, b0) ^ kmul(r1, z[0])));
    }
    Some(vec![])
}

fn run(sh: &Shape, key: &Dg, x: &[u64; 8], rd: &mut Reader, hints: &mut dyn Hints) -> bool {
    let mut c = Cx::native();
    let (k, x) = (c.cd(key), x.map(|w| c.ck(w)));
    verify_from(&mut c, sh, &k, &x, rd, hints);
    c.ok
}
/// The compact words of a proof, or None if some column's equations do not determine the words left out.
pub fn encode(sh: &Shape, key: &Dg, x: &[u64; 8], proof: &[u64]) -> Option<Vec<u64>> {
    assert!(sh.lv[0].draw != Draw::Strata && proof.len() == Frames::proof_words(sh));
    let mut rd = Reader::new(proof);
    rd.codec = Some(Codec { from: None, at: 0, out: vec![], derived: vec![], ok: true });
    run(sh, key, x, &mut rd, &mut Given(F::ZERO, F::ZERO));
    rd.codec.filter(|k| k.ok).map(|k| k.out)
}
/// Decodes and verifies in one pass. Returns the proof and the number of words read.
pub fn decode(sh: &Shape, key: &Dg, x: &[u64; 8], w: &[u64], hints: &mut dyn Hints) -> Option<(Vec<u64>, usize)> {
    let mut rd = Reader::new(&[]);
    rd.codec = Some(Codec { from: Some(w), at: 0, out: vec![], derived: vec![], ok: true });
    let ok = run(sh, key, x, &mut rd, hints);
    let k = rd.codec.filter(|k| ok && k.ok)?;
    Some((rd.p.into_owned(), k.at))
}

impl Frames {
    /// The bytes sent for an object: 17 for each coordinate of the point, the value, the compact proof, and zeros
    /// up to cap. The error is the length, if it is over the cap, or else 0.
    pub fn encode(&self, key: &Dg, a: &Object, cap: usize) -> Result<Vec<u8>, usize> {
        let (point, value) = a.acc.split_at(a.acc.len() - 3);
        assert!(point.chunks(3).all(|p| p[2] < 256));
        let mut b: Vec<u8> = point.chunks(3).flat_map(|p| bytes_of(p)[..17].to_vec()).collect();
        b.extend(bytes_of(value));
        b.extend(bytes_of(&encode(&self.spec(a.id).shape, key, &self.statement(key, a), &a.proof).ok_or(0usize)?));
        if b.len() > cap {
            return Err(b.len());
        }
        b.resize(cap, 0);
        Ok(b)
    }
    /// Check on the bytes sent for an object with this id and output. Returns the object.
    pub fn check_bytes(&self, key: &Dg, id: u64, out: &Dg, b: &[u8], cap: usize, oracle: &mut dyn Oracle) -> Option<Object> {
        let s = self.spec(id);
        let d = self.dims(s.iota);
        let n = 17 * d.point() + 24;
        if b.len() != cap {
            return None;
        }
        let words = |b: &[u8]| words_from(&[b, &[0; 7][..b.len().wrapping_neg() % 8]].concat());
        let acc: Vec<u64> = b[..n - 24].chunks(17).flat_map(words).chain(words(&b[n - 24..n])).collect();
        let mut a = Object { id, rank: s.rank, out: *out, acc, proof: vec![] };
        let (x, w) = (self.statement(key, &a), words(&b[n..]));
        let (proof, read) = decode(&s.shape, key, &x, &w, &mut Asking { oracle, id, claims: vec![], rings: vec![] })?;
        let acc = elems(&a.acc);
        a.proof = proof;
        let padded = n + 8 * read <= cap && w[read..].iter().all(|&x| x == 0);
        (padded && oracle.value(&Claim::Point(d, acc[..d.point()].to_vec())) == acc[d.point()]).then_some(a)
    }
}
