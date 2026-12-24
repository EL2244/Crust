//! Sums of products, each in one pass over its inputs.
use super::*;

/// How far ahead, in words, a pass asks for the streams that come from main memory.
const AHEAD: usize = 512;
/// The most digits that accumulate takes, and a bound on the right factors of leaf_products.
const MOST: usize = 8;
/// The most inputs that leaf_products takes.
const INPUTS: usize = 16;

/// The two halves of the combination of the inputs with the scalars k, whose last entry is a constant for
/// half 0.
#[inline(always)]
fn combination<V: Lanes>(inputs: &[[Pair<V>; 2]], k: &[u32]) -> [Sum<V>; 2] {
    let constant = V::each64(k[inputs.len()] as i32 as u64);
    let mut sums = [(constant, constant), zero()];
    for (x, &k) in inputs.iter().zip(k) {
        sums = [plus(sums[0], by_constant(x[0], k)), plus(sums[1], by_constant(x[1], k))];
    }
    sums
}

impl<V: Lanes> Wide<V> {
    pub fn lincomb_strided(&self, out: &mut [u32], a: &[u32], stride: usize, k: &[u64]) {
        self.lincomb(out, &Vec::from_iter((0..k.len()).map(|j| &a[j * stride..][..out.len()])), k)
    }

    calls! {
        /// The first sixteen products of residues stay below 2^34 p, and a fold takes a sum below 2^33 p, after which
        /// eight more keep it below 2^34 p again, so the folds come after products 16, 24, 32 and so on.
        fn dot2(
            &self,
            o0: &mut [u32],
            o1: &mut [u32],
            d: &[&[u32]],
            k0: &[&[u32]],
            k1: &[&[u32]]
        ) with prime {
            let (o0, o1, limit) = (V::view_mut(o0), V::view_mut(o1), V::each64((self.p as u64) << 33));
            let (d, k0, k1) = (views::<V>(d, o0.len()), views::<V>(k0, o0.len()), views::<V>(k1, o0.len()));
            for (i, (o0, o1)) in o0.iter_mut().zip(o1).enumerate() {
                let (mut a, mut b) = (zero::<V>(), zero::<V>());
                for (j, ((d, k0), k1)) in d.iter().zip(&k0).zip(&k1).enumerate() {
                    if j % 8 == 0 && j > 8 {
                        (a, b) = ((a.0.fold(limit), a.1.fold(limit)), (b.0.fold(limit), b.1.fold(limit)));
                    }
                    let x = read(&d[i]);
                    (a, b) = (plus(a, product(x, read(&k0[i]))), plus(b, product(x, read(&k1[i]))));
                }
                (a, b) = ((a.0.fold(limit), a.1.fold(limit)), (b.0.fold(limit), b.1.fold(limit)));
                prime.residue(prime.reduce_unsigned(a)).store(o0);
                prime.residue(prime.reduce_unsigned(b)).store(o1);
            }
        }

        /// Each read of k serves LANES / 4 sums, as many as the registers hold. A run of n products is at
        /// most n p^2 / 4 in size, so it reduces to a word below 2p if n p is below 6 2^32.
        fn line_products(&self, out: &mut [[Line; 16]], d: &[[Line; 8]], k: &[[Line; 2]]) with prime {
            let (sums, run) = (V::LANES / 4, ((6u64 << 32) / (self.p as u64 + 1)) as usize);
            for (out, k) in out.iter_mut().zip(k.chunks_exact(d.len())) {
                for turn in 0..8 / sums * (16 / V::LANES) {
                    let (first, v) = (turn % (8 / sums) * sums, turn / (8 / sums));
                    let mut total = [[V::each(0); 2]; 4];
                    for (d, k) in d.chunks(run).zip(k.chunks(run)) {
                        let mut t = [[zero::<V>(); 2]; 4];
                        for (d, k) in d.iter().zip(k) {
                            prefetch(&k[turn % 2], 4 * AHEAD);
                            let (k0, k1) = (read(&V::view(&k[0])[v]), read(&V::view(&k[1])[v]));
                            for g in 0..sums {
                                let x = read(&V::view(&d[(first + g) % 8])[v]);
                                t[g] = [plus(t[g][0], product(x, k0)), plus(t[g][1], product(x, k1))];
                            }
                        }
                        for g in 0..sums {
                            for s in 0..2 {
                                let more = prime.residue(prime.reduce(t[g][s]));
                                total[g][s] = prime.lower(total[g][s].add(more));
                            }
                        }
                    }
                    for g in 0..sums {
                        for s in 0..2 {
                            total[g][s].store(&mut V::view_mut(&mut out[2 * (first + g) + s])[v]);
                        }
                    }
                }
            }
        }

        /// A run of n residues is at most n p^2 / 2 in size, so it reduces to a word below 2p if n p is below
        /// 3 2^32. Up to 12 terms of any words below 2^30 stay below 3 2^31 p, and reduce below 2p as well.
        fn lincomb(&self, out: &mut [u32], a: &[&[u32]], k: &[u64]) with prime {
            assert!(out.len().is_multiple_of(64));
            let out = V::view_mut(out).as_chunks_mut::<4>().0;
            let run = ((3u64 << 32) / self.p as u64) as usize;
            let (a, k) = (groups::<V, 4>(a, out.len()), Vec::from_iter(k.iter().map(|&k| self.constant(k))));
            for (i, out) in out.iter_mut().enumerate() {
                let mut total = [V::each(0); 4];
                for (a, k) in a.chunks(run).zip(k.chunks(run)) {
                    let mut sums = [zero::<V>(); 4];
                    for (a, &k) in a.iter().zip(k) {
                        for t in 0..4 {
                            sums[t] = plus(sums[t], by_constant(read(&a[i][t]), k));
                        }
                    }
                    for t in 0..4 {
                        total[t] = prime.lower(total[t].add(prime.residue(prime.reduce(sums[t]))));
                    }
                }
                for t in 0..4 {
                    total[t].store(&mut out[t]);
                }
            }
        }

        /// Eight products of residues have a high half below 2p, so their first reduction lies in (-p, 2p).
        /// The products with the scalars then reduce to a word below p in size.
        fn tensor(
            &self,
            low: Option<[&mut [u32]; 2]>,
            top: &mut [u32],
            x: [&[&[u32]]; 2],
            y: [&[&[u32]]; 2],
            rest: Option<[&[u32]; 2]>,
            k: u64
        ) with prime {
            let (top, k, one) = (V::view_mut(top), self.constant(k), self.constant(1));
            let (x1, y1) = (views::<V>(x[1], top.len()), views::<V>(y[1], top.len()));
            let Some([o0, o1]) = low else {
                for (i, top) in top.iter_mut().enumerate() {
                    let mut t = zero::<V>();
                    for (b, v) in x1.iter().zip(&y1) {
                        t = plus(t, product(read(&b[i]), read(&v[i])));
                    }
                    prime.lift(prime.reduce(by_constant(with_odd(prime.reduce_unsigned(t)), k))).store(top);
                }
                return;
            };
            let (x0, y0) = (views::<V>(x[0], top.len()), views::<V>(y[0], top.len()));
            let rest = rest.map(|rest| [V::view(rest[0]), V::view(rest[1])]);
            for (i, ((top, o0), o1)) in top.iter_mut().zip(V::view_mut(o0)).zip(V::view_mut(o1)).enumerate() {
                let mut t = [zero::<V>(); 3];
                for j in 0..x0.len() {
                    let (a, b, u, v) = (read(&x0[j][i]), read(&x1[j][i]), read(&y0[j][i]), read(&y1[j][i]));
                    let cross = plus(product(a, v), product(b, u));
                    t = [plus(t[0], product(a, u)), plus(t[1], cross), plus(t[2], product(b, v))];
                }
                for t in &mut t {
                    *t = by_constant(with_odd(prime.reduce_unsigned(*t)), k);
                }
                if let Some(rest) = rest {
                    t[0] = plus(t[0], by_constant(read(&rest[0][i]), one));
                    t[1] = plus(t[1], by_constant(read(&rest[1][i]), one));
                }
                prime.lift(prime.reduce(t[0])).store(o0);
                prime.lift(prime.reduce(t[1])).store(o1);
                prime.lift(prime.reduce(t[2])).store(top);
            }
        }

        /// All inputs are centred. So a combination of eight is at most 2 p^2 + p/2 and a leaf at most p in size,
        /// and a sum of seven products and a combination stays below 6 p^2, which reduces to a word below 2p. A
        /// combination of sixteen is at most 4 p^2 + p/2, and its leaves are centred, which keeps that bound.
        fn leaf_products(
            &self,
            out: &mut [[&mut [u32]; 3]],
            b: [&[&[u32]]; 2],
            g: [&[&[u32]]; 2],
            k: &[u64]
        ) with prime {
            let (n, m, count) = (b[0].len(), g[0].len(), out[0][0].len() / V::LANES);
            assert!(n <= INPUTS && m < MOST && k.len() == out.len() * (m + 1) * (n + 1));
            let k = Vec::from_iter(k.iter().map(|&k| self.constant(k)));
            let (b, g) = (b.map(|list| views::<V>(list, count)), g.map(|list| views::<V>(list, count)));
            let half = V::each(self.p / 2);
            let (mut base, mut right) = ([[zero::<V>(); 2]; INPUTS], [[zero::<V>(); 2]; MOST]);
            for i in 0..count {
                for s in 0..2 {
                    for (to, from) in base.iter_mut().zip(&b[s]).chain(right.iter_mut().zip(&g[s])) {
                        prefetch(from[i].as_ref(), AHEAD);
                        to[s] = with_odd(prime.centre_residue(V::load(&from[i]), half));
                    }
                }
                for (out, k) in out.iter_mut().zip(k.chunks_exact((m + 1) * (n + 1))) {
                    let [mut t0, mut t1] = combination(&base[..n], &k[m * (n + 1)..]);
                    let (mut cross, mut t2) = (zero::<V>(), zero::<V>());
                    for (g, k) in right.iter().zip(k.chunks_exact(n + 1)).take(m) {
                        let [low, high] = combination(&base[..n], k);
                        let (low, high) = (prime.reduce(low), prime.reduce(high));
                        let (low, high) = if n > MOST { (prime.centre(low), prime.centre(high)) } else { (low, high) };
                        let (low, high) = (with_odd(low), with_odd(high));
                        (t0, t1) = (plus(t0, product(low, g[0])), plus(t1, product(low, g[1])));
                        (cross, t2) = (plus(cross, product(high, g[0])), plus(t2, product(high, g[1])));
                    }
                    let t1 = prime.residue(prime.reduce(t1)).add(prime.residue(prime.reduce(cross)));
                    prime.residue(prime.reduce(t0)).store(&mut V::view_mut(out[0])[i]);
                    prime.lower(t1).store(&mut V::view_mut(out[1])[i]);
                    prime.residue(prime.reduce(t2)).store(&mut V::view_mut(out[2])[i]);
                }
            }
        }

        /// The work goes row by row, so that the last stages of the extended terms run while the keys arrive
        /// from main memory. The assertion keeps the reduced sum of the keyed terms inside a word. The second
        /// sum has three terms, each a word times a constant, so it reduces to a word below 2p.
        fn accumulate(
            &self,
            out: [&mut [u32]; 2],
            keep: [Option<u64>; 2],
            keyed: &[Keyed],
            scale: u64,
            scaled: [Option<Scaled>; 2]
        ) with prime {
            let p = self.p as f64;
            let most = keyed.len() as f64 * self.forward.output.max(p) * p / 2.0;
            assert!(most / 2f64.powi(32) + p / 2.0 < 2f64.powi(31));
            let (keep, scale) = (keep.map(|k| k.map(|k| self.constant(k))), self.constant(scale));
            let scaled = scaled.map(|x| x.map(|(term, k)| (term, self.constant(k))));
            let ([o0, o1], none) = (out, [0; ROW]);
            let (mut rooms, mut rows) = ([none; MOST + 2], [[&none; 2]; MOST]);
            let (o0, o1) = (o0.as_chunks_mut::<ROW>().0, o1.as_chunks_mut::<ROW>().0);
            for (r, (o0, o1)) in o0.iter_mut().zip(o1).enumerate() {
                let terms = keyed.iter().map(|x| Some(x.0)).chain(scaled.iter().map(|x| x.map(|x| x.0)));
                for (j, (term, room)) in terms.zip(&mut rooms).enumerate() {
                    if let Some((_, key)) = keyed.get(j) {
                        rows[j] = [&key[0].as_chunks().0[r], &key[1].as_chunks().0[r]];
                        for line in 0..ROW / 16 {
                            prefetch(rows[j][0], 2 * ROW + 16 * line);
                            prefetch(rows[j][1], 2 * ROW + 16 * line);
                        }
                    }
                    if let Some(Term::Slots(words) | Term::Extended(words)) = term {
                        *room = words.as_chunks().0[r];
                    }
                    if let Some(Term::Extended(_)) = term {
                        self.forward.rows::<false>(prime, std::slice::from_mut(room), false);
                    }
                }
                for i in 0..ROW / V::LANES {
                    let mut t = [zero::<V>(); 2];
                    if !keyed.is_empty() {
                        for (d, [k0, k1]) in rooms.iter().zip(&rows[..keyed.len()]) {
                            let d = read(&V::view(d)[i]);
                            t[0] = plus(t[0], product(d, read(&V::view(*k0)[i])));
                            t[1] = plus(t[1], product(d, read(&V::view(*k1)[i])));
                        }
                        t[0] = by_constant(with_odd(prime.reduce(t[0])), scale);
                        t[1] = by_constant(with_odd(prime.reduce(t[1])), scale);
                    }
                    for (s, out) in [in_row::<V>(o0, i), in_row::<V>(o1, i)].into_iter().enumerate() {
                        if let Some(k) = keep[s] {
                            t[s] = plus(t[s], by_constant(read(out), k));
                        }
                        if let Some((_, k)) = scaled[s] {
                            t[s] = plus(t[s], by_constant(read(&V::view(&rooms[keyed.len() + s])[i]), k));
                        }
                        prime.residue(prime.reduce(t[s])).store(out);
                    }
                }
            }
        }
    }
}
