//! The prover. It follows the signer of the Lean model (SignerRow/DeviceUnforgeability) call for call, except that it skips
//! mask blocks that it never reads.
use crate::field::*;
use crate::format::*;
use crate::hash::*;
use crate::rounds::*;

/// The masks: symbol j is made of words 2j and 2j + 1 of the mask calls.
fn masks(mu: &[Word; 2], omega: &Word, first: usize, count: usize) -> Vec<E> {
    let (lo, hi) = (first / 4, (first + count).div_ceil(4));
    let blocks = calls(MASK, 0, lo, hi - lo, |_| (mu[0], pair(&mu[1], omega)));
    let symbol = &tables().symbol;
    elements(&blocks.concat())[first - 4 * lo..][..count].iter().map(|&x| symbol.at(x)).collect()
}

/// What the prover commits to: all symbols, and the coefficients of w + 3 rows.
pub struct Table {
    pub symbols: Vec<E>,
    pub rows: Vec<Vec<E>>,
}

impl Table {
    pub fn new(fmt: &Format, x: &[u64], mu: &[Word; 2], omega: &Word) -> Table {
        let (s, n) = (&fmt.shape, fmt.program.nw / 2);
        let mut symbols: Vec<E> = elements(&x[..2 * n]).iter().map(|&x| tables().symbol.at(x)).collect();
        symbols.extend(masks(mu, omega, n, s.ns() - n));
        // two kinds of pad are tied: the product of the two pads of (a, b), and conjugates for the switch rounds
        let pad = |k: usize| s.ns() - 1 - s.first_pad() - k;
        symbols[pad(46)] = symbols[pad(44)] * symbols[pad(45)];
        for b in 0..7 {
            symbols[pad(54 + b)] = symbols[pad(47 + b)].frob(1 << b);
        }
        let base = s.ns().div_ceil(8) * 8;
        let low = [masks(mu, omega, base, 4 * s.k1()), masks(mu, omega, base + 1024, 4 * s.k1())];
        let free = |i: usize, n: usize| (0..n).map(|x| low[i / 4][4 * x + i % 4]).collect::<Vec<E>>();
        let mut rows: Vec<Vec<E>> = (0..=s.w).map(|i| [&free(i, s.h()), &symbols[i * s.m..(i + 1) * s.m]].concat()).collect();
        rows.extend([free(s.w + 1, s.k0()), free(s.w + 2, s.k1())]);
        Table { symbols, rows }
    }

    /// eight symbols for each point
    pub fn columns(&self, s: &Shape) -> Vec<[u64; 16]> {
        let mut cols = vec![[0; 16]; s.columns()];
        for (i, row) in self.rows.iter().enumerate() {
            for (c, out) in cols.chunks_mut(128).enumerate() {
                let mut v = std::array::from_fn(|j| row.get(j).copied().unwrap_or_default());
                evaluate(&mut v, 128 * c);
                for (o, v) in out.iter_mut().zip(v) {
                    (o[2 * i], o[2 * i + 1]) = (v.0, v.1);
                }
            }
        }
        cols
    }
}

/// A hook for tests. It may change message j before it is sent, and it returns true to send it without the ground bits.
pub type Tamper<'a> = &'a mut dyn FnMut(usize, &mut Vec<E>) -> bool;

struct Writer<'a> {
    out: Vec<u8>,
    t: Transcript,
    bits: std::vec::IntoIter<(usize, u32)>,
    tamper: Tamper<'a>,
    sent: usize,
}

impl Writer<'_> {
    /// sends a message and returns its coin
    fn send(&mut self, m: &[E]) -> Option<E> {
        let mut m = m.to_vec();
        let lazy = (self.tamper)(self.sent, &mut m);
        self.sent += 1;
        let (w, (len, bits)) = (limbs(&m), self.bits.next().unwrap());
        assert_eq!(m.len(), len);
        self.out.extend(bytes(&w));
        let nonce = if lazy { self.t.skip(&w, bits) } else { self.t.grind(&w, bits)? };
        self.out.extend(nonce.to_le_bytes());
        Some(self.t.coin())
    }
}

/// For each bit l, the sum of e[s] over the words w[s] that have it. Word s sets bit s of the low half.
fn unpack(w: &[u64], map: &Linear) -> [E; 64] {
    std::array::from_fn(|l| map.at(E(w.iter().enumerate().fold(0, |v, (s, x)| v | (x >> l & 1) << s), 0)))
}

/// rounds of the zero check that work on words; after them the bits are folded into field elements
const WORD_ROUNDS: usize = 3;

/// The nine rounds on rows. Returns the folded bits of A, times x^l, and of B.
fn zero_check(ops: &[[u64; 3]], c: &mut Coins, pad: impl Fn(usize) -> E, w: &mut Writer) -> Option<(Vec<E>, Vec<E>)> {
    for j in 0..WORD_ROUNDS {
        let (e, n, rest) = (eq(&c.rho), 1 << j, eq(&c.ta[j + 1..]));
        let mut m = [E::ZERO; 2];
        for s in 0..n {
            let mut d = Wide::zero();
            for t in 0..n {
                let mut sum = [Wide::zero(); 2];
                for (g, &y) in ops.chunks(2 * n).zip(&rest) {
                    let (a0, u, b0, v) = (g[s][0], g[s][0] ^ g[n + s][0], g[t][1], g[t][1] ^ g[n + t][1]);
                    sum[0].mack(y, a0 & v ^ u & b0);
                    sum[1].mack(y, u & v);
                }
                let y = e[s] * e[t];
                m = [m[0] + y * sum[0].red(), m[1] + y * sum[1].red()];
            }
            for (g, &y) in ops.chunks(2 * n).zip(&rest) {
                d.mack(y, g[s][2] ^ g[n + s][2]);
            }
            m[0] += e[s] * d.red();
        }
        c.rho.push(w.send(&[m[0] + pad(2 * j), m[1] + pad(2 * j + 1)])?);
    }
    let e = eq(&c.rho);
    let map = Linear::new(&e);
    let side =
        |i: usize| ops.chunks(e.len()).map(|g| unpack(&g.iter().map(|o| o[i]).collect::<Vec<_>>(), &map)).collect::<Vec<_>>();
    let (mut a, mut b) = (side(0), side(1));
    a.iter_mut().for_each(|a| a.iter_mut().enumerate().for_each(|(l, x)| *x = x.mulk(1 << l)));
    let mut d: Vec<E> = ops.chunks(e.len()).map(|g| dot_k(&e, &g.iter().map(|o| o[2]).collect::<Vec<_>>())).collect();
    for j in WORD_ROUNDS..9 {
        if a.len() % 2 == 1 {
            a.push([E::ZERO; 64]);
            b.push([E::ZERO; 64]);
            d.push(E::ZERO);
        }
        let mut m = [E::ZERO; 2];
        for (i, y) in eq(&c.ta[j + 1..]).into_iter().take(a.len() / 2).enumerate() {
            let mut sum = [Wide::zero(); 2];
            for l in 0..64 {
                let (a0, a1, b0, b1) = (a[2 * i][l], a[2 * i + 1][l], b[2 * i][l], b[2 * i + 1][l]);
                // a0 (b0 + b1) + (a0 + a1) b0 = a0 b1 + a1 b0
                sum[0].mac(a0, b1);
                sum[0].mac(a1, b0);
                sum[1].mac(a0 + a1, b0 + b1);
            }
            m = [m[0] + y * (sum[0].red() + d[2 * i] + d[2 * i + 1]), m[1] + y * sum[1].red()];
        }
        let r = w.send(&[m[0] + pad(2 * j), m[1] + pad(2 * j + 1)])?;
        c.rho.push(r);
        for v in [&mut a, &mut b] {
            *v = v.chunks(2).map(|p| std::array::from_fn(|l| p[0][l] + r * (p[0][l] + p[1][l]))).collect();
        }
        fold(&mut d, r);
    }
    Some((a[0].to_vec(), b[0].to_vec()))
}

/// A key proof on (u, f) from all words x of a run, or None if the prover refuses. mu and omega give the masks.
pub fn prove_words(fmt: &Format, x: &[u64], f: &Word, mu: &[Word; 2], omega: &Word) -> Option<Vec<u8>> {
    prove_tampered(fmt, x, f, &Table::new(fmt, x, mu, omega), &mut |_, _| false)
}

/// The same for tests, on any table.
pub fn prove_tampered(fmt: &Format, x: &[u64], f: &Word, table: &Table, tamper: Tamper) -> Option<Vec<u8>> {
    let (s, p) = (&fmt.shape, &fmt.program);
    let (n, sym) = (p.nw / 2, &table.symbols);
    let pad = |k: usize| sym[s.ns() - 1 - k];
    let first = s.first_pad();

    // commit: columns, trees, cap
    let cols = table.columns(s);
    let mut t = head(fmt, f, x[p.nw..p.nw + 4].try_into().unwrap());
    let key = t.state();
    let half = calls(COLUMN, 0, 0, cols.len(), |i| (*f, cols[i][..8].try_into().unwrap()));
    let mut levels = vec![calls(COLUMN, 1, 0, cols.len(), |i| (low(&half[i]), cols[i][8..].try_into().unwrap()))];
    for l in 1..=s.d {
        let below = &levels[l - 1];
        let next = calls(NODE, l, 0, below.len() / 2, |i| (key, pair(&low(&below[2 * i]), &low(&below[2 * i + 1]))));
        levels.push(next);
    }
    t.absorb(&levels[s.d].iter().flat_map(low).collect::<Vec<_>>(), 0);
    let z = multipliers(s, &t);
    let mut w = Writer { out: bytes(&t.state()), t, bits: s.messages().into_iter(), tamper, sent: 0 };

    // the masked combination with polynomial multipliers
    let mut g = std::array::from_fn(|j| {
        let (col, b) = (elements(&cols[j]), basis_at(j, s.r + 1));
        (0..s.w + 2).fold(col[s.w + 2], |v, i| v + dot_k(&z[i], &b) * col[i])
    });
    interpolate(&mut g);
    w.send(&g[..s.k1()])?;
    let mut c = Coins { ta: w.t.zero_check(), ..Default::default() };

    // rows, then the bits of a word, then the product
    let mut ops: Vec<[u64; 3]> = p.rows.iter().map(|r| p.operands(r, x)).collect();
    ops.resize(ops.len().div_ceil(1 << WORD_ROUNDS) << WORD_ROUNDS, [0; 3]);
    let (mut a, mut b) = zero_check(&ops, &mut c, |i| pad(first + i), &mut w)?;
    for j in 0..6 {
        let m = plain_message(&a, &b);
        let r = w.send(&[m[0] + pad(first + 18 + 2 * j), m[1] + pad(first + 19 + 2 * j)])?;
        c.s.push(r);
        fold(&mut a, r);
        fold(&mut b, r);
    }
    c.ab = [a[0] + pad(first + 44), b[0] + pad(first + 45)];
    c.th = w.send(&c.ab)?;

    // the bits of a symbol: by kind, the weighted sum of the bits of the words
    let (kernels, terms) = (c.kernels(fmt), c.terms(fmt));
    let mut a: Vec<E> = kernels.concat();
    let mut b = vec![E::ZERO; a.len()];
    for &(i, k, e) in terms.iter().filter(|t| t.0 < p.nw) {
        let mut y = x[i];
        while y != 0 {
            b[64 * k + y.trailing_zeros() as usize] += e;
            y &= y - 1;
        }
    }
    for j in 0..6 {
        let m = plain_message(&a, &b);
        let r = w.send(&[m[0] + pad(first + 30 + 2 * j), m[1] + pad(first + 31 + 2 * j)])?;
        c.r.push(r);
        fold(&mut a, r);
        fold(&mut b, r);
    }
    let (weights, map) = (c.word_weights(fmt, &kernels, &terms), Linear::new(&eq(&c.r)));
    let m = plain_message(&weights, &x[..p.nw].iter().map(|&y| map.at(E(y, 0))).collect::<Vec<_>>());
    c.r.push(w.send(&[m[0] + pad(first + 42), m[1] + pad(first + 43)])?);
    let mu = c.mu(&weights);

    // from bits to symbols: term k is c_k sum_j mu_j W_j^(2^-k)
    let mut by_bit = [E::ZERO; 128];
    for (i, &y) in x[..p.nw].iter().enumerate() {
        let mut y = y;
        while y != 0 {
            by_bit[64 * (i % 2) + y.trailing_zeros() as usize] += mu[i / 2];
            y &= y - 1;
        }
    }
    let mut term: Vec<E> = c.switch_start().iter().zip(&tables().symbol_root).map(|(&c, r)| c * dot(r, &by_bit)).collect();
    for b in 0..7 {
        let m = term.iter().skip(1).step_by(2).fold(pad(first + 47 + b), |m, &x| m + x);
        let y = w.send(&[m])?;
        c.sg.push(y);
        term = term.chunks(2).map(|t| t[0] + y * t[1].frob(1 << b)).collect();
    }

    // the data rows
    let y = c.pads(s);
    let weights = c.data_weights(s, &c.symbol_weights(&mu), &y);
    let by_column = |v: &[E]| {
        (0..s.m << s.lr())
            .map(|k| (k % (1 << s.lr()), k >> s.lr()))
            .map(|(i, x)| if i < s.w { v[i * s.m + x] } else { E::ZERO })
            .collect::<Vec<E>>()
    };
    let (mut a, mut b) = (by_column(&weights), by_column(sym));
    for j in 0..s.lr() {
        let m = plain_message(&a, &b);
        let r = w.send(&[m[0] + pad(1 + 2 * j), m[1] + pad(2 + 2 * j)])?;
        c.u.push(r);
        fold(&mut a, r);
        fold(&mut b, r);
    }
    if a[s.m - 1].is_zero() || eq(&c.u)[n / s.m].is_zero() {
        return None;
    }
    let (e, mask) = (c.pad_row(s, &y), &table.rows[s.w + 1][s.h()..]);
    c.be = w.send(&[dot(&e, mask), dot(&a, mask) + dot(&e, &b), dot(&a, &sym[s.w * s.m..])])?;
    if c.be.is_zero() || (c.be * a[n % s.m] + e[n % s.m]).is_zero() {
        return None;
    }
    let co = c.combination(s);
    w.send(&(0..s.k0()).map(|j| co.iter().zip(&table.rows).fold(E::ZERO, |v, (&c, r)| v + c * r[j])).collect::<Vec<_>>())?;

    // openings: the first w + 1 symbols of a column, then the siblings from the bottom up
    for i in w.t.positions(s) {
        w.out.extend(bytes(&cols[i][..2 * s.w + 2]));
        for l in 0..s.d {
            w.out.extend(bytes(&low(&levels[l][i >> l ^ 1])));
        }
    }
    Some(w.out)
}

/// A key proof on (H_202(alpha, H_201(a)), f).
pub fn prove(fmt: &Format, a: &[Word; 2], alpha: &Word, f: &Word, mu: &[Word; 2], omega: &Word) -> Option<Vec<u8>> {
    prove_words(fmt, &fmt.program.trace(&fmt.chain, a, alpha), f, mu, omega)
}
