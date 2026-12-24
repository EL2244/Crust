//! Wide proofs against the verifier, with hints from plain sums.
use prover::{cx::Cx, field::*, hash::*, matrix::*, prove::Stop, shape::*, verify::*, wide::*};

struct Plain<'a>(&'a Circuit);
impl Hints for Plain<'_> {
    fn bits(&mut self, _: bool, rows: &[F], _: F, alpha: F, ell: &[F], s: &[F]) -> F {
        // a row of the master table is (g_6..13, g_0..5)
        triple::v1(alpha, &[&rows[8..], &rows[..8]].concat(), ell, s)
    }
    fn glue(&mut self, coef: &[F], rows: &[F], cols: &[F]) -> F {
        let (er, ew, eb, mut t) = (eq_table(rows, F::ONE), eq_table(&cols[..8], F::ONE), eq_table(&cols[8..], F::ONE), F::ZERO);
        (0..NS).for_each(|s| self.0.entries(s, |r, c, v| t += coef[s] * er[r] * *v * ew[c as usize & 255] * eb[c as usize >> 8]));
        t
    }
}
#[path = "common/wide_sample.rs"]
mod wide_sample;
use wide_sample::*;

fn accepts(c: &Circuit, key: &Dg, x: &[u64; 8], p: &[u64]) -> bool {
    let mut cx = Cx::native();
    let (k, x) = (cx.cd(key), x.map(|w| cx.ck(w)));
    verify(&mut cx, &c.sh, &k, &x, p, &mut Plain(c));
    cx.ok
}
const KEY: Dg = [7, 8, 9, 10];

#[test]
fn big_and_mid() {
    for (sh, words, cases) in [
        (Shape::mid(), 17212, vec![(0, 10240), (1, 3000), (3, 100), (8, 7000)]),
        (Shape::big(), 51556, vec![(6, 122880), (6, 122880), (3, 70000)]),
    ] {
        let mut mem = Memory::new(&sh);
        for (kb, n) in cases {
            let (c, t) = sample(&sh, kb, n);
            let pr = Prover::new(&c);
            let clock = std::time::Instant::now();
            let p = pr.prove(&mut mem, &KEY, &t, 0).unwrap();
            println!("{kb} {n} {:?} {:x}", clock.elapsed(), plain(bytes_of(&p))[0]);
            assert_eq!(p.len(), words);
            let x = t.statement(&sh);
            assert!(accepts(&c, &KEY, &x, &p));
            // with the variable DUMP set, the files for the Lean program WideProof
            if let Ok(d) = std::env::var("DUMP") {
                let d = format!("{d}/{kb}-{n}");
                std::fs::create_dir_all(&d).unwrap();
                let m = [&x[5..7], &KEY, &x[1..5]].concat();
                for (f, w) in
                    [("k", prover::registry::block_file()), ("c", c.to_words()), ("e", sh.words_hashed()), ("m", m), ("p", p)]
                {
                    std::fs::write(format!("{d}/{f}"), bytes_of(&w)).unwrap();
                }
            }
        }
    }
}

#[test]
fn variants() {
    for v in [Variant::Johnson, Variant::CubeRoot, Variant::Unique] {
        for (sh, kb) in Shape::variant(v)[2..].iter().zip([5, 0]) {
            let (c, t) = sample(sh, kb, sh.cap());
            let (pr, mut mem) = (Prover::new(&c), Memory::new(sh));
            let clock = std::time::Instant::now();
            let p = pr.prove(&mut mem, &KEY, &t, 0).unwrap();
            println!("{v:?}, 2^{} blocks: {} words, {:?}", sh.nb, p.len(), clock.elapsed());
            assert!(accepts(&c, &KEY, &t.statement(sh), &p));
        }
    }
}

/// First levels of other sizes: short strata, more rows, and a number of blocks that is not a multiple of a tile.
#[test]
fn other_first_levels() {
    for (w, kb, n) in [
        (vec![14, 106, 1, 2, 0, 1, 4 << 32 | 608, 2, 7, 8, 200, 2, 5, 11, 21, 2, 99, 935, 5], 4, 9728),
        (vec![12, 112, 1, 2, 0, 1, 4 << 32 | 256, 2, 7, 6, 250, 2, 5, 11, 21, 2, 99, 935, 5], 5, 4096),
    ] {
        let sh = Shape::from_words(&w);
        let (c, t) = sample(&sh, kb, n);
        let p = Prover::new(&c).prove(&mut Memory::new(&sh), &KEY, &t, 0).unwrap();
        assert!(accepts(&c, &KEY, &t.statement(&sh), &p), "{w:?}");
    }
}

#[test]
fn faults_are_refused() {
    let sh = Shape::mid();
    let (c, t) = sample(&sh, 4, 5000);
    let (pr, mut mem, x) = (Prover::new(&c), Memory::new(&sh), t.statement(&sh));
    let p = pr.prove(&mut mem, &KEY, &t, 0).unwrap();
    for i in (0..p.len()).step_by(53) {
        let mut q = p.clone();
        q[i] ^= 1 << (i % 64);
        assert!(!accepts(&c, &KEY, &x, &q), "word {i}");
    }
    let mut u = t.clone();
    assert!(pr.salt(&mut u, &[1, 2, 3, 4]));
    let q = pr.prove(&mut mem, &KEY, &u, 0).unwrap();
    assert!(q[..4] != p[..4] && accepts(&c, &KEY, &x, &q));
    for j in [166, 167, 170, 177, 181, 183, 195, 198, 201, 204] {
        let mut u = t.clone();
        u.set(col(2100, j), u.get(col(2100, j)) ^ 1 << 33);
        assert_eq!(pr.prove(&mut mem, &KEY, &u, 0), Err(Stop::Invalid), "word {j}");
    }
    // a flipped bit in the filled table is caught unless the word is free
    for j in [0, 77, 165, 166, 167, 169, 175, 176, 182, 185, 188, 189, 191, 196, 205, 206, 211] {
        let flip = |t: &table::Tiles| unsafe { *t.word(j / 2, 2 * 4001 + (j & 1)) ^= 1 << (j % 8) };
        let q = pr.prove_spoiled(&mut mem, &KEY, &t, 0, Some(&flip)).unwrap();
        assert_eq!(accepts(&c, &KEY, &x, &q), j > 205, "word {j}");
    }
}

#[test]
fn matrices_agree() {
    let v = |s: u64, n: usize| elems(&prg(&[s; 4], 0, 3 * n));
    let (words, bits, lo, hi, c) = (v(1, 256), v(2, 64), v(3, 64), v(4, 256), v(5, 3));
    let t = triple::apply(|y| words[y & 255] * bits[y >> 8], |a, b| a + b);
    let n: Vec<F> = (0..1 << 14).map(|q| c[0] * t[0][q] + c[1] * t[1][q] + c[2] * t[2][q]).collect();
    assert_eq!(F8::unpack(&triple::right_gates(&words, &bits, &c), triple::GATES), n[..triple::GATES]);
    let l = triple::left_gates([c[0], c[1], c[2]], &lo, &hi);
    let sum = |f: &dyn Fn(usize) -> F| (0..1 << 14).fold(F::ZERO, |s, i| s + f(i));
    assert_eq!(sum(&|q| n[q] * lo[q & 63] * hi[q >> 6]), sum(&|y| l[y] * words[y & 255] * bits[y >> 8]));
    let (m, rows) = (right([c[0], c[1], c[2]], &bits, &words), v(7, 1 << 14));
    let l = [0, 1, 2].map(|k| left(k, &rows));
    assert_eq!(dot(&m, &rows), sum(&|y| (c[0] * l[0][y] + c[1] * l[1][y] + c[2] * l[2][y]) * words[y & 255] * bits[y >> 8]));
    // a filled block meets its gates and computes BLAKE3
    let mut z = prg(&[6; 4], 0, 256);
    z[167] = LF | 1 << 56;
    triple::fill(&mut z);
    let o = compress64(z[176..180].try_into().unwrap(), z[168..176].try_into().unwrap(), z[166], LF);
    assert_eq!((&z[184..188], &z[190..194]), (&o[0][..], &o[1][..]));
    let t = triple::apply(|y| z[y & 255] >> (y >> 8) & 1, |a, b| a ^ b);
    assert!((0..1 << 14).all(|g| t[0][g] & t[1][g] == t[2][g]));
}
