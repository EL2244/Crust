use super::Instructions::{Avx2, Avx512};
use super::*;
use crate::bgv::{Automorphism, PRIMES};
use crate::parallel::*;
use crate::testing::Rng;

/// The three rings that the engine takes.
const SHAPES: [&[usize]; 3] = [&[], &[7, 11], &[5, 7, 11]];

/// Further primes of the same form, at sizes that the chain lacks.
const MORE: [u64; 10] = [
    82_790_401,
    83_776_001,
    84_958_721,
    1_072_727_041,
    1_072_135_681,
    66_823_681,
    68_400_641,
    12_812_801,
    12_418_561,
    25_231_361,
];

thread_local! {
    /// The instructions of the last kernel that this thread asked for by Kernel::on.
    pub static LAST: std::cell::Cell<Option<Instructions>> = const { std::cell::Cell::new(None) };
}

fn words(odd: &[usize]) -> usize {
    odd.iter().fold(ROW, |n, r| n * (r - 1))
}

/// How a test fills its inputs.
#[derive(Clone, Copy, Debug)]
enum Fill {
    Random(u64),
    /// Each word is near 0, near p/2 or near p, in runs that line up with the vectors and with the rows.
    Extreme(usize),
}

fn residues(fill: Fill, r: &mut Rng, p: u64, count: usize) -> Vec<u32> {
    let word = |i: usize| match fill {
        Fill::Random(_) => r.below(p),
        Fill::Extreme(run) => [p - 1, p / 2, p / 2 + 1, 0, p - 1][i / run % 5],
    };
    (0..count).map(word).map(|x| x as u32).collect()
}

fn slices(list: &[Vec<u32>]) -> Vec<&[u32]> {
    list.iter().map(|x| &x[..]).collect()
}

#[test]
fn slots_are_values_at_the_roots() {
    for (odd, p) in SHAPES.into_iter().flat_map(|odd| [0, 9, 19, 33].map(|i| (odd, PRIMES[i]))) {
        let (t, x) = (Tables::new(odd, p), residues(Fill::Random(0), &mut Rng(p), p, words(odd)));
        let value = |j: usize, psi: u64| {
            let term = |n: usize| {
                let (mut stride, mut a) =
                    (x.len() / ROW, powm(psi, (exponent(j % ROW) * (n % ROW)) as u64, p));
                for (&r, &omega) in odd.iter().zip(&t.omega) {
                    stride /= r - 1;
                    let e = power_of_generator(r, j / ROW / stride % (r - 1) + n / ROW / stride % (r - 1));
                    a = mulm(a, powm(omega, e as u64, p), p);
                }
                mulm(a, x[n] as u64, p)
            };
            (0..x.len()).fold(0, |sum, n| (sum + term(n)) % p) as u32
        };
        let (kernel, mut slots) = (Portable::new(odd, p), x.clone());
        kernel.ntt(&mut slots);
        for j in [0, 77, x.len() - 1] {
            assert_eq!(slots[j], value(j, t.psi));
        }
        assert_ne!(slots[77], value(77, powm(t.psi, 3, p)), "control: another root gives another value");
        kernel.intt(&mut slots, 1);
        assert!(slots == x);
    }
}

/// Calls that write to three lists of words.
type Step<'a> = &'a dyn Fn(&mut [u32], &mut [u32], &mut [u32]);

/// The outputs of all calls that take any ring.
fn general_calls(k: &Kernel, odd: &[usize], fill: Fill) -> Vec<u32> {
    let (p, n, seed) = (k.p(), words(odd), if let Fill::Random(seed) = fill { seed } else { 0 });
    let v = Vec::from_iter((0..12).map(|j| residues(fill, &mut Rng(seed + j), p, n)));
    let list = |first: usize, count: usize| Vec::from_iter((0..count).map(|j| &v[(first + j) % 12][..]));
    // The scalar whose centred form is the largest.
    let (most, mut out) = (mulm(p / 2, invm(k.r(), p), p), vec![]);
    let mut step = |f: Step| {
        let [mut a, mut b, mut c] = [0, 1, 2].map(|j| v[j].clone());
        f(&mut a, &mut b, &mut c);
        out.extend([a, b, c].concat());
    };
    step(&|a, b, c| (k.ntt(a), k.intt(b, 12_345), k.intt(c, most)).0);
    step(&|a, b, c| (k.mul(a, &v[3], &v[4]), k.mac(b, &v[3], &v[4]), k.smul(c, u64::MAX)).0);
    step(&|a, b, c| (k.add(a, &v[4]), k.sub(b, &v[4]), k.smul(c, most)).0);
    for terms in [1, 8, 9, 16, 17, 48] {
        step(&|a, b, _| {
            k.dot2(&mut a[..ROW], &mut b[..ROW], &list(0, terms), &list(1, terms), &list(2, terms))
        });
        step(&|a, b, _| {
            k.lincomb(&mut a[..ROW], &list(0, terms), &vec![most; terms]);
            k.lincomb_strided(&mut b[..64], &v[5], 3, &vec![p - most; terms]);
        });
    }
    let signed = Vec::from_iter(v.concat().iter().map(|&x| centred(x as u64, p)));
    let lines = signed.as_chunks::<16>().0;
    for (terms, places) in [(1, 2), (12, 3), (lines.len().min(800) / 16, 1)] {
        let (d, pairs) = (&lines.as_chunks().0[..terms], &lines.as_chunks().0[5..][..terms * places]);
        step(&|a, _, _| {
            k.line_products(
                &mut a.as_chunks_mut().0.as_chunks_mut().0[..places.min(n / ROW)],
                d,
                &pairs[..terms * places.min(n / ROW)],
            )
        });
    }
    for terms in 1..=4 {
        let (x, y) = ([&list(3, terms)[..], &list(5, terms)], [&list(7, terms)[..], &list(9, terms)]);
        step(&|a, b, c| k.tensor(Some([a, b]), c, x, y, (terms % 2 == 0).then(|| [&v[4][..], &v[6]]), most));
        step(&|a, _, _| k.tensor(None, a, x, y, None, p - most));
    }
    for (n, m) in [(16, 7), (8, 7), (7, 7), (7, 1)] {
        let scalars =
            Vec::from_iter((0..(m + 1) * (n + 1)).map(|j| if j % 3 == 0 { p - most } else { most }));
        step(&|a, b, c| {
            k.leaf_products(
                &mut [[a, b, c]],
                [&list(0, n), &list(1, n)],
                [&list(2, m), &list(3, m)],
                &scalars,
            )
        });
    }
    assert!(out.iter().all(|&x| (x as u64) < p));
    out
}

/// The outputs of the calls of a key switch on the main ring.
fn switching_calls(k: &Kernel, fill: Fill) -> Vec<u32> {
    let (p, n, mut r) =
        (k.p(), words(&[5, 7, 11]), Rng(if let Fill::Random(seed) = fill { seed } else { 0 }));
    let (most, mut out, mut digits) = (mulm(p / 2, invm(k.r(), p), p), vec![], vec![]);
    for from in [&PRIMES[..1], &PRIMES[9..18], &PRIMES[26..], &PRIMES[29..], &PRIMES[..16]] {
        // Signed words of size up to their primes.
        let word = |q: u64, x: u32| (2 * x + 1).wrapping_sub(q as u32);
        let digit = Vec::from_iter(
            from.iter()
                .map(|&q| Vec::from_iter(residues(fill, &mut r, q, n).into_iter().map(|x| word(q, x)))),
        );
        let (mut exact, mut lazy) = (vec![0; n], vec![0; n]);
        k.extend(&mut exact, &Extension::new(from, p), &slices(&digit), true);
        k.extend(&mut lazy, &Extension::new(from, p), &slices(&digit), false);
        out.extend(exact);
        digits.push(lazy);
    }
    let key = Vec::from_iter(residues(fill, &mut r, p, n).iter().map(|&x| centred(x as u64, p)));
    let own = residues(fill, &mut r, p, n);
    for count in [0, 1, 7] {
        let keyed = Vec::from_iter((0..count).map(|g| {
            (if g == 3 { Term::Slots(&own) } else { Term::Extended(&digits[g % 5]) }, [&key[..], &key])
        }));
        let [mut a, mut b] = [(); 2].map(|()| residues(fill, &mut r, p, n));
        k.accumulate(
            [&mut a, &mut b],
            [Some(most), None],
            &keyed,
            most,
            [Some((Term::Extended(&digits[1]), most)), None],
        );
        out.extend([a, b].concat());
    }
    for map in [[5, 0, 0, 0], [511, 2, 3, 5], [257, 0, 1, 0], [1, 0, 0, 1]] {
        let mut image = vec![0; n];
        k.permute(&mut image, &residues(Fill::Random(0), &mut r, p, n), Automorphism::new(map).map());
        out.extend(image);
    }
    assert!(out.iter().all(|&x| (x as u64) < p));
    out
}

#[test]
fn all_kernels_give_equal_words() {
    // Each kernel that this build and processor have is compared; the count guards against comparing none.
    let present = [Avx2, Avx512].into_iter().filter(|&on| Kernel::on(on, &[], PRIMES[0]).is_some()).count();
    #[cfg(all(feature = "simd", target_arch = "x86_64"))]
    assert_eq!(
        present,
        crate::kernel::lanes::Avx2::detected() as usize + crate::kernel::lanes::Avx512::detected() as usize
    );
    eprintln!("compared {present} wide kernels with the portable one");
    // The further primes serve one row and the main ring alone.
    Vec::from_iter(PRIMES.into_iter().chain(MORE)).par_iter().for_each(|&p| {
        let shapes = SHAPES.iter().filter(|odd| odd.len() != 2 || PRIMES.contains(&p));
        for (odd, fill) in shapes.flat_map(|odd| [1, 16, 256].map(|run| (odd, Fill::Extreme(run)))) {
            let want = general_calls(&Kernel::pick(true, odd, p), odd, fill);
            for wide in [Avx2, Avx512].into_iter().filter_map(|on| Kernel::on(on, odd, p)) {
                assert!(general_calls(&wide, odd, fill) == want, "{odd:?} at {p} with {fill:?}");
            }
        }
        for fill in [Fill::Random(1), Fill::Extreme(1), Fill::Extreme(128), Fill::Extreme(1 << 20)] {
            let portable = Kernel::pick(true, &[5, 7, 11], p);
            let want = [general_calls(&portable, &[5, 7, 11], fill), switching_calls(&portable, fill)];
            for wide in [Avx2, Avx512].into_iter().filter_map(|on| Kernel::on(on, &[5, 7, 11], p)) {
                assert!(general_calls(&wide, &[5, 7, 11], fill) == want[0], "{p} with {fill:?}");
                assert!(switching_calls(&wide, fill) == want[1], "switching at {p} with {fill:?}");
            }
        }
    });
    let kernel = Kernel::new(&[], PRIMES[0]);
    assert!(
        general_calls(&kernel, &[], Fill::Random(1)) != general_calls(&kernel, &[], Fill::Random(2)),
        "control"
    );
}

/// The most by which a centred word passes p/2 in size. The quotient reads the high half of a word alone, so the
/// least and the largest low half under each high half give the extremes over all words.
#[cfg(all(feature = "simd", target_arch = "x86_64"))]
#[allow(unsafe_code)]
fn most_past_half<V: Lanes>(p: i64) -> i64 {
    let x =
        Vec::from_iter((0..1 << 18).map(|i: u32| i >> 2 << 16 | [0, 0x7fff, 0x8000, 0xffff][i as usize % 4]));
    let mut y = x.clone();
    let centre = |y: &mut V::Words| V::load(y).centre(V::each(p as u32), V::reciprocal(p as u32)).store(y);
    assert!(V::detected());
    // SAFETY: the processor has the instructions.
    unsafe { V::run(|| V::view_mut(&mut y).iter_mut().for_each(centre)) };
    let (x, y) = (x.iter().map(|&x| x as i32 as i64), y.iter().map(|&y| y as i32 as i64));
    assert!(x.zip(y.clone()).all(|(x, y)| (x - y) % p == 0), "{p}");
    y.map(|y| y.abs() - p / 2).max().unwrap()
}

#[cfg(all(feature = "simd", target_arch = "x86_64"))]
#[test]
fn centred_words_keep_their_bound() {
    let ends = (20..=30).flat_map(|b| [(1 << (b - 1)) + 1, (1 << b) - 1, (1 << b) - (1 << (b - 15)) + 1]);
    let all = Vec::from_iter(PRIMES.into_iter().chain(MORE).chain(ends).map(|p: u64| p as i64));
    let mut past = vec![];
    if lanes::Avx2::detected() {
        past.extend(all.iter().map(|&p| most_past_half::<lanes::Avx2>(p)));
    }
    if lanes::Avx512::detected() {
        past.extend(all.iter().map(|&p| most_past_half::<lanes::Avx512>(p)));
    }
    assert!(past.iter().all(|&past| (past as f64) < wide::CENTRED));
    assert!(
        past.is_empty() || past.iter().any(|&past| past as f64 > wide::CENTRED / 2.0),
        "control: half of the room does not serve"
    );
}

#[test]
fn an_extension_gives_the_integer_of_the_digit() {
    let (from, q) = (&PRIMES[..3], PRIMES[30]);
    let (kernel, n) = (Portable::new(&[5, 7, 11], q), words(&[5, 7, 11]));
    let y = [5i64, -7, -(from[2] as i64)];
    let but = |i: usize| from.iter().map(|&p| p as i128).product::<i128>() / from[i] as i128;
    let value = (0..3).map(|i| y[i] as i128 * but(i)).sum::<i128>().rem_euclid(q as i128) as u64;
    let mut out = vec![0; n];
    kernel.extend(&mut out, &Extension::new(from, q), &slices(&y.map(|y| vec![y as u32; n])), true);
    kernel.intt(&mut out, invm(kernel.r(), q));
    assert!(out.iter().all(|&x| x as u64 == value));
}
