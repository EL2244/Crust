//! The calls that compiled.py builds in several ways and watches. The variable CALL names the call and KEY numbers
//! its secret, which is marked for ct.sh. A traced call ends at the function done.
use mldsa::ring::{SignedPoly, centred};
use mldsa::{Set, Xof, encode, sample};
use std::hint::black_box;
use std::time::Instant;

type Vector = [SignedPoly; 5];
type Sums = [i64; 256];
const SET: Set = Set::MlDsa65;

fn bytes<const N: usize>(purpose: &str, number: u64) -> [u8; N] {
    let mut out = [0; N];
    Xof::shake256().with(purpose.as_bytes()).with(&number.to_le_bytes()).finish().squeeze(&mut out);
    out
}

fn keys(seed: &[u8; 32]) -> Vec<u8> {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, seed, &mut pk, &mut sk));
    ct::open_slice(&pk);
    sk
}

/// The vector s1 of a stock key.
fn short(number: u64) -> Vector {
    let s1 = encode::sk_decode(SET, &keys(&bytes("key", number))).s1;
    std::array::from_fn(|i| centred(&s1[i]))
}

/// A vector as long as a response.
fn long(number: u64) -> Vector {
    let mut y = [[0; 256]; mldsa::MAX_L];
    sample::expand_mask(SET, &bytes("mask", number), 0, &mut y);
    std::array::from_fn(|i| centred(&y[i]))
}

/// All ones if a is below b.
fn below(a: i32, b: i32) -> i32 {
    a.wrapping_sub(b) >> 31
}

fn size(x: i32) -> i32 {
    (x ^ (x >> 31)).wrapping_sub(x >> 31)
}

/// The infinity norm over an iterator with a closure, a form that the translators do not take.
#[inline(never)]
fn norm_iterator(v: &Vector) -> i32 {
    let mut m = 0;
    for x in v.iter().flat_map(|p| *p) {
        m ^= (m ^ size(x)) & below(m, size(x));
    }
    m
}

/// The same by index, as code that translates is written.
#[inline(never)]
fn norm_index(v: &Vector) -> i32 {
    let mut m = 0;
    for i in 0..5 {
        for j in 0..256 {
            m ^= (m ^ size(v[i][j])) & below(m, size(v[i][j]));
        }
    }
    m
}

/// The same with a barrier on the mask.
#[inline(never)]
fn norm_barrier(v: &Vector) -> i32 {
    let mut m = 0;
    for i in 0..5 {
        for j in 0..256 {
            m ^= (m ^ size(v[i][j])) & black_box(below(m, size(v[i][j])));
        }
    }
    m
}

/// The whole number nearest to 2^30 cos(pi j / 256), plus a shift.
const fn cosines(shift: i64) -> [i64; 512] {
    const FIRST: i128 = 1_152_834_691_737_939_372;
    let (mut table, mut last, mut this, mut j) = ([0; 512], FIRST, 1 << 60, 0);
    while j < 512 {
        table[j] = ((this + (1 << 29)) >> 30) as i64 + shift;
        (last, this, j) = (this, ((FIRST * this) >> 59) - last, j + 1);
    }
    table
}

static NEAR: [i64; 512] = cosines(0);
static UP: [i64; 512] = cosines(1);
static DOWN: [i64; 512] = cosines(-1);

/// The autocorrelation a_k of s1, the sum of the inner products of its polynomials s with X^k s.
fn autocorrelation(s1: &Vector) -> Sums {
    let turned =
        |p: &SignedPoly, i: usize, k: usize| if i >= k { p[i - k] } else { p[i + 256 - k].wrapping_neg() };
    let inner = |p: &SignedPoly, k: usize| {
        (0..256).fold(0i32, |t, i| t.wrapping_add(p[i].wrapping_mul(turned(p, i, k))))
    };
    std::array::from_fn(|k| s1.iter().fold(0i64, |t, p| t.wrapping_add(inner(p, k) as i64)))
}

/// Bounds in integers on the power spectrum of s1, as a test on keys forms them. The sum U_m takes a_k times the cosine
/// at k (2 m + 1), rounded up if a_k is not negative and down if it is, so that U_m lies above the true sum.
#[inline(always)]
fn bound(a: &Sums, term: impl Fn(i64, usize) -> i64) -> Sums {
    let mut u = [0i64; 256];
    for m in 0..256 {
        for k in 1..256 {
            u[m] = u[m].wrapping_add(term(a[k], k * (2 * m + 1) % 512));
        }
    }
    u
}

/// One table, and the size of a_k.
#[inline(never)]
fn bound_one(a: &Sums) -> Sums {
    bound(a, |x, j| x.wrapping_mul(NEAR[j]).wrapping_add((x ^ (x >> 63)).wrapping_sub(x >> 63)))
}

/// Both entries are read, and a mask keeps one.
#[inline(never)]
fn bound_mask(a: &Sums) -> Sums {
    bound(a, |x, j| x.wrapping_mul((UP[j] & !(x >> 63)) | (DOWN[j] & (x >> 63))))
}

/// The same with a barrier on the mask.
#[inline(never)]
fn bound_barrier(a: &Sums) -> Sums {
    bound(a, |x, j| {
        let negative = black_box(x >> 63);
        x.wrapping_mul((UP[j] & !negative) | (DOWN[j] & negative))
    })
}

/// A branch picks the table.
#[inline(never)]
fn bound_branch(a: &Sums) -> Sums {
    bound(a, |x, j| x.wrapping_mul(if x < 0 { black_box(DOWN[j]) } else { UP[j] }))
}

/// Takes b in place of a under a mask that is the same for all coefficients.
#[inline(always)]
fn take(a: &mut SignedPoly, b: &SignedPoly, mask: i32) {
    for j in 0..256 {
        a[j] = (b[j] & mask) | (a[j] & !mask);
    }
}

#[inline(never)]
fn take_mask(v: &mut Vector) -> i32 {
    let (other, mask) = (v[1], (v[2][0] & 1).wrapping_neg());
    take(&mut v[0], &other, mask);
    v[0][0]
}

#[inline(never)]
fn take_barrier(v: &mut Vector) -> i32 {
    let (other, mask) = (v[1], black_box((v[2][0] & 1).wrapping_neg()));
    take(&mut v[0], &other, mask);
    v[0][0]
}

#[inline(never)]
fn done(value: i64) {
    println!("{}", ct::open(value));
}

/// The largest value of Welch's t between the times on one fixed input and on other keys, over six cuts of the
/// slowest calls. Both kinds of input lie mixed in one list, and each is copied to one place before its call.
fn timed(form: fn(&Sums) -> Sums, fixed: Sums, calls: usize) -> f64 {
    let kinds: [u8; 1024] = bytes("kinds", 0);
    let input = |i: usize| if kinds[i] & 1 == 0 { fixed } else { autocorrelation(&short(1 + i as u64)) };
    let inputs: Vec<_> = (0..1024).map(input).collect();
    let mut times: Vec<(f64, usize)> = (0..calls)
        .map(|n| {
            let input = black_box(inputs[n % 1024]);
            let start = Instant::now();
            black_box(form(&input));
            (start.elapsed().as_nanos() as f64, (kinds[n % 1024] & 1) as usize)
        })
        .collect();
    times.sort_by(|a, b| a.0.total_cmp(&b.0));
    let welch = |kept: &[(f64, usize)]| {
        let [a, b] = [0, 1].map(|kind| {
            let of: Vec<f64> = kept.iter().filter(|x| x.1 == kind).map(|x| x.0).collect();
            let (n, mean) = (of.len() as f64, of.iter().sum::<f64>() / of.len() as f64);
            (mean, of.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / (n * (n - 1.0)))
        });
        (a.0 - b.0).abs() / (a.1 + b.1).sqrt()
    };
    [100, 99, 95, 90, 75, 50].map(|cut| welch(&times[..calls * cut / 100])).into_iter().fold(0.0, f64::max)
}

/// The scores of moulin-core, on a commitment that is marked as secret.
fn scores(number: u64) -> u32 {
    let table = moulin_core::pick::OffsetTable::new(&moulin_core::fips::Matrix::expand(&[1; 32]));
    let w: [u8; 3072] = ct::secret(bytes("commitment", number));
    let w: Vec<u16> = w.chunks(2).map(|b| u16::from_le_bytes([b[0], b[1] & 63])).collect();
    moulin_core::pick::scores(&table, 122, &w)[0]
}

/// Key generation and ten signatures of common/mldsa.
fn stock(number: u64) -> usize {
    let key = mldsa::SigningKey::expand(SET, &keys(&ct::secret(bytes("key", number)))).expect("a key");
    let mut sig = vec![0; SET.sig_len()];
    (0..10).filter(|&i| key.sign(b"", b"m", &ct::secret(bytes("rnd", i)), &mut sig)).count()
}

/// The repaired step of reshare-leak, on secret pads.
fn remainder(number: u64) -> u64 {
    let pads = u32::from_le_bytes(ct::secret(bytes("pads", number)));
    reshare_leak::receive::receive_fixed(black_box(12345), pads as u64, 2).expect("a word in range")
}

fn main() {
    let number = std::env::var("KEY").map_or(0, |k| k.parse().expect("a number"));
    let call = std::env::var("CALL").expect("a call");
    let bounds = [bound_one, bound_mask, bound_barrier, bound_branch];
    if let Some(at) =
        ["bound_one", "bound_mask", "bound_barrier", "bound_branch"].iter().position(|x| *x == call)
    {
        return match std::env::var("TIMED").map(|k| k.parse().expect("a number")) {
            Ok(n) => println!(
                "{:.1} {:.1}",
                timed(bounds[at], autocorrelation(&short(0)), n),
                timed(bounds[at], [0; 256], n)
            ),
            Err(_) => done(bounds[at](&autocorrelation(&ct::secret(short(number))))[7]),
        };
    }
    match call.as_str() {
        "norm_iterator" => done(norm_iterator(&ct::secret(long(number))) as i64),
        "norm_index" => done(norm_index(&ct::secret(long(number))) as i64),
        "norm_barrier" => done(norm_barrier(&ct::secret(long(number))) as i64),
        "take_mask" => done(take_mask(&mut ct::secret(long(number))) as i64),
        "take_barrier" => done(take_barrier(&mut ct::secret(long(number))) as i64),
        "scores" => done(scores(number) as i64),
        "stock" => done(stock(number) as i64),
        "remainder" => done(remainder(number) as i64),
        "signs" => {
            let a = autocorrelation(&short(number));
            println!("{}", (1..128).map(|k| if a[k] < 0 { '-' } else { '+' }).collect::<String>());
        }
        "bounds" => {
            let sums = (0..1000).map(|n| autocorrelation(&short(n))).map(|a| bounds.map(|form| form(&a)));
            println!("{}", sums.filter(|u| *u == [u[0]; 4]).count());
        }
        "norms" => {
            let plain = |v: &Vector| v.iter().flatten().map(|x| x.abs()).max();
            let agree =
                |v: Vector| [norm_iterator(&v), norm_index(&v), norm_barrier(&v)].map(Some) == [plain(&v); 3];
            println!(
                "{}",
                (0..10_000).filter(|&n| agree(long(n)) && agree(long(n).map(|p| p.map(|x| x >> 17)))).count()
            );
        }
        _ => panic!("no such call"),
    }
}
