//! Runs the search on stock signatures, and measures it against the t0 in the secret key, which the search never sees.
//! Arguments: signer (aws, fips204 or fips204-deterministic), number of the key, signatures for the search and the
//! counts, signatures for the projection, and a file for the rows near their bound.
use aws_lc_rs::encoding::AsRawBytes;
use aws_lc_rs::signature::{KeyPair, ML_DSA_65_SIGNING, PqdsaKeyPair};
use fips204::ml_dsa_65;
use fips204::traits::{KeyGen, SerDes, Signer};
use mldsa::{PublicKey, Set};
use rayon::prelude::*;
use std::io::Write;
use std::time::Instant;
use t0_recovery::{B, Certificate, K, N, Opened, Projection, Row, Search, TAU, Verdict, open};

const NEAR: i32 = 64;
const BAND: i32 = 1024;
const SIGNERS: [&str; 3] = ["aws", "fips204", "fips204-deterministic"];

#[derive(Clone)]
struct Tally {
    /// Rows by end (0 is +B) and by slack from -1 to NEAR - 1.
    ends: [[u64; NEAR as usize + 1]; 2],
    /// Rows in cell 0, and tight rows there by end.
    cell0: [u64; 3],
    /// Rows with |c t0| >= 197 + BAND; those in the band at the end where the hint is set; those at the other end;
    /// and rows of the first band with no hint or of the second with one.
    band: [u64; 4],
    hints: [u64; 56],
    /// Over signatures, given c: the sums of the mean count of hints, of P[X <= 54]/P[X <= 55] and of 1/P[X <= 55],
    /// then the largest mean and the least ratio.
    model: [f64; 5],
    /// For each complex root z of X^256 + 1, up to conjugates, the sum of that ratio times |c(z)|^2/49.
    spectrum: [f64; N / 2],
    /// Polynomial, number of the signature, slack, oriented row.
    near: Vec<(usize, u32, i32, Row)>,
}

impl Tally {
    fn new() -> Self {
        let model = [0.0, 0.0, 0.0, 0.0, 1.0];
        let (ends, spectrum) = ([[0; NEAR as usize + 1]; 2], [0.0; N / 2]);
        Self { ends, cell0: [0; 3], band: [0; 4], hints: [0; 56], model, spectrum, near: vec![] }
    }

    fn add(&mut self, number: u32, o: &Opened, t0: &[[i32; N]; K], roots: &[(f64, f64)]) {
        let mut count = 0;
        let mut mean = 0.0;
        let mut mass = [0.0; 56];
        mass[0] = 1.0;
        for i in 0..K {
            let d = o.c.times(&t0[i]);
            for j in 0..N {
                let r = o.u[i][j] - d[j];
                let (slack, end) = (B - r.abs(), (r < 0) as usize);
                if slack < NEAR {
                    self.ends[end][(slack.max(-1) + 1) as usize] += 1;
                    let row = Row::new(&o.c, j, o.u[i][j]);
                    self.near.push((i, number, slack, if r > 0 { row } else { row.negated() }));
                }
                if o.w1[i][j] == 0 {
                    self.cell0[0] += 1;
                    self.cell0[1 + end] += (slack == 0) as u64;
                }
                if d[j].abs() >= 197 + BAND {
                    self.band[0] += 1;
                    if slack < BAND {
                        let same = (r > 0) == (d[j] > 0);
                        self.band[if same { 1 } else { 2 }] += 1;
                        self.band[3] += (same != o.hint[i][j]) as u64;
                    }
                }
                count += o.hint[i][j] as usize;
                // The values of r0 that set the hint.
                let values = if d[j] > 0 { d[j] - 197 } else { -d[j] - 196 - (o.w1[i][j] == 0) as i32 };
                if values > 0 {
                    let p = values as f64 / (2 * B + 1) as f64;
                    mean += p;
                    for n in (1..56).rev() {
                        mass[n] = mass[n] * (1.0 - p) + mass[n - 1] * p;
                    }
                    mass[0] *= 1.0 - p;
                }
            }
        }
        self.hints[count] += 1;
        let all: f64 = mass.iter().sum();
        let ratio = 1.0 - mass[55] / all;
        for m in 0..N / 2 {
            let (mut re, mut im) = (0.0, 0.0);
            for k in 0..TAU {
                let root = roots[o.c.at[k] as usize * (2 * m + 1) % (2 * N)];
                (re, im) = (re + o.c.sign[k] as f64 * root.0, im + o.c.sign[k] as f64 * root.1);
            }
            self.spectrum[m] += ratio * (re * re + im * im) / TAU as f64;
        }
        let m = self.model;
        self.model = [m[0] + mean, m[1] + ratio, m[2] + 1.0 / all, m[3].max(mean), m[4].min(ratio)];
    }

    fn join(mut self, other: Self) -> Self {
        for e in 0..2 {
            for s in 0..=NEAR as usize {
                self.ends[e][s] += other.ends[e][s];
            }
        }
        self.cell0.iter_mut().zip(other.cell0).for_each(|(a, b)| *a += b);
        self.band.iter_mut().zip(other.band).for_each(|(a, b)| *a += b);
        self.hints.iter_mut().zip(other.hints).for_each(|(a, b)| *a += b);
        self.spectrum.iter_mut().zip(other.spectrum).for_each(|(a, b)| *a += b);
        let (m, n) = (self.model, other.model);
        self.model = [m[0] + n[0], m[1] + n[1], m[2] + n[2], m[3].max(n[3]), m[4].min(n[4])];
        self.near.extend(other.near);
        self
    }
}

fn word(v: &Verdict, t0: &[i32; N]) -> &'static str {
    match v {
        Verdict::Pinned(x) if **x == *t0 => "pinned",
        Verdict::Pinned(_) => "PINNED-WRONG",
        Verdict::Open => "open",
        Verdict::Broken => "broken",
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, signer, key, total, longer, path] = &args[..] else {
        panic!("arguments: signer, key, signatures for the search, signatures for the projection, file");
    };
    assert!(SIGNERS.contains(&signer.as_str()), "the signer must be one of {SIGNERS:?}");
    let (key, total, longer): (u8, usize, usize) =
        (key.parse().unwrap(), total.parse().unwrap(), longer.parse().unwrap());
    let mut file = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
    let roots: Vec<(f64, f64)> =
        (0..2 * N).map(|n| (n as f64 * std::f64::consts::PI / N as f64).sin_cos()).collect();
    let aws = PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, &[key; 32]).unwrap();
    let (pk, sk) = ml_dsa_65::KG::keygen_from_seed(&[key; 32]);
    let pk = pk.into_bytes();
    assert_eq!(aws.public_key().as_ref(), pk);
    let parts = mldsa::encode::sk_decode(Set::MlDsa65, aws.private_key().as_raw_bytes().unwrap().as_ref());
    let t0: [[i32; N]; K] = std::array::from_fn(|i| mldsa::ring::centred(&parts.t0[i]));
    let public = PublicKey::expand(Set::MlDsa65, &pk).unwrap();
    let other = ml_dsa_65::KG::keygen_from_seed(&[!key; 32]).0.into_bytes();
    let other = PublicKey::expand(Set::MlDsa65, &other).unwrap();
    let sign = |message: &[u8]| -> Vec<u8> {
        let mut sig = vec![0; 3309];
        match signer.as_str() {
            "aws" => drop(aws.sign(message, &mut sig).unwrap()),
            "fips204" => sig = sk.try_sign(message, &[]).unwrap().to_vec(),
            _ => sig = sk.try_sign_with_seed(&[0; 32], message, &[]).unwrap().to_vec(),
        }
        sig
    };
    // Six searches, then five more on polynomial 0: B + 1, B - 1, negative u of cell 0 raised by one, lowered by one,
    // and the signatures read under another key. Four are controls that must not pin. The raise breaks no row, since
    // u < 0 and |c t0| < B give r0 < B. It only takes tight rows away, so that search pins with the first or later.
    let mut searches: Vec<Search> = [B, B, B, B, B, B, B + 1, B - 1, B, B, B].map(Search::new).into();
    let mut projections: Vec<Projection> = [B, B, B, B, B, B, B + 1, B - 1].map(Projection::new).into();
    let mut tally = Tally::new();
    let (mut seen, mut most_rows) = (0, 0);
    let mut seconds = [0.0; 5];
    while seen < total.max(longer) {
        let step = if seen == 0 { 256 } else { seen.min(16384) };
        let clock = Instant::now();
        let signed: Vec<([u8; 64], Vec<u8>)> = (0..step)
            .into_par_iter()
            .map(|_| {
                let message = harness::seed::fresh();
                (message, sign(&message))
            })
            .collect();
        seconds[0] += clock.elapsed().as_secs_f64();
        let clock = Instant::now();
        let opened: Vec<Opened> = signed.par_iter().map(|(m, s)| open(&public, m, s).unwrap()).collect();
        assert!(opened.iter().all(|o| o.valid));
        seconds[1] += clock.elapsed().as_secs_f64();
        let at = |n: usize| &t0[if n < K { n } else { 0 }];
        let spent = projections.par_iter_mut().enumerate().map(|(n, p)| {
            let clock = Instant::now();
            for o in &opened {
                p.add(&o.c, &o.u[if n < K { n } else { 0 }]);
            }
            if n < K { clock.elapsed().as_secs_f64() } else { 0.0 }
        });
        seconds[4] += spent.sum::<f64>();
        let gap = |n: usize, j: usize| projections[n].point()[j] - at(n)[j] as f64;
        let squares: Vec<String> =
            (0..8).map(|n| format!("{:.4e}", (0..N).map(|j| gap(n, j).powi(2)).sum::<f64>())).collect();
        let wrong: Vec<usize> = (0..8).map(|n| (0..N).filter(|&j| gap(n, j).abs() >= 0.5).count()).collect();
        println!("projection {} wrong {wrong:?} squares [{}]", seen + step, squares.join(", "));
        if seen >= total {
            seen += step;
            continue;
        }
        let clock = Instant::now();
        let verdicts: Vec<(Verdict, f64)> = searches
            .par_iter_mut()
            .enumerate()
            .map(|(n, search)| {
                if n == 10 && seen >= 1024 {
                    return (search.verdict(), 0.0); // fed 1,024 signatures, too few to pin any key
                }
                let clock = Instant::now();
                for (o, (m, s)) in opened.iter().zip(&signed) {
                    let mut u = o.u[if n < K { n } else { 0 }];
                    for j in 0..N {
                        if (n == 8 || n == 9) && o.w1[0][j] == 0 && u[j] < 0 {
                            u[j] += if n == 8 { 1 } else { -1 };
                        }
                    }
                    if n == 10 {
                        let wrong = open(&other, m, s).unwrap();
                        assert!(!wrong.valid);
                        u = wrong.u[0];
                    }
                    search.add(&o.c, &u);
                }
                let before = search.rows().len();
                search.refine();
                let verdict = search.verdict();
                (verdict, if n < K { clock.elapsed().as_secs_f64() + before as f64 * 1e9 } else { 0.0 })
            })
            .collect();
        seconds[2] += clock.elapsed().as_secs_f64();
        seconds[3] += verdicts.iter().map(|v| v.1 % 1e9).sum::<f64>();
        most_rows = most_rows.max(verdicts.iter().map(|v| (v.1 / 1e9) as usize).sum());
        let part = opened.par_iter().enumerate().fold(Tally::new, |mut t, (n, o)| {
            t.add((seen + n + 1) as u32, o, &t0, &roots);
            t
        });
        tally = tally.join(part.reduce(Tally::new, Tally::join));
        seen += step;
        let wrong: Vec<usize> =
            (0..11).map(|n| (0..N).filter(|&j| searches[n].candidate()[j] != at(n)[j]).count()).collect();
        let error = (0..K * N)
            .fold(0.0f64, |m, n| m.max((searches[n / N].centre()[n % N] - t0[n / N][n % N] as f64).abs()));
        let words: Vec<&str> = (0..11).map(|n| word(&verdicts[n].0, at(n))).collect();
        let rows: Vec<usize> = searches.iter().map(|s| s.rows().len()).collect();
        println!("step {seen} wrong {wrong:?} error {error:.3} verdicts {words:?} rows {rows:?}");
    }
    tally.near.sort_by_key(|r| (r.0, r.1));
    let seen = tally.hints.iter().sum::<u64>();
    println!("key {key} signer {signer} signatures {seen}");
    println!("plus {:?}\nminus {:?}", tally.ends[0], tally.ends[1]);
    println!("cell0 {:?} band {:?}\nhints {:?}", tally.cell0, tally.band, tally.hints);
    let (m, n) = (tally.model, seen as f64);
    println!(
        "model mean {:.4} ratio {:.6} pass {:.6} most {:.2} least {:.4}",
        m[0] / n,
        m[1] / n,
        n / m[2],
        m[3],
        m[4]
    );
    println!(
        "seconds sign {:.1} open {:.1} search {:.1} (summed over six searches {:.1})",
        seconds[0], seconds[1], seconds[2], seconds[3]
    );
    println!("spectrum {:.4?}", tally.spectrum.map(|v| v / n));
    println!("seconds projection (summed over six polynomials) {:.1}", seconds[4]);
    println!("threads {} most rows {most_rows}", rayon::current_num_threads());
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    println!("{}", status.lines().find(|l| l.starts_with("VmHWM")).unwrap_or(""));
    for (i, number, slack, row) in &tally.near {
        file.write_all(&[*i as u8, *slack as u8]).unwrap();
        file.write_all(&number.to_le_bytes()).unwrap();
        file.write_all(&row.at).unwrap();
        file.write_all(&row.sign.map(|s| s as u8)).unwrap();
    }
    file.flush().unwrap();
    // The least count of tight rows, in order of arrival, that spans positively, and the signature that brings it.
    let least: Option<Vec<(usize, usize, u32)>> = (0..K)
        .into_par_iter()
        .map(|i| {
            let tight: Vec<_> = tally.near.iter().filter(|r| r.0 == i && r.2 == 0).collect();
            let rows: Vec<Row> = tight.iter().map(|r| r.3).collect();
            Certificate::least(&rows).map(|m| (rows.len(), m, tight[m - 1].1))
        })
        .collect();
    let least = least.expect("the tight rows of a polynomial have no certificate, so the run was too short");
    println!("least (tight rows in all, rows needed, signatures needed) {least:?}");
}
