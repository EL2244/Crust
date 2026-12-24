mod adder;
mod attacks;
mod field;
mod keccak;
mod keccak_rounds;
mod proof;
mod scheme;
mod xoofff;
use crate::{field::*, keccak::*, scheme::*};
use std::time::Instant;

/// k honest parties in roster order, their first flow and the public balance.
pub struct World {
    pub parties: Vec<Party>,
    pub seeds: Vec<Vec<u8>>,
    pub roster: Vec<Vec<u8>>,
    pub keys: Vec<Vec<u8>>,
    pub flow: Flow,
    pub total: i128,
}

impl World {
    pub fn new(p: &Params, k: usize, session: u64) -> World {
        let mut x: Vec<(Party, Vec<u8>)> = (0..k as u64)
            .map(|i| {
                let seed = h(24, "seed", &[&session.to_le_bytes(), &i.to_le_bytes()], 40);
                let v = (u64le(&seed[32..]) as i64) >> 12;
                (advert(p, &seed[..32], 0, v), seed[..32].to_vec())
            })
            .collect();
        x.sort_by(|a, b| a.0.cv.cmp(&b.0.cv));
        let (parties, seeds): (Vec<Party>, Vec<Vec<u8>>) = x.into_iter().unzip();
        let roster: Vec<_> = parties.iter().map(|s| s.cv.clone()).collect();
        let keys: Vec<_> = parties.iter().map(|s| s.pk.clone()).collect();
        let flow = (0..k).map(|i| flow1(p, &parties[i], &roster, &keys, i).unwrap().0).collect();
        let total = parties.iter().map(|s| s.v as i128).sum();
        World { parties, seeds, roster, keys, flow, total }
    }

    /// The answer of party i to the given flow, with the message "m".
    pub fn answer(&self, p: &Params, flow: &Flow, i: usize, run: Run) -> Option<Answer> {
        let incoming: Vec<_> = flow.iter().map(|r| r[i].clone()).collect();
        let (seed, v) = (&self.seeds[i], self.parties[i].v);
        resp(p, seed, 0, v, &self.roster, &self.keys, i, &table(p, flow), &incoming, self.total, b"m", run)
    }
}

fn known_answers() {
    use shake::{ExtendableOutput, Update, XofReader};
    let m: Vec<u8> = (0..400).map(|i| i as u8).collect();
    let mut s = shake::Shake128::default();
    s.update(&m);
    let mut o = vec![0; 500];
    s.finalize_xof().read(&mut o);
    println!("24 rounds equal SHAKE128: {}", o == xof(24, 0x1f, &m, 500));
    let rfc = [0x1e, 0x41, 0x5f, 0x1c, 0x59, 0x83, 0xaf, 0xf2];
    println!("12 rounds give the first vector of RFC 9861 for TurboSHAKE128: {}", xof(12, 0x1f, &[], 8) == rfc);
    let (key, label) = (u128le(&m), &m[50..82]);
    let mut x = ::xoofff::Xoofff::new(&m[..16]);
    x.absorb(label);
    x.finalize(0, 0, 0);
    let mut o = vec![0; 480];
    x.squeeze(&mut o);
    println!("G of X8 equals Xoofff: {}", o == pack_bits(&Params::new("X8", "s").generator(2, key, label, 3840).0));
    for g in ["S16", "S32", "T16"] {
        let p = Params::new(g, "s");
        let want = xof(p.v.nr, 0x1f, &[&m[..16], &2u64.to_le_bytes(), label].concat(), 504);
        println!("G of {g} equals the XOF on 56 bytes: {}", pack_bits(&p.generator(2, key, label, 4032).0) == want);
    }
    attacks::adder_tests();
}

/// Closes sessions of k parties until there are at least n answers. Prints sizes or times, per party.
fn bench(p: &Params, k: usize, n: usize, times: bool) {
    let (mut t_resp, mut t_ver, mut c_resp, mut c_ver, mut muls) = (0., 0., 0, 0, 0);
    let (mut sigma, mut answer) = (0, 0);
    let sessions = n.div_ceil(k);
    for session in 1..=sessions as u64 {
        let w = World::new(p, k, session);
        assert!(w.parties.iter().all(|s| early(p, &s.cv, s.s, s.s2, s.v)));
        let tb = table(p, &w.flow);
        let mut answers = vec![];
        for i in 0..k {
            let incoming: Vec<_> = w.flow.iter().map(|r| r[i].clone()).collect();
            let (t0, c0) = (Instant::now(), perms());
            let a =
                resp(p, &w.seeds[i], 0, w.parties[i].v, &w.roster, &w.keys, i, &tb, &incoming, w.total, b"m", BUILD);
            t_resp += t0.elapsed().as_secs_f64();
            c_resp += perms() - c0;
            answers.push(a.unwrap());
        }
        let sg = close(p, &w.roster, &flow_digest(p, &tb), w.total, b"m", &answers);
        let (t0, c0, m0) = (Instant::now(), perms(), MULS.get());
        assert!(ver(p, &w.roster, w.total, b"m", &sg));
        t_ver += t0.elapsed().as_secs_f64();
        c_ver += perms() - c0;
        muls += MULS.get() - m0;
        (sigma, answer) = (sg.len().div_ceil(k), answers[0].len());
    }
    let n = (sessions * k) as u64;
    if times {
        println!("{} {k} {:.1} {:.1}", p.name, 1e3 * t_resp / n as f64, 1e3 * t_ver / n as f64);
    } else {
        let (l, cv, posts) = (p.witness_bits(k), p.db / 8 + 32, (CT + 24) * (k - 1));
        let muls = if cfg!(feature = "count") { format!(" {}", muls / n) } else { String::new() };
        println!("{} {k} {l} {cv} {sigma} {answer} {posts} {} {}{muls}", p.name, c_resp / n, c_ver / n);
    }
}

const USAGE: &str = "kat | attacks SET | sizes SETS TREES KS ANSWERS | times SETS TREES KS ANSWERS";

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match (a.get(1).map_or("", |x| x), a.len()) {
        ("kat", 2) => known_answers(),
        ("attacks", 3) => attacks::run(&Params::new(&a[2], "s")),
        (mode @ ("sizes" | "times"), 6) => {
            let times = mode == "times";
            let sizes = "set k witness advert sigma answer posts calls-to-answer calls-to-verify";
            println!("{}", if times { "set k ms-to-answer ms-to-verify" } else { sizes });
            for g in a[2].split(',') {
                for trees in a[3].split(',') {
                    for k in a[4].split(',') {
                        bench(&Params::new(g, trees), k.parse().unwrap(), a[5].parse().unwrap(), times);
                    }
                }
            }
        }
        _ => {
            eprintln!("usage: {USAGE}");
            std::process::exit(2)
        }
    }
}
