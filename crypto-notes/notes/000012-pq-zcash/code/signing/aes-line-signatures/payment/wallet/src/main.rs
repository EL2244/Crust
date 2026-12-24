//! Proves one payment with two inputs and two outputs, and prints the size of its circuit and proof.
//! wallet_proof SCHEME SIGNERS [RUNS], where SCHEME is four, four-fold, three, three-fold, preimage, hypertree or pad=CALLS,PRODUCTS,DOTS,WORDS.
//! With RUNS, it also prints the median times of that many runs. Keys, notes and the prover's seed are fixed.
//! wallet_proof forge tries payments that lack a signature.
use auth::*;
use base::*;
use payment::{leaf::*, ledger::*, schedule::Params, tx::*, wallet::*};
use prover::circuit::{Cx, Shape};
use std::time::Instant;

fn signer(scheme: &str, n: usize, r: &mut Rng) -> Box<dyn Signer> {
    let line = |z, f| {
        select(Rule::Line(z, f), n);
        Box::new(LineSigner::new(z, n))
    };
    match scheme {
        "four" => line(Set::Four, Fr::Sq),
        "four-fold" => line(Set::Four, Fr::Fold),
        "three" => line(Set::Three, Fr::Sq),
        "three-fold" => line(Set::Three, Fr::Fold),
        "preimage" => {
            one_call::select(23, n);
            Box::new(one_call::Key::new(r.dg(), 23))
        }
        "hypertree" => {
            let set = || coded::Set::parse("4,11,0,0,4,75,8,0/2,10,5,5,5,5,5,5,5,5,5,5");
            coded::select(set(), n);
            Box::new(coded::Cl::new(r.dg(), set()))
        }
        _ => {
            let p: Vec<usize> = scheme.strip_prefix("pad=").unwrap().split(',').map(|x| x.parse().unwrap()).collect();
            select(Rule::Pad(p.try_into().unwrap()), n);
            Box::new(LineSigner::new(Set::Four, n))
        }
    }
}

/// The payment of the program `bench` in blake3-proof, at its smaller tree depths: notes old enough to use every lookup.
fn payment(s: &dyn Signer, r: &mut Rng) -> (Params, Wit) {
    let q = Params::tps100();
    let p = Params::new(4, 5, 7, [2, 2, 0, 0, 2, 3, 126], [q.dblk, q.depo, q.dglo, q.ddir, q.dtile]);
    let pol = s.pol();
    let mut fresh = |v| {
        let nk = r.dg();
        Coin { note: Note { a: 0, v, rcm: r.dg(), pk: pk(&nk, &pol) }, nk, pol, ..Default::default() }
    };
    let mut coins = [fresh(1_000_000), fresh(1_000_000)];
    let mut ch = Chain::new(&p, &coins.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>());
    for c in &mut coins {
        c.pos = ch.ar.outs[0].iter().find(|o| o.x == c.note.cm()).unwrap().pos;
    }
    while ch.lane_c.len() < 7 || ch.anchor().f < ch.lane_c[6].b {
        let tx = Tx { expiry: ch.tip() as u32 + 1, ..Default::default() }.encode(&p);
        ch.apply(&Ideal, &Block { txs: vec![tx], ..Default::default() }).unwrap();
    }
    let ins = coins.iter().flat_map(|c| slots(&ch, c, true, 0, &mut Log::default()).unwrap()).collect();
    let outs = (0..2).map(|_| (OutW { note: fresh(1_000_000).note, ..Default::default() }, [0; 16])).collect();
    let plan = Plan { ins, outs, memo: vec![0; 82], base: 7, k: 2, theta: coins[0].nk, pol, ctx: ch.anchor(), ..Default::default() };
    let tx = Tx { expiry: p.expiry(ch.tip() / 2 + 1), parts: vec![plan.part(&p)], ..Default::default() };
    let w = plan.wit(&p, &tx, 0, s.sign(&plan.msg(&p, &tx)));
    (p, w)
}

/// The rule of `bench S 2 2 auto`: grow the shape until the circuit fits, at a round error of 2^-132.
fn shape(p: &Params, cl: &Class, calls: usize, rows: usize) -> String {
    let mut nf = (calls + 65 + 15) / 16 * 4;
    loop {
        let nb = if nf <= 256 { 10 } else if nf <= 512 { 11 } else { 12 };
        let f = |t0, t1| format!("{nb},{rows},1,1,8,0,{nf},6,{},{t0},18,4,{},{t1},18@60", 12 + nb / 12, (nb + 2).min(13));
        let t0 = (30..64).find(|&t| Shape::parse(&f(t, 60)).bits() >= 132.).unwrap();
        let s = (15..60).map(|t| f(t0, t)).find(|s| Shape::parse(s).bits() >= 132.).unwrap();
        if std::panic::catch_unwind(|| drop(setup(p, cl, &Shape::parse(&s)))).is_ok() {
            return s;
        }
        nf += 4;
    }
}

fn median<T>(runs: usize, mut f: impl FnMut() -> T) -> (T, f64) {
    let mut out = f();
    let mut t: Vec<f64> = (0..runs).map(|_| { let t = Instant::now(); out = f(); t.elapsed().as_secs_f64() * 1e3 }).collect();
    t.sort_by(f64::total_cmp);
    (out, t.get(runs / 2).copied().unwrap_or(0.))
}

/// Each payment lacks a signature that its policy asks for. Its proof must be refused, and accepted once the named check is deleted.
fn forge() {
    struct Forger(LineSigner, Box<dyn Fn(&LineSigner, &Dg) -> AuthWit + Send + Sync>);
    impl Signer for Forger {
        fn pol(&self) -> Dg { self.0.pol() }
        fn hashes(&self) -> Hashes { Hashes::default() }
        fn sign(&self, m: &Dg) -> AuthWit { self.1(&self.0, m) }
    }
    for (name, z, f) in [("four", Set::Four, Fr::Sq), ("four-fold", Set::Four, Fr::Fold), ("three-fold", Set::Three, Fr::Fold)] {
        // a signature made with another key, whose challenges name the policy's key
        let stranger = move |w: &mut AuthWit, i: usize, m: &Dg| { set_hints(vec![("ls.akv", [w.leaf.aka, w.leaf.akb][i].to_vec())]); w.sig[i] = one_call::pack(&line::line::sign(z, &line::line::gen(z, &[9]), m)); set_hints(vec![]) };
        let cases: [(&str, usize, usize, &str, Box<dyn Fn(&LineSigner, &Dg) -> AuthWit + Send + Sync>); 5] = [
            ("honest", 2, 2, "", Box::new(|s, m| s.sign(m))),
            ("one of two keys, in the circuit for one signer", 2, 1, "auth.one_same", Box::new(|s, m| s.sign(m))),
            ("a stranger signs for the first key", 2, 2, "ls.ak", Box::new(move |s, m| { let mut w = s.sign(m); stranger(&mut w, 0, m); w })),
            ("a stranger signs for the second key", 2, 2, "ls.ak", Box::new(move |s, m| { let mut w = s.sign(m); stranger(&mut w, 1, m); w })),
            ("signatures on another message", 1, 1, "", Box::new(|s, _| s.sign(&[7; 4]))),
        ];
        for (what, keys, signers, check, sign) in cases {
            select(Rule::Line(z, f), signers);
            let (p, w) = payment(&Forger(LineSigner::new(z, keys), sign), &mut Rng::new(1));
            let holds = || {
                let cl = Class { ins: 2, outs: 2, bus: false };
                let ci = setup(&p, &cl, &Shape::parse("11,56,1,1,8,0,300,6,12,44,18,4,13,25,18@60")).0;
                let proof = |i| { let wt = witness(&p, &cl, &ci, &w).0; let x = wt.x; prover::prove::prove_dbg(&ci, &ci.vk, wt, &[i; 4], false, &mut Default::default()).map(|y| (x, y)) };
                (0..8).find_map(proof).is_some_and(|(x, y)| prover::verify::verify(&ci, &x, &y).0)
            };
            let (ok, cut) = (holds(), without(&[check], holds));
            println!("{name}, {what}: accepted {ok}{}", if check.is_empty() { String::new() } else { format!(", without {check} {cut}") });
            assert!(ok == (what == "honest") && (check.is_empty() || cut));
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "forge" {
        return forge();
    }
    let (n, runs) = (a[2].parse().unwrap(), a.get(3).map_or(0, |x| x.parse().unwrap()));
    let mut r = Rng::new(1);
    let s = signer(&a[1], n, &mut r);
    let (p, w) = payment(&*s, &mut r);
    let cl = Class { ins: 2, outs: 2, bus: false };
    let mut c = Cx::native();
    leaf(&mut c, &p, &cl, &w);
    assert!(c.ok, "{:?}", failed());
    let mut seed = 0;
    let mut prove = |ci: &prover::circuit::Circuit| loop {
        seed += 1;
        let wt = witness(&p, &cl, ci, &w).0;
        let x = wt.x;
        if let Some(y) = prover::prove::prove(ci, &ci.vk, wt, &[seed, 1, 1, 1], false) {
            break (x, y);
        }
    };
    // More rows give a block more room for field work. Take the number that is cheapest to verify.
    std::panic::set_hook(Box::new(|_| ()));
    // The other two signatures keep the shapes of their own pages, with room for 14 more calls.
    let slack = if a[1] == "preimage" || a[1] == "hypertree" { 14 } else { 0 };
    let shapes: Vec<String> = (50..=56).map(|rows| shape(&p, &cl, c.n.hash + slack, rows)).collect();
    let _ = std::panic::take_hook();
    let best = shapes.iter().min_by_key(|s| {
        let ci = setup(&p, &cl, &Shape::parse(s)).0;
        let (x, pr) = prove(&ci);
        prover::verify::verify(&ci, &x, &pr).1.hash
    });
    let sh = Shape::parse(best.unwrap());
    let (ci, count, _) = setup(&p, &cl, &sh);
    let ((x, pr), tp) = median(runs, || prove(&ci));
    let ((ok, vc), tv) = median(runs, || prover::verify::verify(&ci, &x, &pr));
    assert!(ok);
    print!("{} x{n}: calls {}, products {}, dots {}, words {}; shape {} ({:.1} bits); proof {:.0} kB, calls to verify {}",
        a[1], count.hash, count.mul, count.dot, count.aux, best.unwrap(), sh.bits(), pr.len() as f64 * 8e-3, vc.hash);
    if runs > 0 {
        print!("; prove {tp:.0} ms, verify {tv:.1} ms");
    }
    println!();
}
