//! Assumption (D) and Theorem 11: steps replayed with some strings repeated, and a fault under repeated masks.
use crate::common::*;
use crate::view::Job;
use prover::cx::{Cx, Mode};
use prover::field::F;
use prover::hash::{blake2b, bytes_of, proof_word, Transcript};
use prover::node::{Object, Strings};
use prover::pcs::Salts;
use prover::prove::{prove, Coins};

pub fn main(c: &Chain) {
    let mut rng = Rng::new(20, 0);
    let step = |s: &Step, kids: &[&Object], x: &Strings| {
        c.sys.proofs.step(s.id, kids, &c.sys.relations.filling(&s.wit), x).unwrap()
    };
    println!(
        "words of the accumulator and of the proof that repeat: all strings again; new os2; new os1; new hw; new code digest;"
    );
    println!("another proof of the first child's statement. Then a digest of the object");
    for id in c.ids(false) {
        let (s, x) = (c.of(id, 1)[0], rng.strings());
        let a = step(s, &s.kids(), &x);
        let same = |a: &[u64], b: &[u64]| a.iter().zip(b).filter(|x| x.0 == x.1).count();
        let against = |b: Object| format!("{} {}", same(&a.acc, &b.acc), same(&a.proof, &b.proof));
        let d = rng.digest();
        let other = [
            x,
            Strings { os: [x.os[0], d], ..x },
            Strings { os: [d, x.os[1]], ..x },
            Strings { hw: d, ..x },
            Strings { code: d, ..x },
        ];
        let mut r: Vec<String> = other.iter().map(|y| against(step(s, &s.kids(), y))).collect();
        let maker =
            s.children.first().and_then(|k| c.steps.iter().find(|m| m.object == *k)).filter(|m| c.shape(m.id).zk);
        r.push(maker.map_or("-".into(), |m| {
            let copy = step(m, &m.kids(), &rng.strings());
            against(step(s, &[&[&copy], &s.kids()[1..]].concat(), &x))
        }));
        let h: String =
            bytes_of(&blake2b(0, &[&a.acc[..], &a.proof].concat()))[..8].iter().map(|b| format!("{b:02x}")).collect();
        println!("{:>5} ({} {}): {}; {h}", c.name(id), a.acc.len(), a.proof.len(), r.join("; "));
    }
    let (hk, cw) = (rng.digest(), rng.digest());
    let joint = blake2b(u64::from_le_bytes(*b"step.cw\0"), &[hk, cw].concat());
    println!(
        "(hk, cw) and the single string B(hk, cw) give the same hw: {}",
        Strings::new(&hk, Some(&cw), hk).hw == Strings::new(&joint, None, hk).hw
    );

    println!("\nlowest word of a block that the program writes; whether junk in the words below 160 changes the proof");
    for id in c.ids(true) {
        let (s, sh) = (c.of(id, 1)[0], c.shape(id));
        let (app, mut low) = (
            c.sys.relations.filling(&s.wit),
            c.frames().setup(id).0.trace.places.iter().map(|x| x & 255).min().unwrap(),
        );
        _ = app.fill_seen(&mut Cx::new(Mode::Witness, sh), &mut |x| low = low.min(x & 255));
        let (mut t, o, ok) = c.table(s, &app, &c.draws(id, &mut rng), None);
        let job = Job::new(c, (t.clone(), o, ok));
        let a = prove(job.prover, &job.key, t.clone(), Some(Coins::from_key(sh, &[1; 8])), 0);
        assert!(a.is_ok());
        (0..sh.cap()).for_each(|u| t.block_mut(u)[..160].copy_from_slice(&rng.words(160)));
        println!(
            "{:>5}: {low}, {}",
            c.name(id),
            a != prove(job.prover, &job.key, t, Some(Coins::from_key(sh, &[1; 8])), 0)
        );
    }

    // The same masks, and one bit of one salt changed.
    let s = c.of(11, 1)[0];
    let app = c.sys.relations.filling(&s.wit);
    let [job, other] = [0, 1].map(|_| Job::new(c, c.table(s, &app, &c.draws(11, &mut rng), None)));
    let (sh, salts) = (c.shape(11), rng.words(8 * 48 << 13));
    let run = |fault: u64| {
        let mut coins = Coins { salts: Salts::Tape(salts.clone()), ..Coins::from_key(sh, &[2; 8]) };
        if let Salts::Tape(t) = &mut coins.salts {
            t[8000] ^= fault;
        }
        prove(job.prover, &job.key, job.table.clone(), Some(coins), 0).unwrap()
    };
    let (p, q) = (run(0), run(1));
    let rho = |p: &[u64]| {
        let mut tr = Transcript::new(proof_word(sh.tag, job.object.rank), &job.key);
        tr.statement(&job.table.statement(sh));
        tr.absorb(&p[..66]);
        tr.challenge()
    };
    // round N1 without pads, from a guess of the table
    let bare = |j: &Job, r: F| {
        Wired::new(0).with(RHO, r).run(true, || j.prove(&[0; 64 * 208], &vec![F::ZERO; 15872], 0)).0.unwrap()
    };
    let fits = |j: &Job| {
        let (a, b) = (bare(j, rho(&p)), bare(j, rho(&q)));
        (66..255).filter(|&i| p[i] ^ q[i] == a[i] ^ b[i]).count()
    };
    println!(
        "\na fault in one salt: both proofs accepted {}, the same key {}",
        job.check(&p) && job.check(&q),
        p[4..66] == q[4..66]
    );
    println!(
        "of the 189 words of round N1, sums that the right table predicts {}, and another table {}",
        fits(&job),
        fits(&other)
    );
}
