//! One choice of randomness, several nonces for the queries to level 0: can an observer tell two witnesses apart?
//! The shape is the cell's, with no grinding at level 0, so that every nonce verifies.
use prover::{circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};

/// A chain of 600 hash calls from a secret, with a constant statement.
fn circuit(c: &mut Cx, secret: u64) {
    let mut a = c.digest(&[secret, 1, 2, 3]);
    for i in 0..600 { a = c.hw(tweak(T_APP, 0, 0, i), &a); }
    let k = c.ck(5);
    c.public(1, &k);
}

/// Eliminate the first n columns, and say whether the other columns vanish in the rows that remain.
fn in_span(mut m: Vec<Vec<u64>>, n: usize) -> (usize, bool) {
    let mut r = 0;
    for c in 0..n {
        let Some(k) = (r..m.len()).find(|&k| m[k][c] != 0) else { continue };
        m.swap(r, k);
        let (v, top) = (kinv(m[r][c]), m[r].clone());
        for row in m[r + 1..].iter_mut() { let u = kmul(row[c], v); for (x, y) in row.iter_mut().zip(&top) { *x ^= kmul(u, *y); } }
        r += 1;
    }
    (m.len() - r, m[r..].iter().all(|row| row[n..].iter().all(|x| *x == 0)))
}

fn main() {
    let s = Shape::parse("10,50,1,1,8,1,224,6,12,40,0,4,11,17,8/43,351,4@1");
    let mut c = Cx::new(Mode::Setup, &s); circuit(&mut c, 0); let ci = c.finish().1.unwrap();
    let coins = |i| (prg(&[i; 4], 0, s.zb() * s.stride()), prg(&[i; 4], 1, 3 << s.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect::<Vec<_>>());
    let run = |secret: u64, r: &(Vec<u64>, Vec<F>), replay: &[u64]| {
        let mut c = Cx::new(Mode::Witness, &s); circuit(&mut c, secret);
        let mut d = Dbg { rnd: Some(r.clone()), replay: replay.to_vec(), ..Default::default() };
        (prove_dbg(&ci, &ci.vk, c.finish().0, &[1; 4], false, &mut d).unwrap(), d)
    };
    // The prover: secret 11, one choice of randomness, nonces 0 to 6.
    let (mine, theirs) = (coins(1), coins(2));
    let (first, d0) = run(11, &mine, &[]);
    let at = d0.open0.0 - 1; // the nonce is the last word before the opened columns
    let proofs: Vec<_> = (0..7).map(|nonce| {
        let mut prefix = first[..=at].to_vec(); prefix[at] = nonce;
        let (mut p, d) = run(11, &mine, &prefix); p[at] = nonce;
        assert!(verify(&ci, &[1, 5, 0, 0, 0, 0, 0, 0], &p).0);
        (p, d)
    }).collect();
    // The observer runs the prover on its guess, with randomness of its own and the proofs' challenges.
    println!("nonces, columns | from the proofs alone: equations, right guess passes, wrong guess passes | the same, given f_1");
    let guesses = [11, 22].map(|g| proofs.iter().map(|(p, _)| run(g, &theirs, p)).collect::<Vec<_>>());
    for n in 1..=7 {
        let test = |guess: &Vec<(Vec<u64>, Dbg)>| {
            let mut seen = std::collections::BTreeMap::new();
            for ((_, d), (_, e)) in proofs.iter().zip(guess).take(n) { for j in 0..d.xs.len() {
                seen.insert(d.xs[j], (0..s.rows).map(|r| d.cols[j][r] ^ e.cols[j][r]).collect::<Vec<u64>>()); } }
            // For the right guess, each row differs from the observer's by a polynomial on the 256 positions of the zone.
            let alone = in_span(seen.iter().map(|(x, u)| [tensor(*x, 8), u.clone()].concat()).collect(), 256);
            // Pads of steps 1 and 2: the true messages follow from the guess, so the pads do, and f_1 gives the folded row there.
            let ((p, d), (q, e)) = (&proofs[0], &guess[0]);
            let word = |v: &[u64], o: usize| F([v[o], v[o + 1], v[o + 2]]);
            let known: Vec<(usize, F)> = d.pads[..63 + 2 * (s.nb + 8)].iter()
                .map(|&(o, pos, _)| (pos, d.f[pos] + e.f[pos] + d.l3 * (word(p, o) + word(q, o)))).collect();
            let free: Vec<usize> = (0..256).filter(|i| known.iter().all(|k| k.0 != *i)).collect();
            assert!(free.contains(&P_STAR));
            let given = in_span(seen.iter().map(|(x, u)| { let t = tensor(*x, 8);
                let v = known.iter().fold(u.iter().zip(&d.comb).fold(F::ZERO, |a, (u, c)| a + c.mulk(*u)), |a, (pos, f)| a + f.mulk(t[*pos]));
                free.iter().map(|i| t[*i]).chain(v.0).collect() }).collect(), free.len());
            (seen.len(), alone, given)
        };
        let (right, wrong) = (test(&guesses[0]), test(&guesses[1]));
        println!("{n}, {} | {}, {}, {} | {}, {}, {}", right.0, right.1.0, right.1.1, wrong.1.1, right.2.0, right.2.1, wrong.2.1);
    }
}
