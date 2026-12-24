//! Test vectors. Without arguments: 13 key proofs, one to a line (see README). With "keys": the derivation of the first.
use key_proof::{format::*, hash::*, signer::*};

fn main() {
    let fmt = Format::new(Chain::TEST, Shape::STANDARD);
    let h = |w: &[u64]| hex(&bytes(w));
    for i in 0..13 {
        let word = |j| fmt.chain.hash(0, &[[i, j, 0, 0]]);
        let (master, id) =
            (word(0), Account { shared: i % 2 == 1, alg: 1, label: [if i % 2 == 1 { 1 + 256 * i } else { i % 8 }, 0, 0, 0] });
        let x =
            Input { alpha: word(1), omega: word(2), f: word(3), code: word(4), noise: if i == 12 { [0; 4] } else { word(5) } };
        let sigma = child(&fmt.chain, &master);
        let (a, (u, p)) = (secret(&fmt.chain, &sigma, &id), sign(&fmt, &sigma, &id, &x).unwrap());
        let mu = mask_key(&fmt, &sigma, &id, &u, &x);
        if std::env::args().len() > 1 {
            let y = public(&fmt.chain, &sigma, &id);
            let names =
                ["chain", "program", "format", "joint 4", "joint 10", "master", "label", "sigma", "y", "code", "noise", "u"];
            let values = [
                fmt.chain.id,
                fmt.program.id(),
                fmt.id,
                fmt.joint_id(4),
                fmt.joint_id(10),
                master,
                id.label,
                sigma,
                y,
                x.code,
                x.noise,
                u,
            ];
            names.iter().zip(values).for_each(|(n, v)| println!("{n:9}{}", h(&v)));
            return println!("a        {}\nmu       {}", h(&a.concat()), h(&mu.concat()));
        }
        println!("{} {}", [a[0], a[1], x.alpha, x.f, mu[0], mu[1], x.omega, u].map(|w| h(&w)).join(" "), hex(&p));
    }
}
