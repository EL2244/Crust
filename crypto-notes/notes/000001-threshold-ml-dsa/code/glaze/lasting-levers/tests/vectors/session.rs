//! Vectors of this part: whole sessions on a dealt store of a small form.
#[allow(dead_code)]
#[path = "../common/session.rs"]
mod common;
use common::{Honest, World, plan, run};
use glaze_lasting_levers::check::context;
use glaze_lasting_levers::class::Class::{A, B, C, HashedA, HashedB, HashedC};
use glaze_lasting_levers::params::Form;
use glaze_lasting_levers::session::{Carries, Sums, sent_samples};
use harness::seed::fixed;
use harness::vectors::Vectors;
use moulin_mpc::wire::{Vector, write_long, write_values};

#[test]
fn session() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/session.txt");
    let head = "glaze-lasting-levers, section 4: sessions on stores of the dealer of glaze-lasting-samples, 3 of 5, rank 2, own secrets of rank 1,\n\
                trees of depth 2 and 1, members on the seed of 32 bytes 01, stores on 32 bytes 02. Three samples, of which the last comes back \
                whole,\nall squares and crosses, and two groups. Lines with 'given' come from the channel or the caller. A digest takes the fields \
                of all\nmembers in a row. Claim i < 6 has the terms (7 i + 101 j, i j - 5) for j <= i mod 4, and Check runs on group 1 with the \
                last digest as vw.\nThe last lines are the coordinator's part for 17 signers in class 2. Signer j sends the entries \
                2^72 - 1 - 2^48 (i + 1) (j + 1)^3 of samples\nand (i j + floor(i / 32)) mod 32 of top bits.";
    let mut v = Vectors::open(path, head);
    let mut w = World::new(Form::small(2, 1, [2, 1]), 3, 5, 1);
    let sets = [&[0, 2, 3][..], &[0, 1, 2, 4]];
    for (number, class) in [A, B, C, HashedA, HashedB, HashedC].into_iter().enumerate() {
        let (set, plan, rows) = (sets[number % 2], plan(class, 3, 2), class.constants().rows);
        let mut x = run(&mut w, set, &plan, 0, 5, &mut Honest).expect("a session");
        let name = |what: &str| format!("class {}, {what}", class.number());
        v.text(&name("given set"), &format!("{set:?}"));
        v.bytes(&name("given sid"), &x.seats[0].channel.sid);
        v.bytes(&name("given bytes of party 0"), &fixed::<64>("session/draws", 0));
        for r in [0, 1, 3 - class.hashed() as usize, 5] {
            v.bytes(&name(&format!("given digest after round {r}")), &x.seen[r]);
        }
        v.bytes(&name("given bytes of toss 1"), &x.seats[0].toss);
        let claims = x.claims(6);
        assert!(x.check(&mut w, 1, &|_| claims.clone(), &mut |_| ()).iter().all(Result::is_ok));
        let (listed, hashed) = (128 + (148 * rows).div_ceil(8), class.hashed() as usize);
        let frames = listed + sent_samples(&plan);
        let fields = [
            ("listed samples", 1, 128, listed),
            ("samples", 1, listed, frames),
            ("handed samples and counters", 1, frames, 0),
            ("z", 3 - hashed, (64 + 32 * (set.len() - 1)) * hashed, 0),
            ("early test", 4, 0, 0),
            ("top bits", 5, 0, 0),
        ];
        for (what, r, from, to) in fields {
            let cut = |m: &Vec<u8>| m[from..if to == 0 { m.len() } else { to }].to_vec();
            v.digest(&name(what), &x.messages[r].iter().flat_map(cut).collect::<Vec<_>>());
        }
        let each = |f: &dyn Fn(&common::Seat) -> Vec<u8>| x.seats.iter().flat_map(f).collect::<Vec<_>>();
        v.digest(&name("shares of slots"), &each(&|s| write_values(s.session().slots())));
        v.digest(&name("slots of Q cy"), &write_values(&x.carried));
        v.digest(&name("shares of products"), &each(&|s| write_values(s.session().products())));
        v.bytes(&name("cx"), &context(&x.seen[5], 1, &claims, 768).expect("a context"));
        v.digest(&name("check"), &x.messages[6].concat());
    }
    let (p, s) = (plan(B, 3, 1), 17);
    let (mut sums, mut carries) = (Sums::new(&p, s), Carries::new(&p, s));
    for j in 0..s as u128 {
        let packed = |count, bits, f: &dyn Fn(u128) -> u128| {
            let mut out = Vec::new();
            write_long(Vector::integers(count, bits), &mut out, &Vec::from_iter((0..count as u128).map(f)));
            out
        };
        assert!(sums.take(&packed(768, 72, &|i| (1 << 72) - 1 - (i + 1) * (j + 1).pow(3) * (1 << 48))));
        assert!(carries.take(&packed(6 * 256, 5, &|i| (i * j + i / 32) % 32)));
    }
    let ((common, quotients), (slots, held)) = (sums.close(), carries.close());
    v.digest("17 signers, sums of samples", &common);
    v.digest("17 signers, quotients by rank", &quotients.concat());
    v.digest("17 signers, slots of Q cy", &write_values(&slots));
    v.digest("17 signers, carries by rank", &held.concat());
    v.finish();
}
