//! Vectors of this part: whole sessions on a dealt store of a small form.
#[allow(dead_code)]
#[path = "../common/session.rs"]
mod common;
use common::{Honest, World, plan, run};
use glaze_lasting::check::context;
use glaze_lasting::params::Form;
use harness::seed::fixed;
use harness::vectors::Vectors;
use moulin_mpc::wire::write_values;

#[test]
fn session() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/session.txt");
    let head = "glaze-lasting, section 6: sessions on stores of src/deal.rs, 3 of 5, rank 2, digits of 3 bits, members on the seed of \
                32 bytes 01,\nstores on 32 bytes 02. 512 slots, of which each third opens from slot 0 on, and two groups. Lines with \
                'given' come from the channel\nor the caller. A digest takes the fields of all members in a row. Claim i < 6 has \
                the terms (7 i + 101 j, i j - 5) for j <= i mod 4,\nand Check runs on group 1 with the last digest as vw.";
    let mut v = Vectors::open(path, head);
    let mut w = World::new(Form::small(2, 3), 3, 5, 1);
    for (set, lanes) in [(&[0, 2, 3][..], 5), (&[0, 1, 2, 4], 3)] {
        let mut x = run(&mut w, set, &plan(512, 2, lanes), 0, 6, &mut Honest).expect("a session");
        let name = |what: &str| format!("lanes {lanes}, {what}");
        v.text(&name("given set"), &format!("{set:?}"));
        v.bytes(&name("given sid"), &x.seats[0].channel.sid);
        for &j in set {
            v.bytes(&name(&format!("given bytes of party {j}")), &fixed::<64>("session/draws", j as u64));
        }
        for r in [0, 4, 6] {
            v.bytes(&name(&format!("given digest after round {r}")), &x.seen[r][0]);
        }
        v.bytes(&name("given total of toss 1"), &x.seen[2][1]);
        v.bytes(&name("given total of toss 2"), &x.seen[4][1]);
        let claims = x.claims(6);
        assert!(x.check(&mut w, 1, &|_| claims.clone(), &mut |_| ()).iter().all(Result::is_ok));
        let fields = [
            ("samples", 1, 256, 5056),
            ("differences", 1, 5056, 0),
            ("z", 3, 0, 0),
            ("early test", 5, 0, 0),
            ("products", 6, 0, 0),
        ];
        for (what, r, from, to) in fields {
            let cut = |m: &Vec<u8>| m[from..if to == 0 { m.len() } else { to }].to_vec();
            v.digest(&name(what), &x.messages[r].iter().flat_map(cut).collect::<Vec<_>>());
        }
        let each = |f: &dyn Fn(&common::Seat) -> Vec<u8>| x.seats.iter().flat_map(f).collect::<Vec<_>>();
        v.digest(&name("shares of slots"), &each(&|s| write_values(s.session().slots())));
        v.digest(&name("opened squares"), &write_values(&x.seats[0].opened));
        v.digest(&name("shares of squares"), &each(&|s| write_values(s.session().squares())));
        v.bytes(&name("cx"), &context(&x.seen[6][0], 1, &claims, 512).expect("a context"));
        v.digest(&name("check"), &x.messages[7].concat());
    }
    v.finish();
}
