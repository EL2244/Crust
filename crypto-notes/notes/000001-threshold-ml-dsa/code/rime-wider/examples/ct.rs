//! A short run for ct.sh: a dealt key and one session on the ramp at 7 of 10, then key generation with no dealer and
//! one session of group estimates (posterior weights and Rime's own test) at 3 of 10, and a key of big at 5 of 7 with
//! recentring, and bound sessions on a dealt key at 7 of 10, so that each path on secrets runs once under Memcheck.
#[allow(dead_code)]
mod bound;

use bound::demo;
use harness::Meter;
use harness::seed::Seeds;
use rime_wider::Row;

/// Sessions of one signer set until one signs, at most 40.
fn sign(g: &rime_wider::Group, parties: &[rime_wider::Signer], row: &Row, n: usize) -> bool {
    let s = demo::signer_set(row, 0);
    for k in 0..40 {
        let fresh = |i| Seeds::Fixed("ct").get("fresh", i, k);
        if demo::session(&mut Meter::new(n), g, parties, s, b"ct", fresh).unwrap().is_some() {
            return true;
        }
    }
    false
}

fn main() {
    let ramp = Row::find(7, 10, 0).unwrap();
    let (g, parties) = demo::keygen_dealt(&mut Meter::new(10), &ramp, Seeds::Fixed("ct"), 0).unwrap();
    let signed_ramp = sign(&g, &parties, &ramp, 10);
    let groups = Row::find_form(2, 3, 10, 0, false).unwrap();
    let (g, parties, _) = demo::keygen_until(&mut Meter::new(10), &groups, Seeds::Fixed("ct")).unwrap();
    let signed_groups = sign(&g, &parties, &groups, 10);
    let (seeds, s) = (Seeds::Fixed("ct"), demo::signer_set(&ramp, 0));
    let (g, parties) = bound::keygen_dealt(&mut Meter::new(10), &ramp, seeds, 0, Some(s)).unwrap();
    bound::sign(&mut Meter::new(10), &g, &parties, s, 1, seeds).unwrap();
    let spec = rime_wider::big::Spec {
        set: 65,
        t: 5,
        n: 7,
        rho2: [(5184, 100), (2_175_625, 1_000_000)],
        alpha: (40, 10),
        noise: vec![(1400, 100), (800, 100)],
        recentre: Some((10_000, 100)),
    };
    let seed = Seeds::Fixed("ct").get::<64>("big", 0, 0);
    let dealt = rime_wider::big::deal(&spec, &seed, &[(1, 0b11111), (2, 0b1111111)]).unwrap();
    println!(
        "ct: the ramp signed {signed_ramp}, group estimates {signed_groups}; big dealt {} rests",
        dealt.rests.len()
    );
}
