//! Vectors of layout, program, lanes and claims.
#[allow(dead_code)]
#[path = "../common/coins.rs"]
mod dealt;
use dealt::{Dealt, FAR};
use glaze_lasting_levers::claims::Lanes;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::layout::Layout;
use harness::vectors::Vectors;
use moulin_core::field::Fp;

fn text(values: &[Fp]) -> String {
    values.iter().map(|x| x.value().to_string()).collect::<Vec<_>>().join(" ")
}

fn bytes(values: &[Fp]) -> Vec<u8> {
    values.iter().flat_map(|x| x.value().to_le_bytes()).collect()
}

#[test]
fn coins() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/coins.txt");
    let head = "glaze-lasting-levers: layouts, the program and the claims, on the slots of one party. Slot x holds 1 + (x^3 + 7 x) 2^20 modulo P - 1. A digest takes each value \
                and each slot number as 8 bytes, low byte first. far is P/2 + 5 ln 2, V1 is 64 bytes 9, lambda' is 1, 2, 3, 4, and the call is on coin 3 and group 1 of two blocks of two.";
    let mut v = Vectors::open(path, head);
    for (chain, comb, tree) in [(13, 128, true), (11, 128, false), (22, 64, true)] {
        let (layout, name) = (
            Layout::new(2, 2, 2, chain, comb, tree, Class::A).expect("a layout"),
            format!("{chain} {comb} {tree}"),
        );
        let plan = layout.plan();
        let counts =
            [layout.sources(), layout.masks(), layout.sevens(), layout.rounds(), plan.samples, plan.last];
        let opening: Vec<usize> = (0..=layout.rounds()).map(|r| layout.openings(r)).collect();
        v.text(
            &format!("counts {name}"),
            &format!("{counts:?} {opening:?} {:?}", &plan.products[plan.samples..]),
        );
        let coin = Vec::from_iter((0..=layout.squares()).map(|i| layout.source(3, i)));
        let others = [layout.mu(1, 3), layout.spare(0, 0, 0), layout.spare_plain(1, 4)];
        v.text(
            &format!("slots of coin 3, of the last mu, the first sp and the last u' {name}"),
            &format!("{coin:?} {others:?}"),
        );
        let slot = |x: u64| Fp::reduce(1 + ((x * x * x + 7 * x) << 20) % (glaze::params::P - 1));
        let slots = Vec::from_iter((0..256 * plan.samples as u64).map(slot));
        let times =
            |&[a, b]: &[usize; 2]| Vec::from_iter((0..256).map(|x| slots[256 * a + x] * slots[256 * b + x]));
        let dealt =
            Dealt { shares: vec![[slots.clone(), plan.products.iter().flat_map(times).collect()]], slots };
        let (record, spare) = (dealt.run(&layout, 1, &|_, _| ()).expect("a run"), dealt.spare(&layout));
        v.text(&format!("opened in block 1 {name}"), &text(&record.opened));
        v.text(&format!("spare sums {name}"), &text(&spare));
        let (lanes, lambda) =
            (Lanes::new(&layout, FAR, &record, 3, 1, &[9; 64]), [1, 2, 3, 4].map(Fp::from_i64));
        let sums = dealt.differences(&lanes);
        v.digest(&format!("differences {name}"), &bytes(&sums));
        let claims = lanes.claims(&layout, &spare, &sums, &lambda, &dealt.link(&layout, 3, &lambda));
        let terms = claims.iter().flat_map(|c| c.terms.iter().flat_map(|t| [t.0 as u64, t.1.value()]));
        v.digest(&format!("terms {name}"), &terms.flat_map(u64::to_le_bytes).collect::<Vec<_>>());
        v.text(
            &format!("values of lanes {name}"),
            &text(&claims.iter().rev().take(5).rev().map(|c| c.value).collect::<Vec<_>>()),
        );
    }
    v.finish();
}
