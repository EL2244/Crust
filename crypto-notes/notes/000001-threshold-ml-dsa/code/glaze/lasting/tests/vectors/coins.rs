//! Vectors of layout, program, lanes and claims.
#[allow(dead_code)]
#[path = "../common/coins.rs"]
mod dealt;
use dealt::{Dealt, FAR};
use glaze_lasting::claims::Lanes;
use glaze_lasting::layout::Layout;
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
    let head = "glaze-lasting: layouts, the program and the claims, on the slots of one party. A digest takes each value \
                and each slot number as 8 bytes, low byte first. far is P/2 + 5 ln 2, V1 is 64 bytes 9, lambda' is 1, 2, 3, 4.";
    let mut v = Vectors::open(path, head);
    for (chain, comb, tree) in [(13, 128, true), (11, 128, false), (22, 64, true)] {
        let (layout, name) =
            (Layout::new(1, 2, 2, chain, comb, tree).expect("a layout"), format!("{chain} {comb} {tree}"));
        let counts = [layout.sources(), layout.masks(), layout.sevens(), layout.used(), layout.rounds()];
        let opening: Vec<usize> = (0..=layout.rounds()).map(|r| layout.openings(r)).collect();
        v.text(&format!("counts {name}"), &format!("{counts:?} {opening:?}"));
        let dealt = Dealt::new(&layout, 1, 7, &[]);
        if chain == 22 {
            v.text("slots, of which each layout takes the first", &text(&dealt.slots[..layout.used()]));
        }
        let record = dealt.run(&layout, &|_, _| ()).expect("a run");
        v.text(&format!("opened {name}"), &text(&record.opened));
        v.text(&format!("spare sums {name}"), &text(&record.spare));
        let (lanes, lambda) =
            (Lanes::new(&layout, FAR, &record, 1, 1, &[9; 64]), [1, 2, 3, 4].map(Fp::from_i64));
        let sums = dealt.differences(&lanes);
        v.digest(&format!("differences {name}"), &bytes(&sums));
        let claims = lanes.claims(&layout, &record, &sums, &lambda, &dealt.link(&layout, 1, &lambda));
        let terms = claims.iter().flat_map(|c| c.terms.iter().flat_map(|t| [t.0 as u64, t.1.value()]));
        v.digest(&format!("terms {name}"), &terms.flat_map(u64::to_le_bytes).collect::<Vec<_>>());
        v.text(
            &format!("values of lanes {name}"),
            &text(&claims.iter().rev().take(5).rev().map(|c| c.value).collect::<Vec<_>>()),
        );
    }
    v.finish();
}
