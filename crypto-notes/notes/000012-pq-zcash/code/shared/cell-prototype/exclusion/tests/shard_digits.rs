//! A circuit built for another number of shard digits follows the wrong digits. Only the number bound in the cleared digest stops it.
use base::*;
use exclusion::{gadget::*, trie::*};
use prover::circuit::*;

#[test]
fn stale_c() {
    let (tw, mut r, c) = (Tw::new(), Rng::new(3), 5);
    // 300 filed keys of one shard, in a trie that starts at digit c + 1
    let filed: Vec<Dg> = (0..300).map(|_| { let mut k = r.dg(); k[3] = k[3] >> 18 | 0o123456 << 46; k }).collect();
    let t = Trie::of(&tw, c + 1, &filed);
    let (mut paths, mut cleared) = ([0; 2], [0; 2]);
    for k in &filed {
        for (j, start) in [c, c + 1].into_iter().enumerate() {
            let p = Trie { c: start, ..t.clone() }.path(k);
            let f = Cleared { nf: [*k; 2], rt: [t.root; 2], p: [p.clone(), p] };
            let mut x = Cx::native();
            let d = x.cd(&[3; 4]);
            let o = cleared_in(&mut x, start, 17, &d, Some(&f));
            failed();
            paths[j] += x.ok as usize;
            cleared[j] += (x.ok && val(&o) == hcl(c + 1, &[3; 4], &f.nf, &f.rt)) as usize;
        }
    }
    println!("of 300 filed keys, wrong start / right start: absence accepted {paths:?}, digest matches {cleared:?}");
    // in the keyed-data mode the tweaks name the level, and that already stops it
    assert!((if KEYED { paths[0] == 0 } else { paths[0] > 290 }) && paths[1] == 0);
    assert_eq!(cleared, [0, 0]);
}
