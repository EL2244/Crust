//! One proof of each shape of each variant has a fixed digest, whatever instructions the build uses and however many threads.
use prover::{hash::*, prove::*, shape::*, wide};
#[path = "common/sample.rs"]
mod sample;
#[path = "common/wide_sample.rs"]
mod wide_sample;

fn digests(v: Variant) -> Vec<u64> {
    let one = |sh: &Shape| {
        let p = if sh.wide() {
            let (c, t) = wide_sample::sample(sh, 6, 5000);
            wide::Prover::new(&c).prove(&mut wide::Memory::new(sh), &[1; 4], &t, 0)
        } else {
            let (c, t) = sample::sample(sh);
            prove(&Prover::new(c), &[1; 4], t, sh.zk.then(|| Coins::from_key(sh, &[2; 8])), 0)
        };
        plain(bytes_of(&p.unwrap()))[0]
    };
    Shape::variant(v).iter().map(one).collect()
}
#[test]
fn same_bytes() {
    assert_eq!(digests(Variant::Seeded), [0xb069e7c4b5666b53, 0x5a6405db795be72a, 0xf026dbe076a1f6de, 0xf4c0cc0c9a9d6c82]);
    assert_eq!(digests(Variant::Johnson), [0x18e8cdc2aef8d9f1, 0xfb7de0a7d1d205e4, 0xf56d2db0dffa3e66, 0x97e57b5d1c43845e]);
    assert_eq!(digests(Variant::CubeRoot), [0xcb292801f1cb1ac7, 0x27c64ee724acaf20, 0x4870c5407a241db6, 0xdcfa12e528a0f4f6]);
    assert_eq!(digests(Variant::Unique), [0x2860312cc0e48fe1, 0xbe54c5a8ebc673ca, 0xc348e71e04163417, 0xbde594b338953719]);
}
