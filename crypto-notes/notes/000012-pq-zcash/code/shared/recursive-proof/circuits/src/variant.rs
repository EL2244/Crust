//! The four variants of the design: shapes, inner proofs and the sizes of the relations.
use inner::Format;
pub use ledger::net::Sizes;
pub use prover::shape::{Shape, Variant};

pub const NAMES: [(&str, Variant); 4] =
    [("seeded", Variant::Seeded), ("johnson", Variant::Johnson), ("cube-root", Variant::CubeRoot), ("unique", Variant::Unique)];

pub fn named(s: &str) -> Variant {
    let s = if s.trim() == "join" { "seeded" } else { s };
    NAMES.iter().find(|x| x.0 == s.trim()).expect("seeded, johnson, cube-root or unique").1
}
/// The variant named in the file DIR/variant.
pub fn of_dir(dir: &str) -> Variant {
    std::fs::read_to_string(format!("{dir}/variant")).map_or(Variant::Seeded, |s| named(&s))
}
/// The registry with shorter proofs named in the file DIR/shorter, if any.
pub fn shorter(dir: &str) -> Option<prover::shorter::System> {
    std::fs::read_to_string(format!("{dir}/shorter")).ok().map(|s| prover::shorter::system(s.trim()))
}
/// The lines of the registry in DIR.
pub fn specs(dir: &str) -> Vec<prover::node::Spec> {
    shorter(dir).map_or_else(|| prover::node::sixteen_at(of_dir(dir)), |s| s.specs)
}
/// Whether DIR holds the 81 kB variant with Serve, Join and Derive.
pub fn joined(dir: &str) -> bool {
    std::fs::read_to_string(format!("{dir}/variant")).is_ok_and(|s| s.trim() == "join")
}
pub fn sizes(v: Variant) -> Sizes {
    let (hv, wr) = match v {
        Variant::Seeded | Variant::Johnson => (98, 64),
        Variant::CubeRoot => (116, 32),
        Variant::Unique => (116, 16),
    };
    Sizes { mv: 896, rl: 16, hs: 65, hv, bd: 116, wr, wc: 8, picks: 128, depth: 17 }
}
/// The formats of the history proof and the service proof.
pub fn formats(v: Variant, chain: [u64; 4]) -> [Format; 2] {
    match v {
        Variant::Seeded | Variant::Johnson => [Format::history(chain), Format::service(chain)],
        Variant::CubeRoot => [Format::history_cube(chain), Format::service_cube(chain)],
        Variant::Unique => [Format::history_unique(chain), Format::service_unique(chain)],
    }
}
/// The file DIR/setting that Lean's tools read.
pub fn setting(v: Variant) -> Vec<u64> {
    let s = sizes(v);
    let x = [0, s.mv - 1, s.rl, s.hs, s.hv, s.bd, s.wr, s.wc, s.picks, s.depth];
    let mut o: Vec<u64> = [x.len()].iter().chain(&x).chain(&[4]).map(|&n| n as u64).collect();
    for w in Shape::variant(v).map(|s| s.words_hashed()) {
        o.push(w.len() as u64);
        o.extend(w);
    }
    o
}
