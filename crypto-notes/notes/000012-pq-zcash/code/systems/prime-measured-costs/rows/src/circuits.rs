//! The set of step relations and their sizes.
use crate::{auth::*, gadgets::*, history::*, signer192, small::*, step::*, wide::*};
pub fn nv(k: &str, d: usize) -> usize {
    std::env::var(k).map_or(d, |x| x.parse().unwrap())
}
/// the small circuit; wide steps over stamps and over wide steps; epochs a sync step; epochs an input reads inside the release; log chunks of links a long walk
pub const PAR: Par = Par { d: 3, nb: 340 };
pub const WR: Wp = Wp { k: 32, dc: 1, dy: 1, span: true };
pub const WC: Wp = Wp { k: 8, dc: 4, dy: 3, span: false };
pub const SYNC: usize = 98;
pub const READS: usize = 18;
pub const WALK: usize = 5;
/// The shapes of the 128 kB variant, on plain calls: small (Pool), block proof (Seal), wide (Big) and middle (Mid).
pub fn shapes() -> [Shape; 4] {
    Shape::variant(prover::shape::Variant::CubeRoot).map(|s| s.on_plain_calls())
}
pub fn small_shape() -> Shape {
    shapes()[0].clone()
}
/// 18,624 blocks of 224 words and no masks, with 132 bits a round at the cube-root radius.
pub fn large_shape() -> Shape {
    Shape::from_words(&[15, 56, 1, 0, 0, 1, 5 << 32 | 291, 3, 6, 12, 124, 18, 4, 10, 84, 16, 4, 9, 54, 14]).on_plain_calls()
}
/// A signing key of the scheme that the circuits check; ak is its public key.
pub struct Key {
    pub ak: Dg,
    key: signer192::Key,
}
impl Key {
    pub fn new(seed: &Dg) -> Key {
        let key = signer192::Key::new(seed);
        Key { ak: key.vk, key }
    }
    pub fn sign(&self, m: &Dg) -> Vec<u64> {
        self.key.sign(m)
    }
}
pub fn filler() -> Sw {
    static F: std::sync::OnceLock<Sw> = std::sync::OnceLock::new();
    F.get_or_init(|| {
        let k = Key::new(&Z);
        let a = Acct::new(1, 1, vec![k.ak], &mut Rng::new(0));
        Sw { sig: k.sign(&a.msg()), ..a.wit(0) }
    })
    .clone()
}
fn check(c: &mut Cx, key: &[Kv], m: &Dv, sig: &[u64]) {
    crate::registry::mark(&key[0]);
    crate::registry::mark(&m[0]);
    signer192::verify_in(c, key, m, sig)
}
/// The 13 circuits: null stands for an absent child; p small steps, sg signing, r release, sync, wk long walk, ga large sums, wr and wc wide merges; im, imp, dn and wrap pass a root on.
pub fn cfg() -> Cfg {
    let ([pool, seal, big, mid], large) = (shapes(), large_shape());
    let small = vec!["null", "p", "sg", "r", "sync", "wk", "im", "imp"];
    let wides = vec!["wr", "wc"];
    let spec = |name, id, shape: &Shape, slots, app| Spec { name, id, shape: shape.clone(), slots, par: None, app };
    let one = || vec![small.clone()];
    let wd = |n, id, q: Wp, from: &Vec<S>, tb| Spec {
        par: Some((tb, q.k)),
        ..spec(n, id, &big, vec![from.clone(); q.k], mk(move |c, k, w: &Ww| wide(c, q, k, w)))
    };
    Cfg {
        specs: vec![
            spec("null", 1, &pool, vec![], mk(|_, _, _: &()| Dv::default())),
            spec("p", 2, &pool, vec![small.clone(); 2], mk(|c, k, w: &Wt| small_(c, k, w))),
            spec("sg", 3, &pool, one(), mk(|c, k, w: &Sw| sg(c, &k[0], 1, 16, w, &|c, key, m| check(c, key, m, &w.sig)))),
            spec("r", 4, &pool, one(), mk(|c, k, w: &Rl| release(c, k, 1, READS, w, &|c, key, m| check(c, key, m, &w.s.sig)))),
            spec("sync", 5, &pool, one(), mk(|c, k, w: &Gw| sync(c, SYNC, Some(&k[0]), w))),
            spec("wk", 6, &pool, one(), crate::large::walk_app(WALK)),
            spec("im", 7, &pool, vec![vec!["ga"]], id_app()),
            spec("imp", 8, &pool, vec![vec!["dn"]], id_app()),
            spec("ga", 9, &large, vec![small.clone(); 2], crate::large::sum_app(512)),
            wd("wr", 10, WR, &small, 1024),
            wd("wc", 11, WC, &wides, 1024),
            spec("dn", 12, &mid, vec![wides.clone()], id_app()),
            spec("wrap", 33, &seal, vec![vec!["r"]], id_app()),
        ],
    }
}
fn small_(c: &mut Cx, k: &[Dv], w: &Wt) -> Dv {
    small(c, PAR, k, w)
}
/// The registry, laid out afresh or read from the circuit files in the folder MATRICES.
pub fn registry() -> crate::registry::Registry {
    let g = cfg();
    let c = match std::env::var("MATRICES") {
        Ok(d) if !d.is_empty() => g
            .specs
            .iter()
            .map(|s| Circuit::from_image(s.id, &s.shape, &crate::files::read(&format!("{d}/{}.bin", s.name))))
            .collect(),
        _ => crate::registry::lay(&g).into_iter().map(|x| x.0).collect(),
    };
    crate::registry::Registry::new(g, c)
}
