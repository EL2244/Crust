//! Hash calls, capacity and object size of each circuit of a tower. Argument: sealed (default), standard, or pinned for form T's pinned option.
use tower::*;
fn main() {
    let (l, wallet) = design(&std::env::args().nth(1).unwrap_or_default());
    let r = l.registry(wallet, step::System::Real);
    for e in r.e.iter().flatten() {
        let [drawn, steps, queries, leaves] = setup::oracle_counts(r.c[e.id].as_ref().unwrap());
        println!("{} {}: ranks {}-{}, calls {}, capacity {}, object {} B, round error 2^-{:.2}; words drawn {drawn}, steps {steps}, queries {queries}, twice the leaves {leaves}",
            e.id, e.name, e.band.0, e.band.1, r.n[e.id].0.hash, e.shape.cap(), r.size(e.id), e.shape.bits());
    }
    println!("first level: {:.0} calls per payment", r.n[l.id(Kind::Wx)].0.hash as f64 / 32.);
    println!("class keys over ranks 0-{}: {}, distinct with the {} named keys: {}", l.seal(), setup::class_keys(&r, &l).len(), setup::named_keys().len(), setup::keys_distinct(&[(&r, &l)], &setup::named_keys()));
}
