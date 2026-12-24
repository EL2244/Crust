//! All holders start again on the bytes of an earlier start.
mod kit;
use harness::seed::Seeds;
use kit::*;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

#[test]
fn a_whole_repeat_gives_the_same_set_up_and_key() {
    for p in [Profile::least(2), Profile::least(2).under(Seals::All)] {
        let ([(up, a), (_, b)], old, new) =
            ([1, 1].map(|seed| Made::new(&p, seed)), Seeds::Run(1), Seeds::Run(2));
        let fresh = (0..p.n).map(|j| new.get("set-up", j, 0)).collect();
        let c = Made::on(&p, &SetUp::among(&p, up.own.clone(), fresh, old).keys, new);
        let same = |x: &Made, y: &Made| {
            let stores = x.keys.iter().zip(&y.keys).filter(|k| k.0.encode() == k.1.encode()).count();
            (stores, x.group.pk == y.group.pk)
        };
        let form = if p.sealed() { "sealed" } else { "plain" };
        report(
            &format!("five holders repeat all bytes, {form}: equal stores, equal key"),
            same(&a, &b),
            (5, true),
        );
        report(
            &format!("control, new bytes beside the old ML-KEM and lasting keys, {form}"),
            same(&a, &c),
            (0, false),
        );
    }
}
