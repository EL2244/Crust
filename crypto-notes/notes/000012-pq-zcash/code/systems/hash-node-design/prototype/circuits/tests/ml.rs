//! The ML-DSA circuits with real proofs on small shapes (Section BM.5).
use circuits::{ml::{self, Class}, registry::*, wallet::{flows::*, kit::*}}; use facts::{values::{fact_sig, sn}, *}; use step::{Cheat, Coins, System};
const M: &str = "12,52,1,0,0,1,256,6,11,8,0,5,6,8,0@8";
fn config() -> Config { Config { p: Params::SMALL, shapes: Shapes::TEST, system: System::Real, cyclic: false, tower: false } }
#[test] fn payments_in_both_classes() { for class in [Class::F, Class::S] { let cf = config(); let r = class.registry(&cf, M); let mut pv = Prover::new(&r, &cf, Coins::default()); pv.ranks = Ranks::ML; let mut w = World::new(cf.p, 1);
    for (t, n) in [(1, 1), (2, 3), (5, 7)] { let (a, k) = ml::account(&mut w.r, class, t, n); let pl = w.payment(&a, 1, [false; 2]); let (m, s, dr) = (pl.msg(&pl.all()), ml::signers(&a), w.draw(0, 0)); let mut h = pv.null.clone();
        for x in &s { h = ml::absorb(&pv, class, &h, &k[x.index].pk, &m, &k[x.index].sign(&Z, &a.policy.ak, &m, &Z, &Z).unwrap()).unwrap(); }
        let ap = [Approval { positions: pl.all(), signers: s }]; assert!(is_version(&pv, &pv.pay(&pl, &ap, Some(&h), &dr).unwrap(), &pl, &dr));
        assert!(pv.pay(&pl, &ap, None, &dr).is_none()); base::failed(); } } }
/// A forced proof over an altered witness; accepted means that it passes Check on a SIG that the key never signed in this context.
fn forced(class: Class, how: u8) -> bool { let cf = config(); let r = class.registry(&cf, M); let pv = Prover::new(&r, &cf, Coins::default()); let (k, other, m) = (class.keys(&[1; 4], &[]), class.keys(&[2; 4], &[]), [5; 4]);
    let sign = |context| k.sign_in(context, &Z, &Z, &m, &Z, &Z).unwrap(); let mut bad = sign(0); bad[700] ^= 1;
    let (w, kd, msg) = match how { 0 => (class.unchecked(&k.pk, &m, &sign(0), 0), k.kd, m), 1 => (class.unchecked(&other.pk, &m, &sign(0), 0), other.kd, m), 2 => (class.unchecked(&k.pk, &[6; 4], &sign(0), 0), k.kd, [6; 4]),
        3 => (class.unchecked(&k.pk, &m, &bad, 0), k.kd, m), _ => (class.unchecked(&k.pk, &m, &sign(1), 1), k.kd, m) };
    r.step_with(ML, 56, &[&pv.null.obj], vec![], &w.unwrap(), &pv.coins, &Cheat { force: true, ..Default::default() }).is_some_and(|o| o.root == sn(&Z, &fact_sig(class.alg(), &kd, &msg)) && r.check(&o)) }
#[test] fn altered_keys_messages_and_contexts() { for class in [Class::F, Class::S] { assert!(forced(class, 0)); for how in 1..5 { assert!(!forced(class, how), "{how}"); } assert!(base::without(&["ml.context"], || forced(class, 4))); } }
/// On the stand-in, a signature under another key passes once the region is deleted.
#[test] fn the_region_refuses_another_key() { for class in [Class::F, Class::S] { let cf = Config { system: System::StandIn, ..config() }; let r = class.registry(&cf, M); let (k, other, m) = (class.keys(&[1; 4], &[]), class.keys(&[2; 4], &[]), [5; 4]);
    let w = class.unchecked(&other.pk, &m, &k.sign(&Z, &Z, &m, &Z, &Z).unwrap(), 0).unwrap(); let go = || r.apply(ML, &[Z], &w) == Some(sn(&Z, &fact_sig(class.alg(), &other.kd, &m)));
    assert!(!go() && base::without(&["ml.region"], go)); } }
/// A key that names another matrix seed has no digest in class S: the circuit would accept signatures that Verify refuses under it.
#[test] fn class_s_refuses_another_seed() { let mut pk = Class::S.keys(&[1; 4], &[]).pk; pk[0] ^= 1; assert!(Class::S.kd(&pk).is_none() && base::without(&["ml.seed"], || Class::S.kd(&pk)).is_some() && Class::F.kd(&pk).is_some()); }
/// The key digests are fixed by a vector.
#[test] fn key_digests() { assert_eq!([Class::F, Class::S].map(|c| c.keys(&Z, &[]).kd[0]), [2444836222671601263, 1479902519697529551]); }
