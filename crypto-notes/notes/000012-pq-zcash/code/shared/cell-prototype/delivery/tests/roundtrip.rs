use base::*; use delivery::*;
pub fn acct(r: &mut Rng) -> Keys { Fvk::single(1, &r.dg(), 0, r.dg(), r.dg()).keys() }
fn rt<K: Dk>(n: usize) { let mut r = Rng::new(1); let (a, b, e) = (acct(&mut r), acct(&mut r), acct(&mut r)); let (ib, ie) = (b.ivk.expand::<K>(), e.ivk.expand::<K>());
  for i in 0..n { let d = ib.d_at(i as u64); assert_ne!(d, ib.d_at(i as u64 + 1)); let ad = ib.address(&d); assert_eq!(Address::parse::<K>(&ad.enc()).unwrap(), ad); let (nf, nn) = ([r.dg(), r.dg()], hash::by(&r.dg())[..24].try_into().unwrap()); let (v, t) = (1 + r.below(VMAX - 1), text(b"hi"));
    let c = Cell::new(nf, nn, &a.chg.own0(&label(&nf[0], &nn, 0), 50), &a.ovk.pay::<K>(&ad, &label(&nf[1], &nn, 1), v, &t, &Z)); assert_eq!(c.c.len(), K::CT); let (s0, s1) = (c.slot(0, 7), c.slot(1, 7));
    let f = ib.scan(&s1).unwrap(); assert_eq!((f.val, f.d, memo(&f.k, &s1)), (v, Some(d), Some(t))); assert_eq!(h_pk(&h_ow(&b.pak.nk, &b.pak.pol()), &f.bl), f.note.pk); assert_eq!(ib.det.detect(&s1).unwrap().0, d);
    assert!(ie.scan(&s1).is_none() && ie.det.detect(&s1).is_none() && b.chg.scan(&s1).is_none() && a.chg.scan(&s1).is_none() && b.chg.scan(&s0).is_none() && e.ovk.scan::<K>(&s1).is_none());
    assert_eq!(a.chg.scan(&s0).unwrap().val, 43); let s = a.ovk.scan::<K>(&s1).unwrap(); assert_eq!((s.adr, s.val, s.d, s.k, Some(s.mu)), (ad.adr(), v, d, f.k, f.mu));
    assert_eq!(a.ovk.check::<K>(&ad.enc(), &s1, v, &t, &Z), Ok(ad.fp())); a.chg.check(&s0, 50).unwrap(); assert_eq!(check_delivery::<K>(&ad.enc(), &s.mu, &s1).unwrap().1, v); assert_eq!(check_open(&ad.pk, &s.k, &s1).unwrap().0, v);
    let o = Cell::new(nf, nn, &a.chg.own0(&label(&nf[0], &nn, 0), 50), &a.chg.own1::<K>(&label(&nf[1], &nn, 1), v, &t, &r.dg(), 1)); let s1 = o.slot(1, 7); let f = a.chg.scan(&s1).unwrap(); assert_eq!((f.val, memo(&f.k, &s1)), (v, Some(t))); assert!(ib.scan(&s1).is_none() && a.ovk.scan::<K>(&s1).is_none());
    let p = r.dg(); let m = a.ovk.mint::<K>(&ad, 9, &p, 2, v, nn, &t, &Z); let s = m.slot(9, &p, 2); let f = ib.scan(&s).unwrap(); assert_eq!((f.val, f.note.v, f.w), (v, 0, [1, v, 9, 2])); assert_eq!(a.ovk.scan::<K>(&s).unwrap().val, v); } }
#[test] fn toy() { rt::<Toy>(500) } #[test] fn stock() { rt::<Stock>(200) } #[test] fn l34() { rt::<L34>(2000) } #[test] fn l35() { rt::<L35>(2000) }
