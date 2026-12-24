//! Times the KEM instances and a wallet's trials on one cell, in microseconds: tenth percentile and median of 512 runs.
use kem::{ks::KsOn, mk::*, mlkem::*, note3::Note3, *};
use ledger::{account::Fvk, notes::*, tx::split_ct};
use scan::Aws;
use std::{hint::black_box, marker::PhantomData, time::Instant};
use values::*;

/// MK or MKs with Dec evaluated on whole calls of B: form K, or as defined if AGAIN.
struct Whole<B, const PAD: bool, const AGAIN: bool>(PhantomData<B>);
impl<B: MlKem, const PAD: bool, const AGAIN: bool> Kem for Whole<B, PAD, AGAIN> {
    const NAME: &'static str = Wrapped::<8, PAD>::NAME;
    const BYTE: u8 = Wrapped::<8, PAD>::BYTE;
    const EK: usize = EK;
    const CT: usize = Wrapped::<8, PAD>::CT;
    type Key = Standard<B, 8, PAD>;
    fn id() -> &'static [u8; 32] { Wrapped::<8, PAD>::id() }
    fn key(dt: &Dg) -> Self::Key { Standard::new(dt) }
    fn tag(k: &Self::Key, d: &Div) -> Dg { Wrapped::<8, PAD>::tag(&k.key, d) }
    fn addr(k: &Self::Key, d: &Div) -> Vec<u8> { Wrapped::<8, PAD>::addr(&k.key, d) }
    fn accepts(ek: &[u8]) -> bool { Wrapped::<8, PAD>::accepts(ek) }
    fn enc(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8> { Wrapped::<8, PAD>::enc_on::<B>(d, sg, ek, mu, ad) }
    fn lab(n: &Seed, dx: &[u8; 16], ad: &Dg) -> Div { Wrapped::<8, PAD>::lab(n, dx, ad) }
    fn note_key(n: &Seed, ad: &Dg, d: &Div, pk: &Dg) -> Dg { Wrapped::<8, PAD>::note_key(n, ad, d, pk) }
    fn dec(k: &Self::Key, c: &[u8], ad: &Dg) -> Decrypted { k.dec(if AGAIN { Form::Defined } else { Form::K }, c, ad) }
    fn fill(r: &Dg) -> Vec<u8> { Wrapped::<8, PAD>::fill(r) }
    fn self_test() -> bool { Wrapped::<8, PAD>::self_test() }
}

fn time<T>(mut f: impl FnMut() -> T) -> String {
    let mut v: Vec<f64> = (0..544).map(|_| { let t = Instant::now(); black_box(f()); t.elapsed().as_secs_f64() * 1e6 }).skip(32).collect();
    v.sort_by(f64::total_cmp);
    format!("{:.1}/{:.1}", v[51], v[256])
}
fn row<K: Kem>(name: &str, su: Suite) {
    let (payee, payer) = (Fvk::new(su, 1, [1; 4], [2; 4], [3; 4]), Fvk::new(su, 1, [4; 4], [5; 4], [6; 4]));
    let ivk = Ivk::<K>::new(su, &Z, &payee);
    let to = ivk.address(&ivk.default_div());
    let (nf, rk) = ([[7; 4], [8; 4]], [9; 4]);
    let ad = action_label(&nf[1], &rk, 1);
    let paid = pay::<K>(su, &payer.ovk, &to, 5, &ad, &nf[1], &Z, b"");
    let places = || [0, 1].map(|j| Place { ad: action_label(&nf[j], &rk, j), rho: nf[j], cm: paid.cm, hdr: Some(paid.hdr), meta: Meta::output(0) });
    let own_out = |p: &[Place; 2], ct: &[u8]| {
        (trial_own(su, &payee, &p[0]).is_some(), trial_own(su, &payee, &p[1]).is_some(), trial_out::<K>(su, &payee.ovk, ct, &paid.out, &p[1]).is_some())
    };
    let scan = |ct: &[u8]| { let p = places(); (own_out(&p, ct), trial_in(&ivk, ct, &p[1]).is_some()) };
    let filler = K::fill(&rk);
    assert!(scan(&paid.ct).1 && !scan(&filler).1);
    print!("{name:26} ct {} address {} | scan {} on a payment {} | Dec {} on a payment {} | Enc {} Fill {} Addr {} keys {}",
        K::CT, to.encode().len(), time(|| scan(&filler)), time(|| scan(&paid.ct)), time(|| K::dec(&ivk.key, &filler, &ad)),
        time(|| K::dec(&ivk.key, &paid.ct, &ad)), time(|| K::enc(&to.d, &to.sg, &to.ek, &paid.seed, &ad)), time(|| K::fill(&rk)),
        time(|| K::addr(&ivk.key, &to.d)), time(|| K::key(&rk)));
    if K::REENCRYPTS {
        let (dc, p) = (split_ct(&paid.ct).1, places());
        assert!(credit(&ivk, &paid.seed, dx(&paid.ct), &dc, &p[1]).is_some());
        let open_only = || {
            let d = K::lab(&[0; 32], dx(&paid.ct), &ad);
            let pk = address_key(su, &ivk.ow, &ivk.blind(&d));
            open(su, &K::note_key(&[0; 32], &ad, &d, &pk), &pk, &p[1]).is_some()
        };
        print!(" | level D: Own and Out {} Credit {} of which up to Open {}", time(|| own_out(&places(), &paid.ct)),
            time(|| credit(&ivk, &[0; 32], dx(&paid.ct), &dc, &p[1]).is_some()), time(open_only));
    }
    println!();
}
fn main() {
    let (a, b) = (Suite::Sealed, Suite::Standard);
    row::<Mk>("MK", a);
    row::<Mks>("MKs", a);
    row::<L34>("L34", a);
    row::<D87>("D87", a);
    row::<Wrapped<64, false>>("MK g=64", a);
    row::<Wrapped<64, true>>("MKs g=64", a);
    row::<Whole<Crate, false, false>>("MK form K, ml-kem", a);
    row::<Whole<Crate, true, false>>("MKs form K, ml-kem", a);
    row::<Whole<Crate, false, true>>("MK as defined, ml-kem", a);
    row::<Whole<Aws, false, false>>("MK form K, AWS-LC", a);
    row::<Whole<Aws, true, false>>("MKs form K, AWS-LC", a);
    row::<Whole<Note3, false, false>>("MK form K, note 000003", a);
    row::<Whole<Note3, true, false>>("MKs form K, note 000003", a);
    row::<Whole<Note3, false, true>>("MK as defined, note 000003", a);
    macro_rules! ks { ($($b:ident)*) => { $(
        row::<KsOn<1, true, $b>>(&format!("KS g=1, {}", $b::NAME), b);
        row::<KsOn<2, true, $b>>(&format!("KS g=2, {}", $b::NAME), b);
        row::<KsOn<4, true, $b>>(&format!("KS g=4, {}", $b::NAME), b);
        row::<KsOn<8, true, $b>>(&format!("KS g=8, {}", $b::NAME), b);
        row::<KsOn<4, false, $b>>(&format!("KS plain g=4, {}", $b::NAME), b);
    )* } }
    ks!(Note3 Aws Crate Own);
}
