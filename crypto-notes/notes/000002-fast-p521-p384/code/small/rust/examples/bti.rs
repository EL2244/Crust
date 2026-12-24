//! Runs all operations while branch targets are enforced on the program's own code (make check-rust-bti). With an argument it
//! jumps behind a landing pad, which has to stop it.
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
fn main() {
    use fastp::*;
    extern "C" {
        fn mprotect(at: usize, size: usize, prot: i32) -> i32;
    }
    extern "C" fn target() {}
    fn all<const L: usize>(words: &mut [Vec<u64>; 3], w: &mut Work, cpu: Cpu) -> Result<(), Error> {
        let [curve, key, peer] = words;
        let (c, d, k, mut x) = (Curve::<L>::new(curve, w, cpu)?, Secret([1; L]), Secret([1; L]), Secret::zero());
        let (q, rs) = (c.public_key(w, &d)?, c.sign(w, &d, &k, &[7; 64])?);
        let (key, peer) = (c.prepare_key(w, &mut key[..], &q)?, c.prepare_peer(w, &mut peer[..], &q, &Secret([7; 32]))?);
        c.ecdh(w, &mut x, &d, &q, &Secret([7; 32]))?;
        c.ecdh_prepared(w, &mut x, &d, &peer)?;
        c.verify(w, &q, &[7; 64], &rs)?;
        c.verify_prepared(w, &key, &[7; 64], &rs)
    }
    let here = target as *const () as usize;
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let range = |l: &str| l.split([' ', '-']).take(2).map(|x| usize::from_str_radix(x, 16).unwrap()).collect::<Vec<_>>();
    let text = maps.lines().map(range).find(|r| r[0] <= here && here < r[1]).unwrap();
    let (control, cpu) = (std::env::args().len() > 1, Cpu::detect());
    let (mut words, mut w) = ([vec![0; CURVE_WORDS], vec![0; KEY_WORDS], vec![0; PEER_WORDS]], Work::new());
    let guard = |bti: i32| unsafe { mprotect(text[0], text[1] - text[0], 5 | bti) };
    assert_eq!(guard(16), 0); // PROT_BTI; std has no landing pads, so none of it runs until the guard is off
    if control {
        unsafe { std::mem::transmute::<usize, extern "C" fn()>(std::hint::black_box(here + 4))() };
    }
    let results = [cpu, cpu.only(!Cpu::SVE2), cpu.only(Cpu::A64), cpu.only(0)]
        .map(|cpu| all::<48>(&mut words, &mut w, cpu).and(all::<66>(&mut words, &mut w, cpu)));
    guard(0);
    assert!(results.iter().all(|r| r.is_ok()));
    println!("ok");
}

#[cfg(not(all(target_arch = "aarch64", target_os = "linux")))]
fn main() {}
