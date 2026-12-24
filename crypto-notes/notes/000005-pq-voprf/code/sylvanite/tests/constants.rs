//! A bit that flips in the program's copy of g changes no answer of a loaded key, and stops later loads.
#![cfg(target_os = "linux")]
use sylvanite::{Error, P192T, Server};
use sylvanite_core::params_prf::PRF_G;

unsafe extern "C" {
    fn mprotect(at: usize, len: usize, rights: i32) -> i32;
}

#[test]
fn a_flip_in_g_is_caught() {
    let (s, _) = Server::<P192T>::from_seed(&[1; sylvanite_core::params::DIGEST_BYTES]).unwrap();
    let (sk, y) = (s.to_bytes(), s.evaluate(b"x", b"").unwrap());
    let g: Vec<u8> = PRF_G[..2].iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut found = 0;
    // Some linkers put constants in the segment of the code.
    for line in std::fs::read_to_string("/proc/self/maps").unwrap().lines().filter(|l| (l.contains(" r--p ") || l.contains(" r-xp ")) && l.contains("constants")) {
        let [a, b] = [0, 1].map(|i| usize::from_str_radix(line.split(['-', ' ']).nth(i).unwrap(), 16).unwrap());
        assert_eq!(unsafe { mprotect(a, b - a, 7) }, 0);
        let part = unsafe { std::slice::from_raw_parts(a as *const u8, b - a) }.to_vec();
        for i in (0..=part.len() - 16).filter(|&i| part[i..i + 16] == g) {
            unsafe { ((a + i) as *mut u8).write_volatile(part[i] ^ 4) };
            found += 1;
        }
    }
    assert!(found > 0);
    assert_eq!(s.evaluate(b"x", b""), Ok(y));
    assert_eq!(Server::<P192T>::from_bytes(&sk).err(), Some(Error::Fault));
}
