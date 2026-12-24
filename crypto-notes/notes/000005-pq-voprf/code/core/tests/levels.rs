use sylvanite_core::{keccak, ntt::Ntt, xof, zq::Zq};
use sylvanite_ct::cpu::{Level, level, limit};

fn run() -> (Vec<u8>, Vec<u64>, [keccak::X4; 25]) {
    let mut out = vec![0u8; 500];
    xof::shake256(b"abc", &mut out);
    out.extend(xof::hash4([1, 2, 3, 4], &[[5, 6, 7, 8]; 40]).as_flattened().iter().flat_map(|w| w.to_le_bytes()));
    let z = Zq::new(1073479681);
    let mut a: Vec<u64> = (0..1024).collect();
    let psi = (2..).map(|g| z.pow(g, (z.q - 1) >> 9)).find(|&p| z.pow(p, 256) == z.q - 1).unwrap();
    Ntt::new(&z, 8, psi).fwd(&z, &mut a);
    let mut s = std::array::from_fn(|i| std::array::from_fn(|l| (4 * i + l) as u64));
    (0..1000).for_each(|_| keccak::f1600x4(&mut s));
    (out, a, s)
}

#[test]
fn all_levels_agree() {
    #[cfg(target_arch = "x86_64")]
    {
        use std::is_x86_feature_detected as f;
        let v3 = f!("avx2") && f!("bmi1") && f!("bmi2") && f!("lzcnt") && f!("movbe") && f!("popcnt") && f!("fma") && f!("f16c");
        let v4 = v3 && f!("avx512f") && f!("avx512bw") && f!("avx512cd") && f!("avx512dq") && f!("avx512vl");
        assert!((level() < Level::V3 || v3) && (level() < Level::V4 || v4));
    }
    let best = run();
    for l in [Level::V3, Level::Base] {
        limit(l);
        assert!(level() <= l);
        assert_eq!(run(), best);
    }
}
