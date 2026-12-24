//! Signs many messages with a dealer and the ideal test, and prints the mean attempts and the pass rate of the format
//! (a development aid; the rows come from benches/rows.rs). Run: cargo run --release -p glaze --features lab
//! --example toy -- T N COUNT [65 | 87], with N = T, where 87 takes ML-DSA-87's row with Rime-87's key.
use glaze::lab::Lab;
use glaze::params;

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let (t, n, count) = (
        args.first().copied().unwrap_or(8),
        args.get(1).copied().unwrap_or(8),
        args.get(2).copied().unwrap_or(20),
    );
    let lab = if args.get(3).copied() == Some(87) {
        let row = params::find(params::Format::MlDsa87, t, n, t, params::WIDTHS_RIME_87, 11).expect("a row");
        Lab::deal_for(row, &[1u8; 32]).expect("dealt")
    } else {
        Lab::deal(t, n, &[1u8; 32]).expect("dealt")
    };
    let (mut attempts, mut passed, mut format, mut void, mut signed) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut gap = 0i64;
    let now = std::time::Instant::now();
    for k in 0..count {
        let msg = format!("message {k}");
        let mut seed = [0u8; 32];
        seed[..8].copy_from_slice(&(k as u64).to_le_bytes());
        let (sig, st) = lab.sign(&seed, msg.as_bytes());
        if let Some(sig) = sig {
            assert!(harness::stock::verifies(&lab.public.pk, &[], msg.as_bytes(), &sig));
            signed += 1;
        }
        attempts += st.attempts;
        passed += st.passed;
        format += st.format;
        void += st.void;
        gap = gap.max(st.gap);
    }
    let a = attempts as f64 / signed as f64;
    println!(
        "{t} of {n}: {signed} signatures, attempts {a:.1} +- {:.1}, passed {passed}, format failures {format}, void {void}, party 0's largest gap {:.2e} nat, {:.1} s",
        (a * (a - 1.0) / signed as f64).sqrt(),
        gap as f64 / 594_847_489_797.0,
        now.elapsed().as_secs_f64()
    );
}
