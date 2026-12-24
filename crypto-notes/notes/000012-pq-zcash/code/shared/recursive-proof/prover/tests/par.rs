//! The parallel loops on four threads: callers on several threads, a loop inside a loop, and a panic inside a loop.
use prover::par;

#[test]
fn loops_on_four_threads() {
    std::env::set_var("THREADS", "4");
    let sum =
        |k: usize| par::map(64, |i| (0..1000).map(|j| std::hint::black_box(i * j + k)).sum::<usize>()).iter().sum::<usize>();
    std::thread::scope(|s| {
        for k in 0..4 {
            s.spawn(move || (0..2000).for_each(|_| assert_eq!(sum(k), 2016 * 499500 + 64000 * k)));
        }
    });
    assert_eq!(par::map(8, sum), (0..8).map(sum).collect::<Vec<_>>());
    std::panic::set_hook(Box::new(|_| ()));
    for bad in 0..64 {
        assert!(std::panic::catch_unwind(|| par::map(64, |i| assert!(i != bad || sum(0) == 0))).is_err());
    }
    assert_eq!(sum(0), 2016 * 499500);
}
