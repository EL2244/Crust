//! What a copied dealer shows in the link of the engine on seeds, counted on Nunatak on cores and on Serac.
#![forbid(unsafe_code)]

pub mod bits;
pub mod link;
pub mod nunatak;
pub mod residues;
pub mod serac;

/// The values of a call on each item, in order, from four threads.
pub fn each<A: Sync, B: Send>(items: &[A], call: impl Fn(&A) -> B + Sync) -> Vec<B> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        let take =
            || Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).filter(|&i| i < items.len());
        std::iter::from_fn(take).map(|i| (i, call(&items[i]))).collect::<Vec<_>>()
    };
    let mut all: Vec<_> = std::thread::scope(|s| {
        let start = |_| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, work).unwrap();
        (0..4).map(start).collect::<Vec<_>>().into_iter().flat_map(|x| x.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}
