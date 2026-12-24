//! The meter books known blocks to the right owner, also across threads, and blocks of the driver to no party.
use party_heap::heap::{self, Heap, Owner};
use party_heap::{Meter, Phase, To};

const MB: usize = 1_000_000;

/// The figures less what small blocks add.
fn whole(heap: Heap) -> [isize; 3] {
    [heap.peak, heap.between, heap.now].map(|x| (x + 50_000) / MB as isize)
}

#[test]
fn known_blocks_are_booked() {
    let (mut meter, mut kept) = (Meter::new(3).with_long_steps(), vec![Vec::new(); 3]);
    let message = vec![1u8; 2 * MB];
    heap::start();
    meter.begin(Phase::Offline);
    // Party i keeps i + 1 MB, needs 5 MB more in the call, and sends 3 MB.
    let replies = meter.round(&[0, 2], &mut kept, To::All(&message), |i, own: &mut Vec<u64>, _| {
        own.reserve_exact((i + 1) * MB / 16);
        own.reserve_exact((i + 1) * MB / 8);
        let (scratch, reply) = (vec![0u128; 5 * MB / 16], vec![0u8; 3 * MB]);
        drop(std::hint::black_box(scratch));
        Ok::<_, ()>(reply)
    });
    let [first, silent, last] = [0, 1, 2].map(|i| whole(heap::of(Owner::Party(i))));
    assert_eq!([first, silent, last], [[11, 1, 1], [0, 0, 0], [13, 3, 3]]);
    assert_eq!(whole(heap::fullest(0..3)), last);
    assert_eq!(whole(heap::of(Owner::Coordinator)), [0, 0, 6]);
    meter.coordinator(|| drop(replies));
    assert_eq!(whole(heap::of(Owner::Coordinator)), [6, 0, 0]);
    // The driver frees a block of a party, on another thread than the one that took it.
    kept[2] = Vec::new();
    assert_eq!(whole(heap::of(Owner::Party(2))), [13, 3, 0]);
    // The control: the plain meter inside books the same work to no party.
    heap::start();
    (*meter).local(&[1], &mut kept, |_, own| own.reserve_exact(4 * MB / 8));
    assert_eq!(whole(heap::of(Owner::Party(1))), [0, 0, 0]);
    meter.local(&[1], &mut kept, |_, own| own.reserve_exact(8 * MB / 8));
    assert_eq!(whole(heap::of(Owner::Party(1))), [8, 8, 8]);
    // A new count starts from what is held, a block that never grew is booked too, and the driver takes over no block.
    assert_eq!(whole(heap::of(Owner::Party(2))), [0, 0, 0]);
    meter.local(&[2], &mut kept, |_, own| *own = Vec::with_capacity(2 * MB / 8));
    kept[1].reserve_exact(9 * MB / 8);
    heap::start();
    let [grown, fresh] = [1, 2].map(|i| heap::of(Owner::Party(i)));
    assert_eq!([whole(grown), whole(fresh)], [[9, 9, 9], [2, 2, 2]]);
    assert!(grown.before == grown.now && fresh.before == fresh.now);
}
