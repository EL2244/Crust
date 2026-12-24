//! A state waits inside the caller's future, which is freed unwiped once the state has moved out of it.
use chain_handshake::{Dialer, Listener, SYN};

#[test]
fn the_states_hold_no_secret_in_place() {
    let (pointer, vector) = (size_of::<usize>(), size_of::<Vec<u8>>());
    assert_eq!(size_of::<Dialer>(), pointer + SYN.next_multiple_of(pointer) + 2 * vector);
    assert_eq!(size_of::<Listener>(), pointer + 3 * vector);
}
