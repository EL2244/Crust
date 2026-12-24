//! The loop that hashes eight inputs ends.
use aggregate_list::{KEY_BYTES, expand};
use std::sync::mpsc::channel;
use std::time::Duration;

#[test]
fn an_expansion_ends() {
    let (send, receive) = channel();
    std::thread::spawn(move || send.send(expand(&[&[7; KEY_BYTES]]).is_ok()));
    assert_eq!(receive.recv_timeout(Duration::from_secs(30)), Ok(true));
}
