//! The draw of a vector ends with its last coefficient.
use glaze_lasting_samples::inner::{Label, Use};
use std::sync::mpsc::channel;
use std::time::Duration;

#[test]
fn a_vector_ends() {
    let label = Label { setup: [1; 64], prover: 0, run: [2; 64], using: Use::Setup };
    let (done, wait) = channel();
    std::thread::spawn(move || done.send(label.vector(0, 1).len()));
    assert_eq!(wait.recv_timeout(Duration::from_secs(30)), Ok(256));
}
