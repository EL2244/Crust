//! Parties as threads of one process, for tests and dry runs.

use crate::{Error, Link, Net, Result};
use std::io::ErrorKind;
use std::sync::mpsc::{Receiver, Sender, channel};

struct MemoryLink {
    outgoing: Sender<(u32, Vec<u8>)>,
    incoming: Receiver<(u32, Vec<u8>)>,
}

impl Link for MemoryLink {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        self.outgoing.send((depth, message.to_vec())).map_err(|_| Error::Io(ErrorKind::BrokenPipe.into()))
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        let (depth, received) =
            self.incoming.recv().map_err(|_| Error::Io(ErrorKind::UnexpectedEof.into()))?;
        if received.len() != message.len() {
            return Err(Error::Abort("message length"));
        }
        message.copy_from_slice(&received);
        Ok(depth)
    }
}

/// A full mesh: entry `i` is party `i`'s argument for [`named`].
pub fn mesh(parties: usize) -> Vec<Vec<Option<Box<dyn Link>>>> {
    let mut links: Vec<Vec<Option<Box<dyn Link>>>> =
        (0..parties).map(|_| (0..parties).map(|_| None).collect()).collect();
    for i in 0..parties {
        for j in 0..i {
            let ((to_j, from_i), (to_i, from_j)) = (channel(), channel());
            links[i][j] = Some(Box::new(MemoryLink { outgoing: to_j, incoming: from_j }));
            links[j][i] = Some(Box::new(MemoryLink { outgoing: to_i, incoming: from_i }));
        }
    }
    links
}

/// A party's channels. Threads of one process need no list of identities, so all get the same name.
pub fn named(links: Vec<Option<Box<dyn Link>>>) -> Net {
    Net::new(links, b"threads of one process")
}

/// Runs `party` once per party, each on its own thread, and returns the results in order.
pub fn run<T: Send>(parties: usize, party: impl Fn(Net) -> T + Sync) -> Vec<T> {
    std::thread::scope(|scope| {
        let threads: Vec<_> =
            mesh(parties).into_iter().map(|links| scope.spawn(|| party(named(links)))).collect();
        threads.into_iter().map(|thread| thread.join().expect("a party panicked")).collect()
    })
}
