//! The store of sessions on a real file system.

use chain_locked::desk::{Desk, Request};
use chain_locked::prepare::{self, Config};
use chain_scheme::Plain;
use commonware_actor::{Feedback, Unreliable};
use commonware_cryptography::ed25519::PublicKey;
use commonware_p2p::{
    BlockedSubscription, Blocker, CheckedSender, LimitedSender, Message, Receiver, Recipients,
};
use commonware_parallel::Sequential;
use commonware_runtime::{Blob, Clock, IoBufs, Runner, Storage, Supervisor, tokio};
use commonware_utils::channel::{mpsc, oneshot};
use std::num::NonZeroUsize;
use std::time::{Duration, SystemTime};

#[derive(Clone, Debug)]
struct Null;

impl LimitedSender for Null {
    type PublicKey = PublicKey;
    type Checked<'a> = Null;

    fn check(&mut self, _: Recipients<PublicKey>) -> Result<Null, SystemTime> {
        Ok(Null)
    }
}

impl CheckedSender for Null {
    type PublicKey = PublicKey;

    fn recipients(&self) -> Vec<PublicKey> {
        Vec::new()
    }

    fn send(self, _: impl Into<IoBufs> + Send, _: bool) -> Unreliable<Feedback> {
        Unreliable::new(Feedback::Ok)
    }
}

impl Receiver for Null {
    type Error = std::io::Error;
    type PublicKey = PublicKey;

    async fn recv(&mut self) -> Result<Message<PublicKey>, Self::Error> {
        std::future::pending().await
    }

    fn capacity(&self) -> NonZeroUsize {
        NonZeroUsize::MIN
    }
}

impl Blocker for Null {
    type PublicKey = PublicKey;

    fn block(&mut self, _: PublicKey) -> Feedback {
        Feedback::Ok
    }

    fn blocked(&mut self) -> BlockedSubscription<PublicKey> {
        unimplemented!()
    }
}

/// The entries that are left after an erasure, or an error if the actor stopped the process. A second link to the
/// file counts while it shows the old bytes.
fn erased(stray: bool, halts: bool) -> std::thread::Result<usize> {
    let folder = std::env::temp_dir().join(format!("chain-locked-{}-{stray}-{halts}", std::process::id()));
    let (inner, link) = (folder.join("sessions"), folder.join("link"));
    let runner = tokio::Runner::new(tokio::Config::new().with_storage_directory(folder.clone()));
    let left = std::thread::spawn(move || {
        runner.start(|context| async move {
            let blob = context.open("sessions", &[0; 24]).await.unwrap().0;
            blob.write_at(0, vec![7; 64], Default::default()).await.unwrap();
            blob.sync().await.unwrap();
            drop(blob);
            let file = std::fs::read_dir(&inner).unwrap().next().unwrap().unwrap().path();
            std::fs::hard_link(file, &link).unwrap();
            let shows = || std::fs::read(&link).unwrap().windows(64).any(|bytes| bytes == [7; 64]);
            assert!(shows());
            if stray {
                std::fs::create_dir(inner.join("lost+found")).unwrap();
            }
            let config = Config {
                views: 16,
                spares: (2, 1),
                deployment: [3; 32],
                lasting: Default::default(),
                partition: "sessions".into(),
                patience: Duration::from_secs(10),
                wait: Duration::from_secs(1),
                rate: 5_000,
                strategy: Sequential,
            };
            let (requests, inbox) = mpsc::unbounded_channel::<Request<PublicKey, Plain>>();
            prepare::start(context.child("prepare"), config, Null, (Null, Null), Desk::default(), inbox);
            if halts {
                // The reply comes after the last of many files has gone.
                for name in 1..50 {
                    context.open("sessions", &[name; 24]).await.unwrap().0.sync().await.unwrap();
                }
                let (reply, erased) = oneshot::channel();
                assert!(requests.send(Request::Halt(reply)).is_ok());
                erased.await.unwrap();
            } else {
                assert!(requests.send(Request::Erase { below: 5, above: 6 }).is_ok());
                context.sleep(Duration::from_millis(500)).await;
            }
            std::fs::read_dir(inner).unwrap().count() + usize::from(shows())
        })
    });
    let left = left.join();
    std::fs::remove_dir_all(folder).unwrap();
    left
}

#[test]
fn files_are_overwritten_and_a_store_that_cannot_be_read_stops_the_node() {
    for halts in [false, true] {
        assert!(erased(false, halts).is_ok_and(|left| left == 0) && erased(true, halts).is_err());
    }
}
