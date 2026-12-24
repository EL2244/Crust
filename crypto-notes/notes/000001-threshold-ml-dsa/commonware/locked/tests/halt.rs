//! Four actors on a runtime with threads and a real file system.

use chain_locked::desk::{Desk, Request};
use chain_locked::prepare::wire::{Head, JOIN, REPLY};
use chain_locked::prepare::{self, Config};
use chain_scheme::{Plain, mocks::parties};
use commonware_actor::{Feedback, Unreliable};
use commonware_cryptography::ed25519::PublicKey;
use commonware_macros::select;
use commonware_p2p::{
    BlockedSubscription, Blocker, CheckedSender, LimitedSender, Message, Receiver, Recipients,
};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock, IoBufs, Runner, Storage, Supervisor, tokio};
use commonware_utils::channel::{mpsc, oneshot};
use commonware_utils::test_rng;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::time::{Duration, SystemTime};
use std::{collections::BTreeMap, num::NonZeroUsize};

type Ends = Arc<BTreeMap<PublicKey, mpsc::UnboundedSender<Message<PublicKey>>>>;

/// A member's end of the links. It notes when the member has joined.
#[derive(Clone)]
struct Wire(PublicKey, Ends, Arc<AtomicBool>, Vec<PublicKey>);

impl LimitedSender for Wire {
    type PublicKey = PublicKey;
    type Checked<'a> = Wire;

    fn check(&mut self, recipients: Recipients<PublicKey>) -> Result<Wire, SystemTime> {
        let Recipients::One(to) = recipients else { panic!("one recipient") };
        Ok(Wire(self.0.clone(), self.1.clone(), self.2.clone(), vec![to]))
    }
}

impl CheckedSender for Wire {
    type PublicKey = PublicKey;

    fn recipients(&self) -> Vec<PublicKey> {
        self.3.clone()
    }

    fn send(self, message: impl Into<IoBufs> + Send, _: bool) -> Unreliable<Feedback> {
        let message = message.into().coalesce();
        self.2.fetch_or(Head::read(message.as_ref()).unwrap().0.kind == REPLY + JOIN, SeqCst);
        let _ = self.1[&self.3[0]].send((self.0, message));
        Unreliable::new(Feedback::Ok)
    }
}

impl Blocker for Wire {
    type PublicKey = PublicKey;

    fn block(&mut self, _: PublicKey) -> Feedback {
        Feedback::Ok
    }

    fn blocked(&mut self) -> BlockedSubscription<PublicKey> {
        unimplemented!()
    }
}

#[derive(Debug)]
struct Inbox(mpsc::UnboundedReceiver<Message<PublicKey>>);

impl Receiver for Inbox {
    type Error = std::io::Error;
    type PublicKey = PublicKey;

    async fn recv(&mut self) -> Result<Message<PublicKey>, Self::Error> {
        self.0.recv().await.ok_or(std::io::ErrorKind::BrokenPipe.into())
    }

    fn capacity(&self) -> NonZeroUsize {
        NonZeroUsize::MIN
    }
}

/// Member 0 halts while it deals, or once it has a card. The result is the number of its tasks and steps that still hold
/// its lasting secret when the halt is done, and its files before and after.
fn halted(views: usize, deals: bool) -> (usize, usize, usize) {
    let folder = std::env::temp_dir().join(format!("chain-locked-halt-{}-{deals}", std::process::id()));
    let runner = tokio::Runner::new(tokio::Config::new().with_storage_directory(folder.clone()));
    let seen = runner.start(|context| async move {
        let fixture = parties::<Plain, _>(&mut test_rng(), b"chain", 4).0;
        let (ends, inboxes): (Vec<_>, Vec<_>) = (0..4).map(|_| mpsc::unbounded_channel()).unzip();
        let ends: Ends = Arc::new(fixture.participants.iter().cloned().zip(ends).collect());
        let mut nodes = Vec::new();
        for (i, inbox) in inboxes.into_iter().enumerate() {
            let config = Config {
                views,
                spares: (2, 1),
                deployment: [3; 32],
                lasting: Arc::new([i as u8; 32].into()),
                partition: format!("sessions-{i}"),
                patience: Duration::from_secs(600),
                wait: Duration::from_secs(60),
                rate: 50_000,
                strategy: Sequential,
            };
            let wire = Wire(fixture.participants[i].clone(), ends.clone(), Arc::default(), Vec::new());
            let (desk, (requests, asked)) = (Desk::default(), mpsc::unbounded_channel());
            nodes.push((config.lasting.clone(), wire.2.clone(), desk.clone(), requests.clone()));
            let context = context.child("prepare").with_attribute("member", i);
            prepare::start(context, config, wire.clone(), (wire, Inbox(inbox)), desk, asked);
            assert!(requests.send(Request::Begin { party: fixture.schemes[i].clone(), epoch: 7 }).is_ok());
        }
        // The test and the actor hold the secret, and so do the member's task and the step that deals.
        let (lasting, joined, desk, requests) = &nodes[0];
        let (more, end) = (|| Arc::strong_count(lasting) - 2, context.current() + Duration::from_secs(300));
        while if deals { !joined.load(SeqCst) || more() < 2 } else { desk.lock().cards.is_empty() } {
            assert!(context.current() < end, "the try gets so far");
            context.sleep(Duration::from_millis(1)).await;
        }
        let before = context.scan("sessions-0").await.map_or(0, |files| files.len());
        let (reply, done) = oneshot::channel();
        assert!(requests.send(Request::Halt(reply)).is_ok());
        select! {
            done = done => done.unwrap(),
            _ = context.sleep_until(end) => panic!("the halt ends"),
        }
        (more(), before, context.scan("sessions-0").await.map_or(0, |files| files.len()))
    });
    let _ = std::fs::remove_dir_all(folder);
    seen
}

#[test]
fn a_halt_waits_for_the_step_that_is_under_way() {
    assert_eq!(halted(2048, true), (0, 0, 0));
}

#[test]
fn a_session_is_stored_and_a_halt_erases_it() {
    assert_eq!(halted(16, false), (0, 1, 0));
}
