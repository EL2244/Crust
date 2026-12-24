//! The coordinator's connections to one party.

use super::lock;
use super::wire::{self, Call};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex};
use std::thread::{Builder, JoinHandle};
use std::time::{Duration, Instant};
use tf_net::{Link, Result};
use tf_tcp::{Config, Switchboard};
use tf_threshold::PartyId;

/// The most calls that may be waiting for one party, which bounds what a silent party can tie up.
pub const MAX_CALLS: usize = 256;

/// The outcome of a call.
pub enum Answer {
    Given(Vec<u8>),
    Declined,
    Unreachable,
}

pub struct Remote {
    party: PartyId,
    board: Arc<Switchboard>,
    config: Config,
    /// Connections that no call is using, with the time of their last use.
    idle: Mutex<Vec<(Box<dyn Link>, Instant)>>,
    calls: AtomicUsize,
    /// The threads of the calls, until they are joined.
    threads: Mutex<Vec<JoinHandle<()>>>,
    /// When the party last answered, unless a connection has failed since.
    heard: Mutex<Option<Instant>>,
}

impl Remote {
    pub fn new(party: PartyId, board: Arc<Switchboard>, config: Config) -> Arc<Self> {
        Arc::new(Self {
            party,
            board,
            config,
            idle: Mutex::default(),
            calls: AtomicUsize::new(0),
            threads: Mutex::default(),
            heard: Mutex::default(),
        })
    }

    pub fn heard_within(&self, period: Duration) -> bool {
        lock(&self.heard).is_some_and(|heard| heard.elapsed() < period)
    }

    /// Makes a call in the background, on a connection of its own, and sends the outcome to `answers`.
    pub fn call(self: &Arc<Self>, call: &Call, answers: &Sender<(PartyId, Answer)>) {
        let (remote, sender, bytes, limit) =
            (Arc::clone(self), answers.clone(), call.to_bytes(), call.answer_limit());
        let converse = move || {
            let answer = remote.exchange(&bytes, limit);
            *lock(&remote.heard) = answer.is_ok().then(Instant::now);
            remote.finish(
                &sender,
                answer.map_or(Answer::Unreachable, |answer| answer.map_or(Answer::Declined, Answer::Given)),
            );
        };
        let room = self.calls.fetch_add(1, Relaxed) < MAX_CALLS;
        match room.then(|| Builder::new().spawn(converse)) {
            Some(Ok(thread)) => {
                let mut threads = lock(&self.threads);
                threads.extract_if(.., |thread| thread.is_finished()).for_each(|thread| drop(thread.join()));
                threads.push(thread);
            }
            _ => self.finish(answers, Answer::Unreachable),
        }
    }

    fn finish(&self, answers: &Sender<(PartyId, Answer)>, answer: Answer) {
        self.calls.fetch_sub(1, Relaxed);
        // The caller may have stopped waiting.
        let _ = answers.send((self.party, answer));
    }

    fn exchange(&self, call: &[u8], limit: usize) -> Result<Option<Vec<u8>>> {
        lock(&self.idle).retain(|(_, used)| used.elapsed() < wire::TIMEOUT / 2);
        let idle = lock(&self.idle).pop();
        let mut link = idle.map_or_else(|| self.board.call(&self.config, 0), |(link, _)| Ok(link))?;
        let answer = wire::send(&mut *link, Some(call)).and_then(|()| wire::receive(&mut *link, limit));
        match answer {
            Ok(_) => lock(&self.idle).push((link, Instant::now())),
            // If the party has restarted, its other connections are dead too.
            Err(_) => lock(&self.idle).clear(),
        }
        answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tf_tcp::{Peer, Profile};

    /// Declines every call.
    struct Declining;

    impl Link for Declining {
        fn send(&mut self, _: u32, _: &[u8]) -> Result<()> {
            Ok(())
        }

        fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
            message.fill(0xff);
            Ok(0)
        }
    }

    fn absent_party() -> Arc<Remote> {
        let peer = Peer { address: "127.0.0.1:1".parse().unwrap(), key: [0; 32] };
        Remote::new(
            0,
            Switchboard::new(Profile::LOOPBACK),
            wire::channel(0, [Some(peer), None], Profile::LOOPBACK),
        )
    }

    #[test]
    fn a_connection_is_used_again_for_half_of_the_timeout() {
        for (minutes, reused) in [(0, true), (29, true), (31, false)] {
            let remote = absent_party();
            lock(&remote.idle)
                .push((Box::new(Declining), Instant::now() - Duration::from_secs(60 * minutes)));
            assert_eq!(remote.exchange(&[], 0).is_ok(), reused);
            assert_eq!(lock(&remote.idle).len(), reused.into());
        }
    }

    #[test]
    fn calls_beyond_the_limit_are_not_made() {
        for (waiting, made) in [(MAX_CALLS - 1, true), (MAX_CALLS, false)] {
            let (remote, (sender, answers)) = (absent_party(), std::sync::mpsc::channel());
            lock(&remote.idle).push((Box::new(Declining), Instant::now()));
            remote.calls.store(waiting, Relaxed);
            remote.call(&Call::List, &sender);
            assert_eq!(matches!(answers.recv().unwrap().1, Answer::Declined), made);
            assert_eq!(remote.calls.load(Relaxed), waiting);
            assert!(
                remote.heard_within(Duration::from_secs(60)) == made && !remote.heard_within(Duration::ZERO)
            );
        }
    }
}
