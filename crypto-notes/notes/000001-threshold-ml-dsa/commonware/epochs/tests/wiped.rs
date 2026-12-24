//! An erased seed leaves the memory of the process. The node runs on files, and the test reads all memory of its
//! process through /proc/self/mem, so it has a program of its own.
#![cfg(target_os = "linux")]

use chain_epochs::{Block, Channels, Config, Lists, Params, start, store::install};
use chain_scheme::{Backend, Plain, VoteKey};
use commonware_actor::{Feedback, Unreliable};
use commonware_cryptography::{
    Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::{
    BlockedSubscription, Blocker, CheckedSender, LimitedSender, Message, Receiver, Recipients,
    utils::StaticProvider,
};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock as _, IoBufs, Runner as _, Supervisor as _, tokio};
use commonware_utils::{channel::ring, ordered::Map};
use std::{
    fs::File,
    hint::black_box,
    num::NonZeroUsize,
    os::unix::fs::FileExt,
    time::{Duration, SystemTime},
};
use zeroize::Zeroizing;

/// A network on which nothing arrives.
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
        let (sender, receiver) = ring::channel(NonZeroUsize::MIN);
        std::mem::forget(sender);
        receiver
    }
}

/// The seed of the vote key and the secret of the service, with all bits flipped so that this table is not found.
static FLIPPED: [[u8; 32]; 2] = [*b"the seed of a vote key, 32 bytes", *b"and the secret of a service, too"];

fn secret(k: usize) -> Box<Zeroizing<[u8; 32]>> {
    let mut secret = Box::new(Zeroizing::new([0; 32]));
    (0..32).for_each(|i| secret[i] = !black_box(FLIPPED[k][i]));
    secret
}

/// The places in writable memory that hold the last 8 bytes of a secret. The allocator writes over the first bytes of
/// a block that is freed.
fn copies() -> usize {
    let (memory, mut bytes, mut found) =
        (File::open("/proc/self/mem").unwrap(), Zeroizing::new(vec![0; 1 << 16]), 0);
    let own = bytes.as_ptr() as u64..bytes.as_ptr() as u64 + (1 << 16);
    for line in
        std::fs::read_to_string("/proc/self/maps").unwrap().lines().filter(|line| line.contains(" rw"))
    {
        let mut ends = line.split(['-', ' ']).map(|word| u64::from_str_radix(word, 16).unwrap());
        let (mut at, end) = (ends.next().unwrap(), ends.next().unwrap());
        while at + 8 <= end {
            let size = bytes.len().min((end - at) as usize);
            // Another thread may have given the range back.
            if memory.read_exact_at(&mut bytes[..size], at).is_ok() {
                let shows = |window: &[u8], k: usize| (0..8).all(|i| !window[i] == FLIPPED[k][24 + i]);
                let places =
                    bytes[..size].windows(8).enumerate().filter(|(i, _)| !own.contains(&(at + *i as u64)));
                found += places.filter(|(_, window)| shows(window, 0) || shows(window, 1)).count();
            }
            at += size as u64 - 7;
        }
    }
    found
}

/// The node runs as a member, stops, and starts on an empty chain store, where it erases its key.
#[test]
fn an_erased_seed_is_nowhere_in_memory() {
    let folder = std::env::temp_dir().join(format!("chain-epochs-{}", std::process::id()));
    let params = Params {
        length: 4,
        refresh: 0,
        quiet: 1,
        extra: 0,
        distinct: false,
        labelled: false,
        addressed: false,
        form: 0,
        max_members: 4,
        max_items: 4,
        max_payload: 8,
    };
    let mut ids: Vec<_> = (0..4).map(|i| PrivateKey::from_seed(i).public_key()).collect();
    ids.sort();
    let key =
        |i| VoteKey::new(if i == 0 { Plain::generate(&secret(0)).1 } else { Plain::generate(&[i; 32]).1 });
    let members = Map::from_iter_dedup(ids.iter().cloned().zip((0..4).map(key)));
    let genesis = Block::genesis(&params, members, &[0; 32]).unwrap();
    let runner = tokio::Runner::new(tokio::Config::new().with_storage_directory(folder.clone()));
    let seen = runner.start(|context| async move {
        install(context.child("install"), "keys".into(), &secret(0), &secret(1)).await;
        let mut seen = vec![copies()];
        for life in ["first", "second"] {
            let pair = || (Null, Null);
            let (votes, certificates, resolver) = (pair(), pair(), pair());
            let channels = Channels {
                votes,
                certificates,
                resolver,
                backfill: pair(),
                broadcast: pair(),
                gossip: pair(),
            };
            let config = Config::<_, Plain, _, _, _, _> {
                me: ids[0].clone(),
                params,
                genesis: genesis.clone(),
                form: Lists,
                blocker: Null,
                peers: StaticProvider::new(0, genesis.named().unwrap().keys().clone()),
                directory: Box::new(()),
                observer: Box::new(()),
                strategy: Sequential,
                partition: life.into(),
                key_partition: "keys".into(),
                bootstrap: Vec::new(),
                walk: false,
                trusted: None,
                attest_every: 0,
                payload: 8,
                timeout: Duration::from_millis(100),
                tick: Duration::from_millis(100),
            };
            let (node, handle) = start(context.child(life), config, channels);
            assert_eq!(node.status().await.unwrap().signer, life == "first");
            context.sleep(Duration::from_millis(250)).await;
            seen.push(copies());
            handle.abort();
            let _ = handle.await;
            seen.push(copies());
        }
        seen
    });
    std::fs::remove_dir_all(folder).unwrap();
    // The running member holds both secrets, which is also the control.
    assert!(seen[1] >= 2, "{seen:?}");
    assert_eq!([seen[0], seen[2], seen[3], seen[4]], [0; 4], "{seen:?}");
}
