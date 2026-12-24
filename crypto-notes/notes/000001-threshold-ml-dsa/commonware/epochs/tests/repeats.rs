//! Nodes on a source of random bytes that repeats.

mod forge;
mod testnet;

use bytes::Bytes;
use chain_core::{client::Client, vote};
use chain_epochs::{Block, Members, mailbox::Status};
use chain_scheme::{Party, VoteKey, VoteSecret, Voters};
use commonware_runtime::{
    Runner as _,
    deterministic::{BoxDynRng, Config, Runner},
};
use commonware_utils::TestRng;
use forge::list;
use rand_core::{TryCryptoRng, TryRng};
use std::{
    convert::Infallible,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering::SeqCst},
    },
};
use testnet::{Id, Options, Testnet, encoded, find_seed, key, params};

const ALL: [usize; 4] = [0, 1, 2, 3];

/// A generator that gives one fixed string for each draw of 32 bytes while the flag is set.
struct Source(TestRng, Arc<AtomicBool>);

impl TryRng for Source {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        self.0.try_next_u32()
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        self.0.try_next_u64()
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Infallible> {
        if dest.len() == 32 && self.1.load(SeqCst) {
            dest.fill(9);
            return Ok(());
        }
        self.0.try_fill_bytes(dest)
    }
}

impl TryCryptoRng for Source {}

fn runner(seed: u64) -> (Runner, Arc<AtomicBool>) {
    let stuck = Arc::new(AtomicBool::new(false));
    let source: BoxDynRng = Box::new(Source(TestRng::new(seed), stuck.clone()));
    (Runner::new(Config::default().with_rng(source)), stuck)
}

/// The key that node `i` offers on the fixed string.
async fn offer(net: &Testnet, stuck: &AtomicBool, i: usize) -> VoteKey {
    stuck.store(true, SeqCst);
    let offered = net.node(i).offer().await.expect("an offer");
    stuck.store(false, SeqCst);
    offered
}

/// All members pass to a new term on new keys. Member 0 draws its key on the fixed string if `repeats` is set.
async fn turn(net: &Testnet, stuck: &AtomicBool, repeats: bool) -> Status<Id> {
    let mut change = net.change(1, &ALL, if repeats { &[] } else { &[0] }).await;
    if repeats {
        let offered = offer(net, stuck, 0).await;
        change.names = change.names.map_values(|id, _| (*id == net.ids[0]).then(|| offered.clone()));
    }
    let before = net.status(0).await.origin.height;
    assert!(net.submit(&change, &[1, 2, 3]).await);
    net.pass_turn(&ALL, before).await;
    net.status(0).await
}

/// Whether a client that stands at the start of `term` takes a turn of the thief's own, attested by each key of this
/// term that the disks give.
fn long_range(net: &Testnet, client: &Client, term: &Status<Id>, disks: &[Vec<u8>]) -> bool {
    let own: Members<Id> = term.members.map_values(|id, _| key(&id.as_ref().try_into().unwrap()));
    let (domain, height) = (term.origin.digest(), term.origin.height + net.params.length);
    let forged =
        Block::new(&net.params, height, [7; 48], domain, vec![], Some(own.clone()), Bytes::new()).unwrap();
    let header = forged.header();
    let place = |i: usize| {
        let seed = find_seed(disks.get(i)?, &term.members.values()[i])?;
        Party::signer(Voters::new(domain, &term.members)?, &net.ids[i], VoteSecret::from_seed(&seed))
    };
    let stolen: Vec<_> = ALL.into_iter().filter_map(place).collect();
    let attestations = list(&stolen, &vote::attestation(height, &header.digest()));
    client.clone().turn(header, &attestations, &encoded(&net.params, &own))
}

/// Member 0 draws the same bytes two terms apart. A thief holds two keys of the first of these terms, one short of a
/// quorum, and reads the disk of member 0 in the last. On raw draws this disk holds the erased key again.
#[test]
fn bytes_that_repeat_two_terms_apart_forge_no_turn() {
    let (runner, stuck) = runner(40);
    runner.start(|context| async move {
        let mut net = Testnet::new(context, params(8, 0), 4, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&ALL, 2).await;
        let first = turn(&net, &stuck, true).await;
        let mut client = net.client();
        net.walk(&mut client, 1).await;
        assert_eq!(client.height(), first.origin.height);
        let backups = [0, 1, 2].map(|i| net.read_disk(i));
        let with = |disk: Vec<u8>| [disk, backups[1].clone(), backups[2].clone()];

        // The control: a copy of the third key completes the quorum.
        assert!(long_range(&net, &client, &first, &backups));
        turn(&net, &stuck, false).await;
        assert!(!long_range(&net, &client, &first, &with(net.read_disk(0))));
        let third = turn(&net, &stuck, true).await;
        assert!(find_seed(&net.read_disk(0), &third.members.values()[0]).is_some());
        assert!(!long_range(&net, &client, &first, &with(net.read_disk(0))));
    });
}

#[test]
fn two_members_on_the_same_bytes_draw_two_keys() {
    let (runner, stuck) = runner(41);
    runner.start(|context| async move {
        let mut net = Testnet::new(context, params(8, 0), 4, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&ALL, 2).await;
        let offered = [offer(&net, &stuck, 0).await, offer(&net, &stuck, 1).await];
        assert_ne!(offered[0], offered[1]);
        assert!(!offered.contains(&key(&[9; 32])));
    });
}
