//! The secrets of a session end in memory at a halt, at the local deadline and with their epoch. The test reads the
//! heap of its process through /proc/self/mem, so it has a program of its own.
#![cfg(target_os = "linux")]

mod testnet;

use bytes::Bytes;
use chain_epochs::{Block, Form};
use chain_prepared::{mocks::Cheat, service::identity};
use chain_scheme::{Digest48, Party, RustCrypto, VoteSecret, Voters};
use commonware_codec::Encode as _;
use commonware_consensus::{
    simplex::types::{Certificate, Finalization, Finalize, Proposal},
    types::{Epoch, Round, View},
};
use commonware_p2p::{Recipients, Sender as _};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock as _, Runner as _,
    deterministic::{BoxDynRng, Config, Context, Runner},
};
use commonware_utils::{TestRng, non_empty};
use rand_core::{TryCryptoRng, TryRng};
use std::{
    convert::Infallible,
    fs::File,
    hint::black_box,
    io::Read as _,
    os::unix::fs::FileExt,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering::SeqCst},
    },
    thread,
    time::Duration,
};
use testnet::{Id, L, Shape, Testnet, genesis_seed, genesis_service};
use varve::{
    Step, hash,
    session::{phase_seed, process_seed},
    wire::Digest,
};
use zeroize::Zeroize;

/// Eight bytes of each secret of node 0, with all bits flipped so that this table is not found. The first three
/// belong to its keys for sessions: the secret of 64 bytes, the secret of its short keys and the key K of ML-DSA.
/// The seeds of ML-KEM and ML-DSA live within calls alone. Then follow the fresh bytes of its session, the seed of
/// this process and the seed that it carries on to the keys.
static SOUGHT: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];
const KEYS: u64 = 0b111;
const FRESH: u64 = 1 << 5;
const PROCESS: u64 = 1 << 6;
const CARRIED: u64 = 1 << 7;

/// The size of the stack on which all nodes run, and its top. Other tests read stacks. This test wipes what it
/// leaves there itself, since a move to the heap can carry unset bytes along.
const STACK: u64 = 8 << 20;
static TOP: AtomicU64 = AtomicU64::new(0);

/// The allocator writes over the first 16 bytes of a block that is freed.
fn seek(k: usize, secret: &[u8]) {
    SOUGHT[k].store(!u64::from_le_bytes(secret[16..24].try_into().unwrap()), SeqCst);
}

/// One bit for each secret that lies in a block in use, or in a freed block that nothing has overwritten. The
/// search takes no block itself.
fn held() -> u64 {
    let sought = SOUGHT.each_ref().map(|word| word.load(SeqCst));
    let mut first = [false; 256];
    sought.iter().filter(|word| **word != 0).for_each(|word| first[!*word as u8 as usize] = true);
    let stack = TOP.load(SeqCst) - STACK..TOP.load(SeqCst) + (1 << 16);
    let (mut file, mut maps, mut length) = (File::open("/proc/self/maps").unwrap(), [0; 1 << 16], 0);
    while let read @ 1.. = file.read(&mut maps[length..]).unwrap() {
        length += read;
    }
    assert!(length < maps.len());
    let (memory, mut bytes, mut bits) = (File::open("/proc/self/mem").unwrap(), [0; 1 << 16], 0);
    for line in str::from_utf8(&maps[..length]).unwrap().lines() {
        if !line.contains(" rw-p ") || !(line.ends_with("[heap]") || line.ends_with(" 0 ")) {
            continue;
        }
        let mut ends = line.split(['-', ' ']).map(|word| u64::from_str_radix(word, 16).unwrap());
        let (mut at, end) = (ends.next().unwrap(), ends.next().unwrap());
        while at + 8 <= end {
            let size = bytes.len().min((end - at) as usize);
            memory.read_exact_at(&mut bytes[..size], at).unwrap();
            for (i, window) in bytes[..size].windows(8).enumerate().filter(|(_, w)| first[w[0] as usize]) {
                let word = !u64::from_le_bytes(window.try_into().unwrap());
                let found = (0..8).filter(|k| sought[*k] == word && !stack.contains(&(at + i as u64)));
                found.filter(|k| sought[*k] != 0).for_each(|k| bits |= 1 << k);
            }
            at += size as u64 - 7;
        }
    }
    bytes.zeroize();
    bits
}

/// The generator of Runner::seeded, with a wipe of the frames in which it forms a block of output. They hold bytes
/// that a node draws later, and in some builds a move to the heap carries these along.
struct Source(TestRng);

impl TryRng for Source {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        ct::wiped!(8192, { self.0.try_next_u32() })
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        ct::wiped!(8192, { self.0.try_next_u64() })
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Infallible> {
        ct::wiped!(8192, { self.0.try_fill_bytes(dest) })
    }
}

impl TryCryptoRng for Source {}

fn seeded(seed: u64) -> Runner {
    let source: BoxDynRng = Box::new(Source(TestRng::new(seed)));
    Runner::new(Config::default().with_rng(source))
}

/// Shows the test the coins of node 0. It keeps them if it stalls after its dealing.
struct Shows {
    stalls: bool,
}

impl Cheat for Shows {
    fn drew(&self, sid: &Digest, fresh: &[u8; 32]) {
        ct::wiped!(65536, {
            let seed = process_seed(&identity(&genesis_service(0)).0, 1, fresh, sid);
            seek(5, fresh);
            seek(6, seed.seed());
            seek(7, phase_seed(&seed, 1, sid).seed());
        })
    }

    fn stalls(&self, step: u8) -> bool {
        self.stalls && step != Step::Join as u8
    }
}

/// Names the keys of node 0 as sought.
fn seek_keys() {
    let service = genesis_service(0);
    let signing: [u8; 32] = hash::bytes(hash::start(b"simplex-prepared/signing", &service));
    let secret: [u8; 64] = hash::bytes(hash::start(b"simplex-prepared/secret", &service));
    let (mut pk, mut sk) = ([0; 1952], [0; 4032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &signing, &mut pk, &mut sk));
    let (own, kem) = (hash::own(&secret), hash::kem_seed(&secret));
    for (k, bytes) in [&secret[..], &own, &sk[32..64], &kem, &signing].into_iter().enumerate() {
        seek(k, bytes);
        // The controls: a block with the secret is found in use, and after it is freed.
        let copy = black_box(bytes.to_vec());
        assert_eq!(held(), 1 << k);
        drop(copy);
        assert_eq!(held(), 1 << k);
        let mut taken: [_; 16] = std::array::from_fn(|_| Vec::<u8>::with_capacity(bytes.len()));
        taken.zeroize();
        assert_eq!(held(), 0);
    }
}

/// A chain of four in the midst of its first session. If node 0 stalls, the plan has keyed views.
async fn chain(context: Context, shape: Shape, stalls: bool) -> Testnet<2> {
    let plan = if stalls { Shape::keyed().plan } else { shape.plan };
    let mut net = Testnet::<2>::new(context, Shape { relay: false, plan, ..shape }, 4, 4).await;
    net.start_with(0, false, Some(Arc::new(Shows { stalls }))).await;
    net.start(1..4).await;
    net.reach(&[0], 30).await;
    net
}

/// Member 3 shows node 0 a final block that breaks the rules.
async fn halt(net: &mut Testnet<2>) {
    let forms = [1, 2, 3].map(|i| net.form(i).clone());
    net.stop(3).await;
    for from in 1..3 {
        net.oracle.remove_link(net.ids[from].clone(), net.ids[0].clone()).await.unwrap();
    }
    net.context.sleep(Duration::from_secs(1)).await;
    let tip = net.node(0).finalized().await.unwrap();
    let (height, parent) = (tip.header.height + 1, tip.header.digest());
    let block = Block::<Id>::new(&net.params, height, parent, [9; 48], vec![], None, Bytes::new()).unwrap();
    let round = Round::new(Epoch::new(height / L), View::new(tip.view + 5));
    let proposal = Proposal::new(round, View::new(tip.view), Digest48(block.header().digest()));
    let voters = Voters::new(net.genesis.header().digest(), net.genesis.named().unwrap()).unwrap();
    let scheme = |i: usize| {
        let party = Party::signer(voters.clone(), &net.ids[i], VoteSecret::from_seed(&genesis_seed(i)));
        Form::<Id, RustCrypto>::scheme(&forms[i - 1], round.epoch(), party.unwrap())
    };
    let votes = (1..4).map(|i| Finalize::sign(&scheme(i), proposal.clone()).unwrap());
    let formed = Finalization::from_owned_finalizes(&scheme(1), non_empty![@votes], &Sequential).unwrap();
    let to = || Recipients::One(net.ids[0].clone());
    net.register(3, 4).await.0.send(to(), block.encode(), false);
    net.context.sleep(Duration::from_millis(100)).await;
    let framed = [&[(height / L) as u8], &Certificate::Finalization(formed).encode()[..]].concat();
    net.register(3, 1).await.0.send(to(), framed, false);
    net.context.sleep(Duration::from_secs(1)).await;
    assert!(net.node(0).status().await.is_none(), "the node has halted");
}

fn plays() {
    let top = 0u8;
    TOP.store(&raw const top as u64, SeqCst);
    ct::wiping::<1048576, _>(seek_keys);
    // Between two steps of the member, after it has ended, and beside a voter of the next epoch.
    let all = KEYS | FRESH | PROCESS | CARRIED;
    for (stalls, height, before) in [(true, 30, all), (false, L - 20, KEYS | FRESH), (true, L + 30, all)] {
        seeded(1).start(|context| async move {
            let mut net = chain(context, Shape::small(), stalls).await;
            net.reach(&[0], height).await;
            assert_eq!((held(), net.form(0).table(1).is_some()), (before, height > 30));
            halt(&mut net).await;
            assert_eq!(held(), 0, "at a halt at {height}");
        });
    }
    // The keys stay for the votes of the next epoch.
    seeded(2).start(|context| async move {
        let net = chain(context, Shape { lifetime: 4, ..Shape::small() }, true).await;
        assert_eq!(held(), all);
        net.context.sleep(Duration::from_secs(4)).await;
        assert!(net.status(0).await.tip.height < L - 1);
        assert_eq!(held(), KEYS, "at the deadline");
    });
    // The seed of the process has ended with the table's root.
    seeded(3).start(|context| async move {
        let net = chain(context, Shape::small(), true).await;
        net.reach(&[0], L - 5).await;
        assert_eq!(held(), KEYS | FRESH | CARRIED);
        net.reach(&[0], L + 2).await;
        assert_eq!(held(), KEYS, "at the end of the epoch");
    });
    // The keys of genesis end at the turn. The session runs under the next keys, so its seeds are not those sought.
    seeded(4).start(|context| async move {
        let net = chain(context, Shape { refresh: 1, ..Shape::small() }, true).await;
        net.reach(&[0], L - 5).await;
        assert_eq!(held(), KEYS | FRESH);
        net.reach(&[0], L + 2).await;
        assert_eq!(held(), 0, "at a turn");
    });
}

#[test]
fn the_secrets_of_a_session_end_in_memory() {
    thread::Builder::new().stack_size(STACK as usize).spawn(plays).unwrap().join().unwrap();
}
