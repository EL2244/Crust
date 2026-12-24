//! The roots beside a second form, which has closures and iterators: both take the same calls, honest and
//! hostile, and must give the same replies and write the same states. The second form holds the same
//! rules, among them: an enrolment ends the session that the party serves, a party that has ended it names no
//! coordinator, and launch takes a first share only for the node's own place and seed.
#![allow(dead_code, clippy::all)]

mod common;

#[path = "twin/roots/moulin.rs"]
mod moulin;
#[path = "twin/roots/record.rs"]
mod record;

mod ext {
    pub use chain_core::ext::verify;
    pub use chain_side::{Done, Work};

    pub fn hash(label: &[u8], data: &[u8]) -> chain_core::Digest {
        let mut out = [0; chain_core::DIGEST];
        mldsa::Xof::labelled(label).with(data).finish().squeeze(&mut out);
        out
    }
}

mod signer {
    pub use chain_side::signer::*;

    pub type Lasting = Box<zeroize::Zeroizing<Seed>>;

    pub fn lasting(seed: &Seed) -> Lasting {
        Box::new(zeroize::Zeroizing::new(*seed))
    }
}

mod view {
    #[derive(Clone, Default)]
    pub struct Budget {
        at: Option<u64>,
        left: u32,
    }

    impl Budget {
        pub fn take(&mut self, counter: u64, full: u32) -> bool {
            if self.at.is_none_or(|at| at < counter) {
                *self = Self { at: Some(counter), left: full };
            }
            let has = self.left > 0;
            self.left -= u32::from(has);
            has
        }
    }
}

use chain_core::Digest;
use chain_side::signer::{Job, Progress, Root, Said, Seed, Upkeep};
use chain_side::wire::Message;
use chain_side::{Config, Done, Work};
use common::{Fault, World, identities};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::cell::Cell;
use std::sync::{Arc, Mutex};

type Store = Box<dyn FnMut(&[u8]) + Send>;
type Written = Arc<Mutex<Vec<Digest>>>;

/// What has taken place since the last turn.
#[derive(Clone, Copy, Default, Debug)]
struct Seen {
    /// Messages that the liar has spoiled.
    spoiled: u32,
    /// Replays of a move that failed, and proofs of a move.
    replayed: u32,
    proved: u32,
    /// Signatures after a proof, and those among them that came from a packed batch.
    signed: u32,
    packed: u32,
}

thread_local!(static SEEN: Cell<Seen> = Cell::default());

fn note(change: impl FnOnce(&mut Seen)) {
    let mut seen = SEEN.get();
    change(&mut seen);
    SEEN.set(seen);
}

/// A root with its disk.
trait Part: Root + Sized {
    /// The tags of the requests that open the preparation of a batch and an attempt to sign.
    const TAGS: [u8; 2];
    fn blank(key: Vec<u8>, packs: bool, store: Store) -> Self;
    fn read(&mut self, me: &Digest, stored: &[u8]) -> bool;
    fn written(&self) -> Vec<u8>;
}

macro_rules! part {
    ($root:ty, $tags:expr, $load:expr, $($lasting:expr)?) => {
        impl Part for $root {
            const TAGS: [u8; 2] = $tags;
            fn blank(key: Vec<u8>, packs: bool, store: Store) -> Self {
                Self::new(key, packs, $($lasting,)? store)
            }
            fn read(&mut self, me: &Digest, stored: &[u8]) -> bool {
                let load: fn(&mut Self, &Digest, &[u8]) -> Option<()> = $load;
                load(self, me, stored).is_some()
            }
            fn written(&self) -> Vec<u8> {
                self.state().to_vec()
            }
        }
    };
}
part!(chain_side::moulin::MoulinRoot, [0, 3], |part, _, stored| part.load(stored), &[1; 64]);
part!(moulin::MoulinRoot, [0, 3], |part, _, stored| part.load(stored), &[1; 64]);

struct Twin<A: Part, B: Part> {
    lib: A,
    alt: B,
    /// The name of the node.
    me: Digest,
    disks: [Written; 2],
    /// The source of hostile calls, and one in how many calls gets one ahead of it or in its place.
    noise: (StdRng, u32),
    /// The control: the call of `serve` at which the second form gets another seed.
    skew: Option<u64>,
    packs: bool,
    /// The numbers of parties that prepared the last batch and that sign on it. Fewer sign if it is packed.
    widths: [usize; 2],
    /// Whether the session that the part leads is a move.
    moves: bool,
}

fn changed(rng: &mut StdRng, bytes: &[u8]) -> Vec<u8> {
    let mut out = bytes.to_vec();
    let near = |rng: &mut StdRng, len: usize| {
        if rng.random() { rng.random_range(0..len.min(96)) } else { rng.random_range(0..len) }
    };
    match rng.random_range(0..6) {
        _ if out.is_empty() => out.push(rng.random()),
        0 => {
            let at = near(rng, out.len());
            out[at] ^= 1 << rng.random_range(0..8);
        }
        1 => out.truncate(near(rng, bytes.len())),
        2 => out.extend_from_slice(&bytes[bytes.len().min(8)..]),
        3 => {
            let at = near(rng, out.len());
            out[at] = rng.random_range(0..13);
        }
        4 => out = (0..rng.random_range(0..24)).map(|_| rng.random_range(0..3)).collect(),
        _ => out.push(0),
    }
    out
}

fn said(said: &Option<Said>) -> Option<(bool, &Vec<u8>)> {
    said.as_ref().map(|said| match said {
        Said::Back(bytes) => (false, bytes),
        Said::All(bytes) => (true, bytes),
    })
}

impl<A: Part, B: Part> Twin<A, B> {
    fn blank(key: &[u8], packs: bool, me: Digest, noise: (u64, u32)) -> Self {
        let disks = [Written::default(), Written::default()];
        let store = |disk: &Written| {
            let disk = disk.clone();
            Box::new(move |state: &[u8]| disk.lock().unwrap().push(ext::hash(b"twin", state))) as Store
        };
        let (lib, alt) = (
            A::blank(key.to_vec(), packs, store(&disks[0])),
            B::blank(key.to_vec(), packs, store(&disks[1])),
        );
        let noise = (StdRng::seed_from_u64(noise.0), noise.1);
        Self { lib, alt, me, disks, noise, skew: None, packs, widths: [0; 2], moves: false }
    }

    fn loaded(key: &[u8], packs: bool, me: Digest, noise: (u64, u32), stored: &[u8]) -> (Self, bool) {
        let mut twin = Self::blank(key, packs, me, noise);
        let taken = twin.lib.read(&me, stored);
        assert_eq!(taken, twin.alt.read(&me, stored));
        twin.same();
        (twin, taken)
    }

    /// After a restart, from the state on disk. Changed states are tried first.
    fn restarted(mut self) -> Self {
        let (key, state) = (self.public(), self.lib.written());
        assert!(state == self.alt.written());
        for _ in 0..8 {
            Self::loaded(&key, self.packs, self.me, (0, 0), &changed(&mut self.noise.0, &state));
        }
        let noise = (self.noise.0.random(), self.noise.1);
        let (twin, taken) = Self::loaded(&key, self.packs, self.me, noise, &state);
        assert!(taken);
        twin
    }

    fn same(&self) {
        assert!(*self.disks[0].lock().unwrap() == *self.disks[1].lock().unwrap(), "the parts differ");
        let (a, b) = (&self.lib, &self.alt);
        assert_eq!(
            (a.others(), a.knows(), a.upkeep(), a.greeting()),
            (b.others(), b.knows(), b.upkeep(), b.greeting())
        );
        assert_eq!(a.holds(), b.holds());
    }

    fn noisy(&mut self, bytes: &[u8]) -> Option<Vec<u8>> {
        let (rng, rate) = &mut self.noise;
        (*rate > 0 && rng.random_range(0..*rate) == 0).then(|| changed(rng, bytes))
    }

    fn seed(&mut self, seed: &Seed) -> Seed {
        self.skew = self.skew.map(|left| left.wrapping_sub(1));
        if self.skew == Some(0) { [0; 64] } else { *seed }
    }

    fn progress(&mut self, lib: Progress, alt: Progress) -> Progress {
        self.same();
        match &lib {
            Progress::Send(requests) => {
                let tagged = |tag: &u8| requests.iter().any(|(_, request)| request.get(8) == Some(tag));
                if let Some(at) = A::TAGS.iter().position(tagged) {
                    self.widths[at] = requests.len();
                }
            }
            Progress::Replay(_) if self.moves => note(|seen| seen.replayed += 1),
            Progress::Done(Some(_)) => note(|seen| seen.proved += 1),
            Progress::Signed(_) if SEEN.get().proved > 0 => note(|seen| {
                seen.signed += 1;
                seen.packed += u32::from(self.widths[1] < self.widths[0]);
            }),
            _ => {}
        }
        match (lib, alt) {
            (Progress::Replay(lib), Progress::Replay(alt)) => {
                Progress::Replay(Work::new(move || (lib.run(), alt.run())))
            }
            (Progress::Send(lib), Progress::Send(alt)) if lib == alt => Progress::Send(lib),
            (Progress::Signed(lib), Progress::Signed(alt)) if lib == alt => Progress::Signed(lib),
            (Progress::Done(lib), Progress::Done(alt)) if lib == alt => Progress::Done(lib),
            (Progress::Wait, Progress::Wait) => Progress::Wait,
            (Progress::Failed, Progress::Failed) => Progress::Failed,
            _ => panic!("the parts differ"),
        }
    }

    fn equal<T: PartialEq>(&self, lib: T, alt: T) -> T {
        self.same();
        assert!(lib == alt, "the parts differ");
        lib
    }
}

impl<A: Part, B: Part> Root for Twin<A, B> {
    fn public(&self) -> Vec<u8> {
        self.equal(self.lib.public(), self.alt.public())
    }
    fn enter(&mut self, first: bool, domain: &Digest, members: &[Digest], me: &Digest) {
        self.lib.enter(first, domain, members, me);
        self.alt.enter(first, domain, members, me);
        self.same();
    }
    fn listed(&mut self, domain: &Digest, opened: u64, keys: &[Vec<u8>], own: Option<&Seed>) {
        self.lib.listed(domain, opened, keys, own);
        self.alt.listed(domain, opened, keys, own);
        self.same();
    }
    fn lists(&self) -> bool {
        self.equal(self.lib.lists(), self.alt.lists())
    }
    fn tries(&self) -> u32 {
        self.equal(self.lib.tries(), self.alt.tries())
    }
    fn ask(&mut self, seed: &Seed) -> Vec<(Digest, Vec<u8>)> {
        let (lib, alt) = (self.lib.ask(seed), self.alt.ask(seed));
        self.equal(lib, alt)
    }
    fn mend(&mut self, from: &Digest, body: &[u8], window: u64, seed: &Seed) -> Option<Vec<u8>> {
        if let Some(body) = self.noisy(body) {
            let (lib, alt) =
                (self.lib.mend(from, &body, window, seed), self.alt.mend(from, &body, window, seed));
            self.equal(lib, alt);
        }
        let (lib, alt) = (self.lib.mend(from, body, window, seed), self.alt.mend(from, body, window, seed));
        self.equal(lib, alt)
    }
    fn others(&self) -> Vec<Digest> {
        self.lib.others()
    }
    fn knows(&self) -> bool {
        self.lib.knows()
    }
    fn upkeep(&self) -> Option<Upkeep> {
        self.lib.upkeep()
    }
    fn enrol(&mut self, order: u64, seed: &Seed) -> Option<Vec<u8>> {
        let (lib, alt) = (self.lib.enrol(order, seed), self.alt.enrol(order, seed));
        self.equal(lib, alt)
    }
    fn greeting(&self) -> Vec<u8> {
        self.lib.greeting()
    }
    fn notice(&mut self, from: &Digest, notice: &[u8]) -> Option<Said> {
        if let Some(notice) = self.noisy(notice) {
            let (lib, alt) = (self.lib.notice(from, &notice), self.alt.notice(from, &notice));
            self.equal(said(&lib), said(&alt));
        }
        let (lib, alt) = (self.lib.notice(from, notice), self.alt.notice(from, notice));
        self.equal(said(&lib), said(&alt));
        lib
    }
    fn holds(&self) -> bool {
        self.lib.holds()
    }
    fn start(&mut self, job: &Job, barred: &[usize], seed: &Seed) -> Progress {
        self.moves = matches!(job, Job::Move { .. });
        let mut barred = barred.to_vec();
        if let Some(more) = self.noisy(&[]) {
            barred.extend([usize::from(more[0] % 12); 2]);
        }
        let (lib, alt) = (self.lib.start(job, &barred, seed), self.alt.start(job, &barred, seed));
        self.progress(lib, alt)
    }
    fn take(&mut self, from: usize, reply: &[u8], seed: &Seed) -> Progress {
        let reply = self.noisy(reply).unwrap_or(reply.to_vec());
        let (lib, alt) = (self.lib.take(from, &reply, seed), self.alt.take(from, &reply, seed));
        self.progress(lib, alt)
    }
    fn late(&mut self, seed: &Seed) -> Progress {
        let (lib, alt) = (self.lib.late(seed), self.alt.late(seed));
        self.progress(lib, alt)
    }
    fn found(&mut self, done: Done, seed: &Seed) -> Progress {
        let (lib, alt) = done.take::<(Done, Done)>().ok().unwrap();
        let (lib, alt) = (self.lib.found(lib, seed), self.alt.found(alt, seed));
        self.progress(lib, alt)
    }
    fn rest(&mut self) {
        self.lib.rest();
        self.alt.rest();
    }
    fn opens(&self, request: &[u8]) -> bool {
        self.equal(self.lib.opens(request), self.alt.opens(request))
    }
    fn serve(&mut self, coordinator: usize, request: &[u8], job: &Job, seed: &Seed) -> Option<Vec<u8>> {
        let request = self.noisy(request).unwrap_or(request.to_vec());
        self.opens(&request);
        let other = self.seed(seed);
        let (lib, alt) = (
            self.lib.serve(coordinator, &request, job, seed),
            self.alt.serve(coordinator, &request, job, &other),
        );
        self.equal(lib, alt)
    }
}

/// Draws a place for each reply and repair. If the body reaches it, one time in three it spoils that byte.
fn lying(seed: u64) -> Fault {
    let mut rng = StdRng::seed_from_u64(seed);
    Box::new(move |_, _, mut message| {
        if let Message::RootReply { body, .. } | Message::Repair { body } = &mut message
            && let Some(byte) = body.get_mut([100, 300, 2000, 10_000][rng.random_range(0..4)])
            && rng.random_range(0..3) == 0
        {
            *byte ^= 1;
            note(|seen| seen.spoiled += 1);
        }
        Some(message)
    })
}

/// Two turns with joiners and leavers, late members, liars and restarts. It gives what each term has seen. With no
/// noise, the last term goes on until the moved key has signed, on a packed batch if the parts pack.
fn play<A: Part, B: Part>(
    launched: Vec<A>,
    first: usize,
    packs: bool,
    seed: u64,
    noise: u32,
    skew: Option<u64>,
) -> [Seen; 2] {
    let names = ids(launched.len());
    let twin = |(i, part): (usize, A)| {
        let noise = (seed + 1000 * i as u64, noise);
        let (mut twin, taken) = Twin::<A, B>::loaded(&part.public(), packs, names[i], noise, &part.written());
        twin.skew = skew.filter(|_| i == 1);
        assert!(taken);
        Some(twin)
    };
    let parts: Vec<_> = launched.into_iter().enumerate().map(twin).collect();
    let (machines, mut rng) = (parts.len(), StdRng::seed_from_u64(seed));
    let mut world: World<_> =
        World::new(first, Config { window: 60, root_wait: 300, ..Config::default() }, seed, parts);
    world.run(90);
    [0, 1].map(|turn| {
        let (mut members, before): (Vec<usize>, _) = ((0..machines).collect(), world.members.clone());
        while members.len() > first + turn % 2 * (machines - first).min(3) {
            members.remove(rng.random_range(0..members.len()));
        }
        world.turn(&members);
        SEEN.take();
        let late = members[rng.random_range(0..members.len())];
        // The liar is a member of both terms if there is one, so that it has a place in batches and in the move.
        let mut liars: Vec<usize> = members.iter().copied().filter(|i| *i != late).collect();
        liars.sort_by_key(|i| !before.contains(i));
        let away = world.nodes[late].take().and_then(|node| node.close());
        if seed % 2 == 1 {
            world.faults.insert(liars[0], lying(rng.random()));
        }
        world.run(100);
        world.boot(late, away.map(Twin::restarted));
        world.run(60);
        world.faults.clear();
        let restarts = rng.random_range(0..machines);
        if let Some(part) = world.nodes[restarts].take().and_then(|node| node.close()) {
            world.boot(restarts, Some(part.restarted()));
        }
        world.run(80);
        for _ in 0..if turn == 1 && noise == 0 { 12 } else { 0 } {
            if SEEN.get().signed == 0 || packs && SEEN.get().packed == 0 {
                // A restart ends keys, and the new ones need a certificate.
                world.restart(members[rng.random_range(0..members.len())]);
                world.run(60);
            }
        }
        SEEN.get()
    })
}

fn ids(machines: usize) -> Vec<Digest> {
    identities(machines).iter().map(|id| chain_core::hash::identity(id.as_ref())).collect()
}

/// Batches pack from nine holders on, and the last turn of the larger worlds brings ten.
fn enrolled(seed: u64, noise: u32, skew: Option<u64>) -> [Seen; 2] {
    let (first, packs) = if seed % 3 == 2 { (7, true) } else { (4, false) };
    let parts = chain_side::mocks::launch(&ids(first + 3), first, packs);
    play::<_, moulin::MoulinRoot>(parts, first, packs, seed, noise, skew)
}

fn calm(seen: [Seen; 2]) {
    assert!(seen[1].signed > 0 && seen[1].packed == 0, "{seen:?}");
}

fn beside_liars(seen: [Seen; 2]) {
    assert!(seen[0].spoiled > 0 && seen[1].spoiled > 0 && seen[1].signed > 0, "{seen:?}");
}

fn packed(seen: [Seen; 2]) {
    assert!(seen[0].packed == 0 && seen[1].packed > 0, "{seen:?}");
}

#[test]
fn enrolled_keys_calm() {
    calm(enrolled(0, 0, None));
}

#[test]
fn enrolled_keys_beside_liars() {
    beside_liars(enrolled(1, 0, None));
}

#[test]
fn enrolled_keys_packed() {
    packed(enrolled(2, 0, None));
}

#[test]
fn enrolled_keys_under_little_noise() {
    enrolled(3, 40, None);
}

#[test]
fn enrolled_keys_under_much_noise() {
    enrolled(4, 8, None);
}

#[test]
#[should_panic(expected = "the parts differ")]
fn another_seed_shows_on_enrolled_keys() {
    enrolled(0, 0, Some(1));
}
