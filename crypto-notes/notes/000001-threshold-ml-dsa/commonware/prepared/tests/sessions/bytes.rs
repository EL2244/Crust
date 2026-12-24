//! The bytes on the links of a session, against the bounds of section 7 of the specification.

use crate::testnet::*;
use crate::worst::*;
use bytes::Bytes;
use chain_prepared::{
    board::{Entry, Parties, max_head, max_part, max_stored, only},
    mocks::Cheat,
    posts,
    service::record,
    streams::{AGAIN, BLOCK, BUNDLE, CHUNK, HEAD, KEYS, Message, Name, PART, SHARD, TABLE},
};
use commonware_codec::{Decode, Encode};
use commonware_consensus::types::{Epoch, Round, View};
use commonware_p2p::{Recipients, Sender as _};
use commonware_runtime::{Clock, Runner, deterministic};
use commonware_utils::channel::mpsc;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    time::Duration,
};
use varve::{Setup, Step, log};
use varve_keys::Step as KeyStep;

/// Room for the top and the path of a shard.
const SIGMA: usize = 420;

/// H and P for the steps that fit a round of the table, or for all steps of a batch of keys, and B.
fn sizes(setup: &Setup, round: u16, keys: bool, bound: bool) -> [usize; 3] {
    let last = if round <= Step::State as u16 { round } else { (round + 2).min(Step::Gather as u16) };
    let steps = if keys { KeyStep::Join as u16..=KeyStep::GatherKeys as u16 } else { round..=last };
    let most = |bound: fn(&Setup, u8) -> usize| steps.clone().map(|step| bound(setup, step as u8)).max();
    let (head, part) = (most(max_head).unwrap(), most(max_part).unwrap());
    [head, part, if bound { setup.f * (part + 4) } else { 0 }]
}

/// A chunk: the reader, the holder, the name, the length that it gives, its place and its bytes.
type Chunk = (usize, usize, Name, usize, usize, usize);

/// What all nodes have heard.
#[derive(Default)]
struct Heard {
    /// The round of each head, part and bundle.
    rounds: BTreeMap<Name, u16>,
    /// The rounds of batches of keys.
    keyed: BTreeSet<u16>,
    /// The senders of posts that count only with all their parts, by round.
    bound: BTreeMap<u16, Parties>,
    /// The roots of the table and of the keys.
    roots: BTreeSet<Name>,
    fresh: Vec<Chunk>,
    /// The bytes of repeats, by reader and holder.
    again: BTreeMap<(usize, usize), usize>,
}

impl Heard {
    fn note(&mut self, name: Name, round: u16) {
        assert_eq!(*self.rounds.entry(name).or_insert(round), round, "a digest stands in two rounds");
    }

    fn take(&mut self, n: usize, (to, from): (usize, usize), message: Message) {
        match message {
            Message::Entry(Entry::Post { round, sender, post, .. }) => {
                self.note((HEAD, post.digest), round);
                self.keyed.extend((post.step >= KeyStep::Join as u8).then_some(round));
                if [Step::Deal as u8, KeyStep::Deal as u8, KeyStep::Spread as u8].contains(&post.step) {
                    *self.bound.entry(round).or_default() |= only(sender);
                }
            }
            Message::Entry(Entry::Root { root, cover, .. }) => {
                self.roots.insert((if cover.is_empty() { KEYS } else { TABLE }, root));
            }
            Message::Entry(Entry::Show { round, digest, .. }) => self.note((BUNDLE, digest), round),
            Message::Chunk(name, .., bytes) if name.0 & AGAIN != 0 => {
                *self.again.entry((to, from)).or_default() += bytes.len();
            }
            Message::Chunk(name, total, at, bytes) if !bytes.is_empty() && name.0 & !SHARD != BLOCK => {
                self.fresh.push((to, from, name, total as usize, at as usize, bytes.len()));
                if name.0 == HEAD && at == 0 {
                    let parts = (1..=n as u16).filter_map(|j| posts::part(&bytes, j));
                    for part in parts.filter(|part| *part != log::part_digest(&[])) {
                        self.note((PART, part), self.rounds[&name]);
                    }
                }
            }
            _ => {}
        }
    }
}

/// The largest share of each bound that a run has reached, in percent.
#[derive(Debug, Default)]
struct Shares {
    link: usize,
    received: usize,
    sent: usize,
    /// For the table and the keys.
    named_received: usize,
    named_sent: usize,
    repeats: usize,
}

fn share(most: &mut usize, bytes: usize, bound: usize) {
    *most = (100 * bytes).div_ceil(bound).max(*most);
}

/// What the last f members do.
#[derive(Clone, Copy, PartialEq)]
enum Play {
    Calm,
    Worst,
    /// The same, and the last one asks each honest member again and again for all pieces.
    Greedy,
    Long(Long),
}

/// Serves two mebibytes too many in streams of these kinds, and hides its own pieces from these readers.
#[derive(Clone, Copy, PartialEq)]
struct Long(&'static [u8], Parties);

impl Cheat for Long {
    fn serves(&self, name: Name, bytes: Bytes) -> Option<Bytes> {
        let more = if self.0.contains(&name.0) { 2 << 20 } else { 0 };
        Some([&bytes[..], &vec![0; more]].concat().into())
    }

    fn hides(&self, _: u8, _: u8) -> Parties {
        self.1
    }
}

/// Plays a session, tests these bounds, and gives the shares with the kinds of streams that named too many bytes. If
/// `late`, member 1 starts once a block has named the last root.
fn play<const H: usize>(n: usize, shape: Shape, play: Play, late: bool) -> (Shares, BTreeSet<u8>) {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<H>::new(context, Shape { hears_blocked: true, ..shape }, n, n).await;
        let (tap, mut messages) = mpsc::unbounded_channel();
        net.tap = Some(tap);
        let setup = first_setup(&net);
        let (t, f, start) = (setup.t, setup.f, net.context.current());
        for i in usize::from(late)..n {
            let worst = Worst { setup: first_setup(&net), me: i as u16 + 1, serves: Serves::AnotherPiece };
            let cheat: Option<Arc<dyn Cheat>> = match play {
                _ if i < t => None,
                Play::Calm => None,
                Play::Worst | Play::Greedy => Some(Arc::new(worst)),
                Play::Long(long) => Some(Arc::new(long)),
            };
            net.start_with(i, false, cheat).await;
        }
        let (mut heard, mut voice, mut end) =
            (Heard::default(), net.voices[&(n - 1)].clone(), shape.length - 2);
        let keyed = Round::new(Epoch::new(1), View::new(40));
        let holds = |net: &Testnet<H>, i| {
            net.form(i).table(1).is_some() && (shape.plan.count == 0 || net.form(i).key(keyed).is_some())
        };
        while net.status(1).await.tip.height < end {
            net.context.sleep(Duration::from_millis(10)).await;
            while let Ok((to, (from, bytes))) = messages.try_recv() {
                let from = net.ids.iter().position(|id| *id == from).unwrap();
                heard.take(n, (to, from), Message::decode_cfg(bytes, &()).unwrap());
            }
            if holds(&net, 1) && end == shape.length - 2 {
                end = end.min(net.status(1).await.tip.height + 15);
                if late {
                    net.start([0]).await;
                }
            }
            let newest = heard.rounds.values().max().copied().unwrap_or(0);
            let recent =
                heard.rounds.iter().filter(|(_, round)| **round + 2 >= newest).map(|(name, _)| *name);
            for (kind, digest) in recent.chain(heard.roots.clone()).filter(|_| play == Play::Greedy) {
                for name in [(kind, digest), (kind | SHARD, digest)] {
                    let to = Recipients::Some(net.ids[..t].to_vec());
                    voice.send(to, Message::Want(name, 0, 16, 16).encode(), false);
                }
            }
        }
        assert!((0..t).all(|i| holds(&net, i)));
        let mut size = None;
        for height in shape.length - shape.quiet..end {
            for entry in record(net.node(1).block(height).await.unwrap().inner().payload()).unwrap().entries {
                if let Entry::Root { root, cover, .. } = entry {
                    size = size.or(posts::table_size(&setup, &root, &cover));
                }
            }
        }
        // The table and the keys count as rounds of their own.
        let stored = [max_stored(&setup, size.unwrap() as u32), posts::max_keys(&setup)];
        let named = |round: u16| stored.get(usize::from(u16::MAX - round)).copied();
        let bound = |round| heard.bound.get(&round).is_some_and(|set| set.count_ones() as usize > f);
        let sizes = |round| sizes(&setup, round, heard.keyed.contains(&round), bound(round));

        // The bytes of each round, by reader and holder.
        let mut links: BTreeMap<(u16, usize, usize), usize> = BTreeMap::new();
        let (mut once, mut long) = (BTreeSet::new(), BTreeSet::new());
        for (to, from, name, total, at, bytes) in heard.fresh {
            let piece = (name.0 & !SHARD, name.1);
            let round =
                if piece.0 < TABLE { heard.rounds[&piece] } else { u16::MAX - u16::from(piece.0 - TABLE) };
            let whole = named(round).unwrap_or_else(|| sizes(round)[usize::from(piece.0)]);
            let most = if name == piece { whole } else { whole / (f + 1) + SIGMA };
            assert!(from >= t || total <= most, "an honest stream is too long");
            assert!(from >= t || once.insert((to, from, name, at)), "an unmarked chunk comes twice");
            // A first chunk that names more than the bound ends its stream with nothing.
            if total <= most || at > 0 {
                *links.entry((round, to, from)).or_default() += bytes;
            }
            long.extend((total > most).then_some(name.0));
        }
        let mut shares = Shares::default();
        let rounds: BTreeSet<u16> = links.keys().map(|key| key.0).collect();
        assert!(rounds.len() >= 7);
        for (round, i) in rounds.into_iter().flat_map(|round| (0..t).map(move |i| (round, i))) {
            let link = |to, from| links.get(&(round, to, from)).copied().unwrap_or(0);
            let received = (0..n).map(|from| link(i, from)).sum();
            if let Some(z) = named(round) {
                share(&mut shares.named_received, received, 3 * z + n * SIGMA);
                (0..n).for_each(|to| share(&mut shares.named_sent, link(to, i), z / (f + 1) + SIGMA));
                continue;
            }
            let [h, p, b] = sizes(round);
            (0..t).for_each(|from| share(&mut shares.link, link(i, from), 4 * h + 4 * p + b + 2 * n * SIGMA));
            let bound = (n + f) * (h + p + b) + 3 * n * (h + p) + 2 * n * n * SIGMA;
            share(&mut shares.received, received, bound);
            let sent = (0..n).map(|to| link(to, i)).sum();
            share(&mut shares.sent, sent, n * (2 * h + 2 * p + b) + 2 * n * f * SIGMA);
        }
        // Repeats come from an allowance of 4 MiB and one chunk a tick.
        let since = net.context.current().duration_since(start).unwrap();
        let ticks = since.div_duration_f64(net.config(0).tick) as usize;
        for (_, bytes) in heard.again.iter().filter(|((_, from), _)| *from < t) {
            share(&mut shares.repeats, *bytes, (64 + ticks) * CHUNK);
        }
        let Shares { link, received, sent, named_received, named_sent, repeats } = shares;
        let all = [link, received, sent, named_received, named_sent, repeats];
        println!("{shares:?} {long:?}");
        assert!(all.iter().all(|share| *share <= 100), "{shares:?}");
        (shares, long)
    })
}

#[test]
fn cheaters_raise_the_bytes_within_the_bounds() {
    let [calm, worst] = [Play::Calm, Play::Worst].map(|how| play::<3>(7, Shape::long(), how, false).0);
    assert!(0 < calm.link && calm.link < worst.link);
    assert!(calm.received < worst.received && calm.sent < worst.sent);
}

#[test]
fn a_member_that_asks_again_and_again_draws_each_byte_once_and_its_allowance() {
    let shares = play::<2>(4, Shape { length: 570, quiet: 560, ..Shape::keyed() }, Play::Greedy, false).0;
    assert!(shares.repeats > 50 && shares.named_sent > 50);
}

#[test]
fn long_streams_end_at_their_bounds() {
    for kinds in [&[HEAD][..], &[PART, HEAD | SHARD], &[BUNDLE], &[PART | SHARD]] {
        assert!(play::<2>(4, Shape::long(), Play::Long(Long(kinds, 1)), false).1.iter().eq(kinds));
    }
}

#[test]
fn a_late_member_draws_the_table_and_the_keys_within_their_bounds() {
    for kinds in [&[][..], &[TABLE | SHARD, KEYS | SHARD]] {
        let (shares, long) = play::<2>(4, Shape::keyed(), Play::Long(Long(kinds, 0)), true);
        assert!(shares.named_received > 0 && long.iter().eq(kinds));
    }
}
