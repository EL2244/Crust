//! The streams in a second form, with iterators and closures, from which the form that translates to Lean
//! derives. Both take the same random and hostile calls, and must give the same replies and states. This form
//! takes some rules from the crate, so the tests beside the code show those.

use super::*;

/// All fields of a state, as text. Long data is shown by its length and a sum.
macro_rules! dump {
    () => {
        pub fn dump(all: &Streams<u8>) -> String {
            let sum = |bytes: &[u8]| {
                (bytes.len(), bytes.iter().step_by(97).map(|byte| u64::from(*byte)).sum::<u64>())
            };
            let mut out = format!("{:?}", (&all.served, &all.spent, &all.busy, all.ticks));
            for (key, lane) in &all.lanes {
                out += &format!("{:?}", (key, &lane.stale, lane.heard, lane.came, lane.wait, lane.ended));
                for (name, s) in &lane.streams {
                    let ahead: Vec<_> =
                        s.ahead.iter().map(|(at, (total, bytes))| (at, total, sum(bytes))).collect();
                    let places = (s.open, s.repeated, s.again, s.asked, s.sent, s.since);
                    out += &format!(
                        "{:?}",
                        (
                            name,
                            s.order,
                            s.most,
                            sum(&s.held),
                            ahead,
                            places,
                            s.misses,
                            s.leave,
                            s.yields,
                            s.done
                        )
                    );
                }
            }
            out
        }
    };
}

mod alt {
    use super::super::{
        AGAIN, Asked, BUNDLE, CHUNK, MARKS, Message, Name, REFILL, SAVED, SHARD, WAIT, WINDOW, Wanted,
    };
    use bytes::Bytes;
    use std::collections::BTreeMap;
    use varve::wire::Digest;

    /// The shards of one top, once they are more than f.
    pub fn gather(
        all: &mut BTreeMap<Digest, BTreeMap<u16, u8>>,
        f: usize,
        k: u16,
        top: &Digest,
        shard: u8,
    ) -> Option<BTreeMap<u16, u8>> {
        let under = all.entry(*top).or_default();
        under.insert(k, shard);
        if under.len() <= f {
            return None;
        }
        Some(all.remove(top).unwrap_or_default())
    }

    /// One piece from one peer.
    #[derive(Default)]
    struct Stream {
        /// Lower ones go first.
        order: u64,
        most: usize,
        held: Vec<u8>,
        /// Chunks that came after a lost one, with the length that they name.
        ahead: BTreeMap<usize, (usize, Vec<u8>)>,
        /// The end of the requests that are open.
        open: Option<usize>,
        /// The place at which a gap has drawn a repeat.
        repeated: Option<usize>,
        /// The end of the last repeat, and of all that was asked for before it.
        again: (usize, usize),
        /// The end of all that was asked for.
        asked: usize,
        /// The requests since the last chunk that found no answer.
        misses: u32,
        /// The tick of the last request that let chunks come again.
        leave: u64,
        /// The requests closed beside those of a stream whose leave is older.
        yields: bool,
        done: bool,
        /// The ticks of the first request and of the last one.
        sent: (u64, u64),
        /// The tick from which the open requests wait.
        since: u64,
    }

    impl Stream {
        fn flying(&self) -> usize {
            self.open.map_or(0, |end| end.min(self.most).saturating_sub(self.held.len()))
        }
    }

    /// The streams from one peer that share a window.
    struct Lane {
        streams: BTreeMap<Name, Stream>,
        /// The bytes of withdrawn requests that may still be on their way, the words that are due, and the tick of the
        /// first request.
        stale: BTreeMap<Name, (usize, u32, u64)>,
        /// The tick of the last request or chunk.
        heard: u64,
        /// The tick of the last chunk, or of the last dropped request.
        came: u64,
        wait: u64,
        /// The tick at which a wait last ended.
        ended: u64,
    }

    impl Lane {
        /// A chunk of a stream that was first asked for at this tick has come. Later requests may stand behind it.
        fn renew(&mut self, first: u64, now: u64) {
            self.heard = now;
            self.streams
                .values_mut()
                .filter(|stream| first <= stream.sent.1)
                .for_each(|stream| stream.since = now);
        }

        /// Fills the window with requests. About `again` bytes may be sent a second time.
        fn fill(&mut self, now: u64, window: usize, mut again: usize) -> Vec<Message> {
            let flying =
                self.streams.values().map(Stream::flying).chain(self.stale.values().map(|stale| stale.0));
            let mut room = window.saturating_sub(flying.sum());
            let more = |stream: &Stream| !stream.done && stream.open.is_none_or(|end| end < stream.most);
            let mut streams: Vec<_> = self.streams.iter_mut().filter(|(_, stream)| more(stream)).collect();
            streams.sort_by_key(|(_, stream)| (stream.order, stream.misses));
            let mut out = Vec::new();
            for (name, stream) in streams {
                let at = stream.open.unwrap_or(stream.held.len());
                let rest = stream.most.saturating_sub(at);
                let count = if rest <= room { rest.div_ceil(CHUNK).max(1) } else { room / CHUNK };
                if count == 0 {
                    break;
                }
                // A request from the end of all earlier ones lets each chunk come again, as after a restart.
                let mut twice = count;
                if at < stream.asked && stream.open.is_some() {
                    twice = 0;
                } else if at < stream.asked {
                    twice = count.min(again.div_ceil(CHUNK)) * usize::from(!stream.yields || rest < again);
                    again = again.saturating_sub(rest.min(twice * CHUNK));
                    stream.again = (at + twice * CHUNK, stream.asked);
                }
                room -= rest.min(count * CHUNK);
                stream.yields = false;
                if twice > 0 {
                    stream.leave = now;
                }
                (stream.sent, stream.since) =
                    ((if stream.asked == 0 { now } else { stream.sent.0 }, now), now);
                (stream.open, stream.asked) =
                    (Some(at + count * CHUNK), stream.asked.max(at + count * CHUNK));
                self.heard = now;
                out.push(Message::Want(*name, at as u32, count as u8, twice as u8));
            }
            out
        }
    }

    /// Heads, parts and bundles share one window, and tables, keys and blocks have one each.
    pub fn lane((kind, _): Name) -> u8 {
        (kind & !SHARD).max(BUNDLE)
    }

    /// A request that goes on where a waiting one ends joins it.
    fn join(waiting: Option<Asked>, new: Asked) -> Asked {
        match waiting {
            Some((at, count, again))
                if new.1 > 0 && at as usize + usize::from(count) * CHUNK == new.0 as usize =>
            {
                (at, count.saturating_add(new.1), again.saturating_add(new.2))
            }
            _ => new,
        }
    }

    /// What waits after a request. If it drew chunks, only an earlier request that it continues may still wait, and
    /// only if that one may yet draw repeats.
    pub fn waits(waiting: Option<Asked>, new: Asked, drew: bool) -> Option<Asked> {
        let joined = join(waiting, new);
        if drew { waiting.filter(|waiting| joined != new && waiting.2 > 0) } else { Some(joined) }
    }

    /// All streams of a node, and what it has served.
    pub struct Streams<P> {
        lanes: BTreeMap<(P, u8), Lane>,
        /// The end of what each peer has drawn of each stream.
        served: BTreeMap<(P, Name), usize>,
        /// The bytes of repeats that each peer has drawn, or has let lapse.
        spent: BTreeMap<P, u64>,
        /// The tick of the last chunk from each peer, in any lane.
        busy: BTreeMap<P, u64>,
        ticks: u64,
        /// The bytes of a window.
        pub window: usize,
    }

    impl<P: Clone + Ord> Streams<P> {
        pub fn new() -> Self {
            let (lanes, served, spent, busy) = Default::default();
            Streams { lanes, served, spent, busy, ticks: 0, window: WINDOW * CHUNK }
        }

        /// Keeps exactly these streams, and gives the requests to send now.
        pub fn keep(&mut self, wanted: Wanted<P>) -> Vec<(P, Message)> {
            let mut out = Vec::new();
            for ((peer, _), lane) in &mut self.lanes {
                let dropped =
                    lane.streams.extract_if(.., |name, _| !wanted.contains_key(&(peer.clone(), *name)));
                for (name, stream) in dropped.filter(|(_, stream)| stream.open.is_some()) {
                    if lane.stale.len() < MARKS || lane.stale.contains_key(&name) {
                        let stale = lane.stale.entry(name).or_insert((0, 0, stream.sent.0));
                        *stale = (stale.0 + stream.flying(), stale.1 + 1, stale.2);
                    }
                    lane.came = self.ticks;
                    out.push((peer.clone(), Message::Want(name, 0, 0, 0)));
                }
            }
            for ((peer, name), (order, most)) in wanted {
                let fresh = || Lane {
                    streams: BTreeMap::new(),
                    stale: BTreeMap::new(),
                    heard: 0,
                    came: 0,
                    wait: WAIT.0,
                    ended: 0,
                };
                let lane = self.lanes.entry((peer, lane(name))).or_insert_with(fresh);
                let stream = lane.streams.entry(name).or_default();
                (stream.order, stream.most) = (order, most);
            }
            for ((peer, _), lane) in &mut self.lanes {
                let requests = lane.fill(self.ticks, self.window, CHUNK);
                out.extend(requests.into_iter().map(|request| (peer.clone(), request)));
            }
            out
        }

        /// Repeats the requests whose wait has ended, behind the other streams of their round.
        pub fn tick(&mut self) -> Vec<(P, Message)> {
            self.ticks += 1;
            let mut out = Vec::new();
            for ((peer, _), lane) in &mut self.lanes {
                // Each stream with open requests has a clock, which chunks of newer streams do not put off.
                let open = lane.streams.values().filter(|stream| stream.open.is_some());
                let heard = open.map(|stream| stream.since).fold(lane.heard, u64::min);
                // Lanes share a link, so a lane waits for a while longer if other chunks come.
                let busy = self.busy.get(peer).map_or(0, |busy| (heard + REFILL).min(*busy));
                let apart = lane.ended + lane.wait <= self.ticks || heard + WAIT.1 <= self.ticks;
                if self.ticks < heard.max(busy) + lane.wait || !apart {
                    continue;
                }
                // Only what has waited a whole wait closes, and marks go only a wait after `came`.
                let (mut missed, marks, wait) = (Vec::new(), lane.stale.len(), lane.wait);
                let late = |stream: &Stream| stream.open.is_some() && stream.since + wait <= self.ticks;
                let least =
                    lane.streams.values().filter(|stream| late(stream)).map(|stream| stream.leave).min();
                for (name, stream) in lane.streams.iter_mut().filter(|(_, stream)| late(stream)) {
                    (stream.open, stream.misses) = (None, stream.misses + 1);
                    stream.yields = Some(stream.leave) != least;
                    missed.push(*name);
                }
                if lane.came + wait <= self.ticks {
                    lane.stale.clear();
                }
                if !missed.is_empty() || lane.stale.len() < marks {
                    // The window may still be on its way, so only one chunk is to come twice.
                    (lane.wait, lane.ended) = (WAIT.1.min(2 * wait), self.ticks);
                    let requests = lane.fill(self.ticks, self.window, CHUNK);
                    // What makes way is withdrawn, so that no more than a window waits at the holder.
                    missed.retain(|name| lane.streams[name].open.is_none());
                    for name in &missed {
                        if lane.stale.len() < MARKS || lane.stale.contains_key(name) {
                            lane.stale.entry(*name).or_insert((0, 0, lane.streams[name].sent.0)).1 += 1;
                        }
                    }
                    let withdrawn = missed.into_iter().map(|name| Message::Want(name, 0, 0, 0));
                    out.extend(withdrawn.chain(requests).map(|request| (peer.clone(), request)));
                }
            }
            out
        }

        /// Takes a chunk. It gives the next requests to this peer, and the whole stream once it has ended.
        pub fn take(
            &mut self,
            peer: &P,
            (kind, digest): Name,
            total: usize,
            from: usize,
            bytes: &[u8],
        ) -> (Vec<Message>, Option<Vec<u8>>) {
            let name = (kind & !AGAIN, digest);
            let Some(lane) = self.lanes.get_mut(&(peer.clone(), lane(name))) else {
                return (Vec::new(), None);
            };
            self.busy.insert(peer.clone(), self.ticks);
            let heard = lane.heard;
            lane.came = self.ticks;
            if let Some(stale) = lane.stale.get_mut(&name) {
                let counted = stale.0 > 0;
                *stale = (stale.0.saturating_sub(bytes.len()), stale.1 - u32::from(total == 0), stale.2);
                let first = stale.2;
                // All bytes of a dropped stream have come, so no word is needed. Those of one that made way are not counted.
                if counted && stale.0 == 0 && total != 0 && !lane.streams.contains_key(&name) {
                    lane.stale.remove(&name);
                }
                lane.renew(first, self.ticks);
            }
            if total == 0 {
                let freed = lane.stale.extract_if(.., |_, stale| stale.1 == 0).count() > 0;
                return (if freed { lane.fill(self.ticks, self.window, CHUNK) } else { Vec::new() }, None);
            }
            // While the name has a mark, a chunk may be one of the withdrawn request.
            let old = lane.stale.contains_key(&name);
            let Some(stream) = lane.streams.get(&name) else {
                return (lane.fill(self.ticks, self.window, CHUNK), None);
            };
            if stream.done || from >= stream.asked {
                return (Vec::new(), None);
            }
            lane.renew(stream.sent.0, self.ticks);
            let stream = lane.streams.get_mut(&name).expect("it was there");
            let (held, took) = (stream.held.len(), self.ticks - heard);
            if from > held && from.is_multiple_of(CHUNK) && from + bytes.len() <= stream.most {
                stream.ahead.insert(from, (total, bytes.to_vec()));
            }
            let mut whole = None;
            if from == held {
                let mut chunk = Some((total, bytes.to_vec()));
                while let Some((total, bytes)) = chunk.filter(|_| !stream.done) {
                    let next = stream.held.len() + bytes.len();
                    if total > stream.most || next > total || (next < total && bytes.len() < CHUNK) {
                        (stream.done, stream.held) = (true, Vec::new());
                    } else {
                        stream.held.extend_from_slice(&bytes);
                        (stream.misses, stream.done) = (0, next == total);
                        whole = stream.done.then(|| std::mem::take(&mut stream.held));
                    }
                    chunk = stream.ahead.remove(&next);
                }
                lane.wait = (WAIT.0 + 2 * took).max(lane.wait * 3 / 4).min(WAIT.1);
            }
            // Links keep their order. So a gap shows a loss, a fresh chunk shows that an earlier repeat is lost or held
            // back, and after the end of a repeat nothing older is on its way.
            let held = stream.held.len();
            let next = stream.ahead.keys().next().copied();
            let last = kind & AGAIN != 0
                && (from + 1..=from + CHUNK).contains(&stream.again.0.min(total))
                && held < stream.again.1;
            let drawn = stream.repeated.is_some() && held < stream.again.0;
            let lost = last || (next.is_some() && !(drawn && (old || from < stream.again.1)));
            let mut again = CHUNK;
            if stream.done {
                stream.ahead.clear();
            } else if lost {
                (stream.repeated, again) = (Some(held), next.unwrap_or(stream.again.1) - held);
            } else if stream.open.is_none_or(|end| held < end) {
                // Each chunk frees room for the next.
                return (lane.fill(self.ticks, self.window, again), None);
            }
            stream.open = None;
            (lane.fill(self.ticks, self.window, again), whole)
        }

        /// The request to serve. It takes in a waiting one only if nothing of that one has been served.
        pub fn due(&self, peer: &P, name: Name, waiting: Option<Asked>, new: Asked) -> Asked {
            let mark = self.served.get(&(peer.clone(), name)).copied().unwrap_or_default();
            join(waiting.filter(|waiting| waiting.0 as usize >= mark), new)
        }

        /// The chunks for a request. A peer draws each byte once, and repeats from its allowance.
        pub fn serve(
            &mut self,
            peer: &P,
            name: Name,
            bytes: &Bytes,
            (from, count, mut again): Asked,
        ) -> Vec<Message> {
            let earned = self.earned();
            let mark = self.served.entry((peer.clone(), name)).or_default();
            let spent = self.spent.entry(peer.clone()).or_default();
            *spent = (*spent).max(earned);
            let mut out = Vec::new();
            for at in (from as usize..bytes.len()).step_by(CHUNK).take(WINDOW.min(count.into())) {
                let (to, mut kind) = (bytes.len().min(at + CHUNK), name.0);
                if at < *mark {
                    // A short chunk counts as a kibibyte.
                    let cost = (to - at).max(1024) as u64;
                    if again == 0 || *spent + cost > earned + SAVED {
                        continue;
                    }
                    (again, *spent, kind) = (again - 1, *spent + cost, kind | AGAIN);
                }
                *mark = (*mark).max(to);
                out.push(Message::Chunk((kind, name.1), bytes.len() as u32, at as u32, bytes.slice(at..to)));
            }
            out
        }

        /// Forgets what was served of pieces that are gone.
        pub fn forget(&mut self, held: impl Fn(Name) -> bool) {
            self.served.retain(|(_, (kind, digest)), _| held((kind & !SHARD, *digest)));
        }

        /// Lets each peer draw this stream anew.
        pub fn renew(&mut self, name: Name) {
            self.served.retain(|(_, served), _| *served != name);
        }

        /// Forgets the peers with no stream and no debt.
        pub fn close(&mut self) {
            self.lanes.retain(|_, lane| !lane.streams.is_empty());
            self.busy.clear();
            let earned = self.earned();
            self.spent.retain(|_, spent| *spent > earned);
        }

        fn earned(&self) -> u64 {
            self.ticks * (WINDOW * CHUNK) as u64 / REFILL
        }
    }

    dump!();
}

dump!();

/// A small generator, so that each run can be replayed from its number.
struct Coins(u64);

impl Coins {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }
}

const KINDS: [u8; 7] = [HEAD, PART, BUNDLE, HEAD | SHARD, TABLE | SHARD, BLOCK | SHARD, KEYS];
const SIZES: [usize; 9] =
    [0, 5, 900, CHUNK - 1, CHUNK, CHUNK + 1, 3 * CHUNK + 7, 9 * CHUNK, 21 * CHUNK + 100];

fn text(messages: &[Message]) -> Vec<Bytes> {
    messages.iter().map(commonware_codec::Encode::encode).collect()
}

fn sent(messages: Vec<(u8, Message)>) -> (Vec<u8>, Vec<Message>) {
    messages.into_iter().unzip()
}

/// The end of what the reader has asked for, by peer and name.
fn asked_ends(all: &Streams<u8>) -> BTreeMap<(u8, Name), usize> {
    let streams = all.lanes.iter().flat_map(|(key, lane)| lane.streams.iter().map(|one| (key.0, one)));
    streams.map(|(peer, (name, stream))| ((peer, *name), stream.asked)).collect()
}

/// Runs both forms on one sequence of calls, with spans in which no chunk arrives and more streams open. It gives the
/// number of whole streams, of chunks that came again on a repeated request, of those that came again to a stream
/// opened anew, and of ticks that held a due request back, or the first step at which the forms differ.
fn run(seed: u64, steps: usize, window: usize) -> Result<[usize; 4], usize> {
    let mut coins = Coins(seed);
    let (mut lib, mut alt) = (Streams::<u8>::new(), alt::Streams::<u8>::new());
    let (mut holder, data): (_, Bytes) =
        (Streams::new(), (0..22 * CHUNK).map(|at| (at % 251) as u8).collect());
    alt.window = window;
    let name = |k: usize| (KINDS[k % 7], [k as u8; 48]);
    let size = |k: usize| SIZES[(k + seed as usize) % 9];
    let (mut link, mut counts) = (std::collections::VecDeque::new(), [0; 4]);
    let mut kept = Wanted::new();
    for step in 0..steps {
        let (peer, k, ends) = (coins.below(3) as u8, coins.below(12), asked_ends(&lib));
        let ask = |coins: &mut Coins| {
            let at = (coins.below(24) * CHUNK + coins.pick(&[0, 0, 0, 1])) as u32;
            (coins.pick(&[at, at, u32::MAX]), coins.pick(&[0, 1, 2, 16, 255]), coins.pick(&[0, 1, 16, 255]))
        };
        let down = step % 1000 >= 600;
        let call = match coins.below(20) {
            5 if down => 0,
            6..=13 if down => 1,
            call => call,
        };
        let (peers, asks, same) = match call {
            0 => {
                let mut wanted = if down { kept } else { Wanted::new() };
                for _ in 0..coins.below(if down { 2 } else { 14 }) {
                    let (peer, k) = (coins.below(3) as u8, coins.below(12));
                    let most = size(k) + coins.pick(&[0, 0, 0, 9, 2 * CHUNK]);
                    wanted.insert((peer, name(k)), (coins.below(3) as u64, most));
                }
                kept = wanted.clone();
                let ((peers, asks), (theirs, other)) =
                    (sent(lib.keep(wanted.clone())), sent(alt.keep(wanted)));
                let same = peers == theirs && text(&asks) == text(&other);
                (peers, asks, same)
            }
            1..=4 => {
                holder.tick();
                let ((peers, asks), (theirs, other)) = (sent(lib.tick()), sent(alt.tick()));
                let open = |lane: &Lane| lane.streams.values().any(|stream| stream.open.is_some());
                let held = |lane: &&Lane| open(lane) && lane.oldest() + REFILL + lane.wait <= lib.ticks;
                counts[3] += lib.lanes.values().filter(held).count();
                let same = peers == theirs && text(&asks) == text(&other);
                (peers, asks, same)
            }
            5..=13 => {
                // The next chunk on the link, which is sometimes lost, or else a chunk of any shape.
                let (peer, name, total, at, bytes) = match link.pop_front() {
                    Some(_) if coins.below(9) == 0 => continue,
                    Some((peer, Message::Chunk(name, total, at, bytes))) if coins.below(30) > 0 => {
                        (peer, name, total as usize, at as usize, bytes)
                    }
                    _ => {
                        let name = (name(k).0 | coins.pick(&[0, AGAIN]), name(k).1);
                        let total = coins.pick(&[0, size(k), size(k), size(k) + 1, u32::MAX as usize]);
                        let at = coins.below(23) * CHUNK + coins.pick(&[0, 0, 0, 1]);
                        (peer, name, total, at, data.slice(..coins.pick(&[0, 5, CHUNK - 1, CHUNK, CHUNK])))
                    }
                };
                let (asks, whole) = lib.take(&peer, name, total, at, &bytes);
                let (other, theirs) = alt.take(&peer, name, total, at, &bytes);
                counts[0] += usize::from(whole.is_some());
                let same = whole == theirs && text(&asks) == text(&other);
                (vec![peer; asks.len()], asks, same)
            }
            14..=16 => {
                let (waiting, asked) = ((coins.below(3) > 0).then_some(ask(&mut coins)), ask(&mut coins));
                let asked = waiting.filter(|_| coins.below(2) == 0).map_or(asked, |(at, count, _)| {
                    (at.wrapping_add(u32::from(count) * CHUNK as u32), asked.1, asked.2)
                });
                let due = lib.due(&peer, name(k), waiting, asked);
                let piece = data.slice(..size(k));
                let same = due == alt.due(&peer, name(k), waiting, asked)
                    && [true, false]
                        .iter()
                        .all(|drew| waits(waiting, due, *drew) == alt::waits(waiting, due, *drew))
                    && lane(name(k)) == alt::lane(name(k))
                    && text(&lib.serve(&peer, name(k), &piece, due))
                        == text(&alt.serve(&peer, name(k), &piece, due));
                (Vec::new(), Vec::new(), same)
            }
            17 => {
                lib.renew(name(k));
                alt.renew(name(k));
                (Vec::new(), Vec::new(), true)
            }
            18 => {
                let held = |(kind, digest): Name| (usize::from(kind) + usize::from(digest[0]) + k) % 5 > 0;
                lib.forget(held);
                alt.forget(held);
                (Vec::new(), Vec::new(), true)
            }
            _ => {
                if coins.below(20) == 0 {
                    lib.close();
                    alt.close();
                }
                (Vec::new(), Vec::new(), true)
            }
        };
        if !same || dump(&lib) != alt::dump(&alt) {
            return Err(step);
        }
        for (peer, ask) in peers.into_iter().zip(asks) {
            let Message::Want(name, at, count, again) = ask else { unreachable!() };
            let piece = data.slice(..size(usize::from(name.1[0])));
            let chunks = match count {
                0 => vec![Message::Chunk(name, 0, 0, Bytes::new())],
                _ => holder.serve(&peer, name, &piece, (at, count, again)),
            };
            let marked = |chunk: &&Message| matches!(chunk, Message::Chunk(name, ..) if name.0 & AGAIN != 0);
            let repeated = ends.get(&(peer, name)).is_some_and(|end| (at as usize) < *end);
            counts[if repeated { 1 } else { 2 }] += chunks.iter().filter(marked).count();
            link.extend(chunks.into_iter().map(|chunk| (peer, chunk)));
        }
    }
    Ok(counts)
}

#[test]
fn both_forms_of_the_streams_agree() {
    let runs: Vec<_> = (0..40).map(|seed| run(seed, 2500, WINDOW * CHUNK).unwrap()).collect();
    let counts = [0, 1, 2, 3].map(|i| runs.iter().map(|run| run[i]).sum::<usize>());
    assert!(counts.iter().all(|count| *count > 400), "{counts:?}");
}

#[test]
fn another_window_is_seen() {
    assert!((0..40).all(|seed| run(seed, 1500, WINDOW * CHUNK - 1).is_err()));
}

#[test]
fn both_forms_gather_alike() {
    let (mut coins, mut lib, mut alt, mut given) = (Coins(7), Gathered::default(), BTreeMap::new(), 0);
    for _ in 0..5000 {
        let (k, top, shard) = (coins.below(7) as u16, [coins.below(3) as u8; 48], coins.next() as u8);
        let taken = lib.gather(2, k, top, shard);
        assert_eq!(taken, alt::gather(&mut alt, 2, k, &top, shard));
        assert_eq!(lib.0, alt);
        given += usize::from(taken.is_some());
    }
    assert!(given > 500);
}

/// Many dropped streams reach the bound on marks.
#[test]
fn both_forms_bound_their_marks() {
    let (mut lib, mut alt) = (Streams::<u8>::new(), alt::Streams::<u8>::new());
    for k in 0..2 * MARKS as u32 {
        let name = |k: u32| (HEAD, std::array::from_fn(|i| k.to_le_bytes()[i % 4]));
        let wanted: Wanted<u8> =
            [k, k % 7].into_iter().map(|k| ((0, name(k)), (0, 9))).take(1 + k as usize % 2).collect();
        assert_eq!(text(&sent(lib.keep(wanted.clone())).1), text(&sent(alt.keep(wanted)).1));
        assert_eq!(dump(&lib), alt::dump(&alt));
    }
    assert_eq!(lib.lanes[&(0, BUNDLE)].stale.len(), MARKS);
}
