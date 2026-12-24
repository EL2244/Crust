//! A session of the lasting engine alone, on dealt stores, with a coordinator that may change what it carries.
use glaze_lasting_levers::beside;
use glaze_lasting_levers::check::{self, Claim};
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::deal;
use glaze_lasting_levers::draws::Draws;
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pairs::Pairs;
use glaze_lasting_levers::params::Form;
use glaze_lasting_levers::session::{self, Carries, Plan, Session, Step, Sums};
use glaze_lasting_levers::store::Loaded;
use glaze_lasting_levers::zq::Zq;
use harness::seed::fixed;
use moulin_core::field::Fp;
use moulin_mpc::channel::{Channel, Round};
use moulin_mpc::coins::Coins;
use moulin_mpc::gather::Gather;
use moulin_mpc::parties::Side;
use moulin_mpc::rounds::{commitments, nonces, toss};
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::toss::Tosses;
use moulin_mpc::wire::{Field, common_to, len, private_to, sent_by};

/// Members with loaded stores, and the lists of marks on their disks.
pub struct World {
    pub members: Vec<Member>,
    pub loaded: Vec<Loaded>,
    pub disks: Vec<Vec<u8>>,
    pub sk: Vec<i64>,
}

impl World {
    pub fn new(form: Form, t: usize, n: usize, seed: u8) -> World {
        World::on(form, t, n, [seed; 32], [seed + 1; 32])
    }

    pub fn on(form: Form, t: usize, n: usize, keys: [u8; 32], seed: [u8; 32]) -> World {
        let members = deal::members(t, n, &keys);
        let (stores, sk) = deal::stores(form, &members, &seed);
        let (mut loaded, mut disks) = (Vec::new(), Vec::new());
        for (store, member) in stores.into_iter().zip(&members) {
            let (bytes, marks) = store.write();
            loaded.push(Loaded::settled(member, &bytes, &marks).expect("a dealt store loads"));
            disks.push(marks);
        }
        World { members, loaded, disks, sk }
    }

    pub fn marked(&self, party: usize) -> Vec<usize> {
        self.loaded[party].marked().expect("no write is owed")
    }
}

/// One party of a run.
pub struct Seat {
    pub party: usize,
    pub channel: Channel,
    coins: Coins,
    tosses: Tosses,
    secret: [u8; 64],
    pub session: Option<Session>,
    /// The 64 bytes of toss 1.
    pub toss: [u8; 64],
    moved: (usize, Zq),
}

/// What a play may change in a round: the messages, with the seats that made them, and then the replies.
pub trait Play {
    fn messages(&mut self, _round: usize, _seats: &mut [Seat], _messages: &mut [Vec<u8>]) {}
    fn replies(&mut self, _round: usize, _seats: &[Seat], _replies: &mut [Vec<u8>]) {}
    /// The sums of samples and the quotients by rank, or nothing and the carries by rank.
    fn handed(&mut self, _round: usize, _common: &mut Vec<u8>, _private: &mut [Vec<u8>]) {}
    /// The place at which the last member commits to another value, and by how much.
    fn moved(&self) -> Option<(usize, Zq)> {
        None
    }
    /// Whether the hosts write their marks.
    fn writes(&self) -> bool {
        true
    }
}

pub struct Honest;
impl Play for Honest {}

/// A run up to the reply to Multiply.
pub struct Run {
    pub set: Vec<usize>,
    pub plan: Plan,
    pub seats: Vec<Seat>,
    /// By round, the bytes that place 0 sent and received.
    pub bytes: Vec<[usize; 2]>,
    /// All messages by round, and then those of each Check.
    pub messages: Vec<Vec<Vec<u8>>>,
    /// By round, the digest after its reply. A round that falls holds the digest of the round after it.
    pub seen: Vec<[u8; 64]>,
    /// The slots of Q cy.
    pub carried: Vec<Fp>,
}

/// Messages by sender and receiver.
pub type Parts = [Vec<Vec<u8>>];

/// The round whose reply was refused, and what each place said.
pub type Stop = (usize, Vec<Option<Abort>>);

/// So many samples, of which the last one comes back whole, with all crosses among the first four that the cap allows.
pub fn plan(class: Class, samples: usize, groups: usize) -> Plan {
    let crosses = (0..samples.min(4)).flat_map(|a| (a + 1..samples.min(4)).map(move |b| [a, b]));
    let products = (0..samples).map(|j| [j, j]).chain(crosses).collect();
    Plan { class, samples, products, last: samples.saturating_sub(1), groups }
}

/// Rounds 0 to 5: nonces, Upload, toss 1, Project, the early test and Multiply. A hashed class projects in round 2.
fn fields(round: usize, plan: &Plan) -> Vec<Field> {
    let (project, hashed) = (session::fields(Step::Project, plan), plan.class.hashed());
    match round {
        0 => nonces(Side::Signers),
        1 => [vec![commitments(1)], session::fields(Step::Listed, plan)].concat(),
        2 => [vec![toss(1)], if hashed { project } else { Vec::new() }].concat(),
        3 => project,
        4 => session::fields(Step::Early, plan),
        _ => Vec::new(),
    }
}

fn next(round: usize, plan: &Plan) -> usize {
    round + 1 + (round == 2 && plan.class.hashed()) as usize
}

/// The digest, with the sums of samples in it.
pub fn folded(digest: &[u8; 64], sums: &[u8]) -> [u8; 64] {
    mldsa::keccak::Xof::labelled(b"fold").with(digest).with(sums).digest64()
}

fn task(set: &[usize], name: &[u8; 64]) -> Task {
    let signers = set.iter().map(|&j| j as u8 + 1).collect();
    let (design, kind) = (*b"levers??", Kind::Batch);
    Task { design, kind, attempts: 0, committee: [1; 64], signers, name: Some(*name), resharing: None }
}

impl Seat {
    /// Takes the reply to a round, and gives the message of the next one.
    fn step(
        &mut self,
        round: usize,
        run: (&[usize], &Plan, bool),
        own: (&Member, &mut Loaded, &mut Vec<u8>),
        reply: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let ((set, plan, writes), (member, loaded, disk)) = (run, own);
        let (before, s, parties) = (self.channel.digest, set.len(), &self.channel.parties);
        let (due, place) = (fields(round, plan), self.channel.place);
        let cut = len(&common_to(&due, parties, place)) + len(&private_to(&due, parties, place));
        let (reply, more) = reply.split_at(cut.min(reply.len()));
        let (landed, mut riding) = (self.channel.receive(reply)?, Vec::new());
        let sid = self.channel.sid;
        let data = match (round, self.session.as_mut()) {
            (0, _) => {
                self.coins.derive(&sid);
                let (pairs, draws, digest) =
                    (Pairs::new(member, set), Draws::new(&self.secret, &sid), self.channel.digest);
                let (session, listed, samples, frames) = if self.moved.1 == Zq::ZERO {
                    Session::upload(loaded, pairs, plan.clone(), &sid, &digest, draws)?
                } else {
                    Session::upload_moved(loaded, pairs, plan.clone(), [&sid, &digest], draws, self.moved)?
                };
                (self.session, riding) = (Some(session), [samples, frames].concat());
                vec![self.tosses.draw(&self.channel, &self.coins)?, listed]
            }
            (1, Some(x)) => {
                self.tosses.keep(&landed, 0);
                let [a, b] =
                    [0, 4].map(|at| u32::from_le_bytes(core::array::from_fn(|i| more[at + i])) as usize);
                let (sums, rest) = more[8..].split_at(a);
                self.channel.digest = folded(&self.channel.digest, sums);
                x.uploaded(loaded, &before, &landed, 1, sums, &rest[..b], &rest[b..])?;
                let z = if plan.class.hashed() { x.project(&self.channel.digest)? } else { Vec::new() };
                [vec![self.tosses.opening(1)], z].concat()
            }
            (2 | 3, Some(x)) => {
                if round == 2 {
                    self.toss = self.tosses.open(&self.channel, &landed, 1)?.stream(0, 0).bytes::<64>();
                }
                if next(round, plan) == 3 {
                    x.project(&self.toss)?
                } else {
                    x.projected(&landed, 3 - round)?;
                    x.early(loaded, &self.toss, &self.channel.digest)?
                }
            }
            (4, Some(x)) => {
                let write = x.test_early(loaded, &before, &landed, 0)?;
                if writes {
                    *disk = write.bytes().to_vec();
                    loaded.written(write)?;
                }
                riding = x.multiply(loaded)?;
                assert_eq!(riding.len(), session::sent_bits(plan, s));
                Vec::new()
            }
            (_, Some(x)) => {
                x.multiplied(more)?;
                return Ok(Vec::new());
            }
            _ => return Err(Abort::State),
        };
        let sent = self.channel.send(Round::new(fields(next(round, plan), plan), data));
        Ok([sent.expect("a message"), riding].concat())
    }

    pub fn session(&self) -> &Session {
        self.session.as_ref().expect("a session")
    }
}

/// The members of a set with their stores and disks.
fn seated<'a>(world: &'a mut World, set: &[usize]) -> Vec<(&'a Member, &'a mut Loaded, &'a mut Vec<u8>)> {
    let all = world.members.iter().zip(world.loaded.iter_mut()).zip(world.disks.iter_mut());
    all.filter(|x| set.contains(&x.0.0.party())).map(|((a, b), c)| (a, b, c)).collect()
}

fn side_by_side<A: Send, T: Send>(jobs: Vec<A>, f: impl Fn(usize, A) -> T + Sync) -> Vec<T> {
    let f = &f;
    std::thread::scope(|scope| {
        let start = |(i, job)| {
            let thread = std::thread::Builder::new().stack_size(1 << 23);
            thread.spawn_scoped(scope, move || f(i, job)).expect("a thread")
        };
        let running: Vec<_> = jobs.into_iter().enumerate().map(start).collect();
        running.into_iter().map(|t| t.join().expect("a party ends")).collect()
    })
}

/// Rounds 0 to 5, or those up to the reply to the last named round.
pub fn run(
    world: &mut World,
    set: &[usize],
    plan: &Plan,
    number: u64,
    last: usize,
    play: &mut dyn Play,
) -> Result<Run, Stop> {
    let (task, s) = (task(set, world.loaded[set[0]].name()), set.len());
    let seat = |(place, &party): (usize, &usize)| {
        let keys = Pairs::channel_keys(&world.members[party], set);
        let at = number << 8 | party as u64;
        Seat {
            party,
            channel: Channel::party(task.clone(), 0, place, keys, None),
            coins: Coins::new(&fixed::<64>("session/long", at), &fixed("session/fresh", at)),
            tosses: Tosses::new(1, 1),
            secret: fixed("session/draws", at),
            session: None,
            toss: [0; 64],
            moved: play.moved().filter(|_| place + 1 == s).unwrap_or((0, Zq::ZERO)),
        }
    };
    let mut seats: Vec<Seat> = set.iter().enumerate().map(seat).collect();
    let first = |x: &mut Seat| x.channel.send(Round::new(fields(0, plan), vec![x.coins.nonce(&task)]));
    let mut messages: Vec<Vec<u8>> = seats.iter_mut().map(|x| first(x).expect("a nonce")).collect();
    let (mut hub, mut bytes) = (Channel::coordinator(task.clone(), 0, None), Vec::new());
    let (mut all, mut seen, mut carried, mut round) = (Vec::new(), Vec::new(), Vec::new(), 0);
    while round <= last {
        play.messages(round, &mut seats, &mut messages);
        let mut gather = Gather::new(fields(round, plan), hub.parties.clone());
        let (mut sums, mut carries, mut riding) =
            (Sums::new(plan, s), Carries::new(plan, s), vec![Vec::new(); s]);
        for (place, message) in messages.iter().enumerate() {
            let (sent, more) = message.split_at(len(&sent_by(&fields(round, plan), &hub.parties, place)));
            gather.take(place, sent).expect("the coordinator takes the message");
            if round == 1 {
                let (samples, frames) = more.split_at(session::sent_samples(plan));
                assert!(sums.take(samples));
                for (k, one) in beside::read(frames, s - 1).expect("frames").into_iter().enumerate() {
                    beside::put(one, &mut riding[k + (k >= place) as usize]);
                }
            }
            assert!(round != 5 || carries.take(more));
        }
        let (landed, private) = gather.close(Vec::new());
        hub.absorb(&landed);
        let (mut common, mut own) = (Vec::new(), vec![Vec::new(); s]);
        if round == 1 {
            (common, own) = sums.close();
            assert_eq!(
                [common.len(), own[0].len()],
                [session::summed(plan, s), session::quotients(plan, s, 0)]
            );
        } else if round == 5 {
            (carried, own) = carries.close();
            assert_eq!(own[s - 1].len(), session::carries(plan, s, s - 1));
        }
        play.handed(round, &mut common, &mut own);
        let reply = |p: usize| {
            let sizes = [common.len(), own[p].len()].map(|x| (x as u32).to_le_bytes()).concat();
            let sizes = if round == 1 { &sizes[..] } else { &[] };
            [landed.all_common(), &private[p], sizes, &common, &own[p], &riding[p]].concat()
        };
        let mut replies = Vec::from_iter((0..s).map(reply));
        if round == 1 {
            hub.digest = folded(&hub.digest, &common);
        }
        play.replies(round, &seats, &mut replies);
        let (jobs, writes) = (seats.iter_mut().zip(seated(world, set)).collect(), play.writes());
        let done =
            side_by_side(jobs, |i, (seat, own)| seat.step(round, (set, plan, writes), own, &replies[i]));
        if done.iter().any(Result::is_err) {
            return Err((round, done.into_iter().map(Result::err).collect()));
        }
        // A round that falls has empty entries in bytes and all, and in seen the digest after the next round.
        bytes.resize(round, [0; 2]);
        bytes.push([messages[0].len(), replies[0].len()]);
        seen.resize(round + 1, hub.digest);
        all.resize(round, Vec::new());
        all.push(core::mem::replace(&mut messages, done.into_iter().flatten().collect()));
        round = next(round, plan);
    }
    Ok(Run { set: set.to_vec(), plan: plan.clone(), seats, bytes, messages: all, seen, carried })
}

impl Run {
    /// The slots, as the sums of all shares.
    pub fn slots(&self) -> Vec<Fp> {
        let sum = |i| self.seats.iter().fold(Fp::ZERO, |x, s| x + s.session().slots()[i]);
        (0..256 * self.plan.samples).map(sum).collect()
    }

    /// True claims on a few slots.
    pub fn claims(&self, count: usize) -> Vec<Claim> {
        let (a, n) = (self.slots(), 256 * self.plan.samples);
        let claim = |i: usize| {
            let terms: Vec<_> =
                (0..1 + i % 4).map(|j| ((7 * i + 101 * j) % n, Fp::from_i64((i * j) as i64 - 5))).collect();
            Claim { value: terms.iter().fold(Fp::ZERO, |x, t| x + t.1 * a[t.0]), terms }
        };
        (0..count).map(claim).collect()
    }

    /// One Check. claims gives those of each place, and change sees the messages by sender and receiver.
    pub fn check(
        &mut self,
        world: &mut World,
        group: usize,
        claims: &(dyn Fn(usize) -> Vec<Claim> + Sync),
        change: &mut dyn FnMut(&mut Parts),
    ) -> Vec<Result<(), Abort>> {
        let (s, size) = (self.set.len(), check::BYTES);
        let jobs = self.seats.iter_mut().zip(seated(world, &self.set)).collect();
        let calls = side_by_side(jobs, |i, (seat, own)| {
            let vw = seat.channel.digest;
            seat.session.as_mut().expect("a session").check(own.1, group, &claims(i), &vw)
        });
        if calls.iter().any(Result::is_err) {
            return calls.into_iter().map(|x| x.map(|_| ())).collect();
        }
        let (calls, sent): (Vec<_>, Vec<_>) = calls.into_iter().flatten().unzip();
        let cut = |(i, m): (usize, &Vec<u8>)| {
            let mut parts: Vec<Vec<u8>> = m.chunks(size).map(<[u8]>::to_vec).collect();
            parts.insert(i, Vec::new());
            parts
        };
        let mut parts: Vec<Vec<Vec<u8>>> = sent.iter().enumerate().map(cut).collect();
        self.messages.push(sent);
        change(&mut parts);
        let jobs = self.seats.iter().zip(seated(world, &self.set)).zip(calls).collect();
        side_by_side(jobs, |i, ((seat, own), call)| {
            let incoming: Vec<u8> = (0..s).flat_map(|j| parts[j][i].clone()).collect();
            let read = seat.session().read_check(own.1, call, &incoming)?;
            let (tested, write) = seat.session().test(own.1, read, &vec![0; s - 1])?;
            *own.2 = write.bytes().to_vec();
            own.1.written(write)?;
            seat.session().accept(own.1, tested)
        })
    }
}
