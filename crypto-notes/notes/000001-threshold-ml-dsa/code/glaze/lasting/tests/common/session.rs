//! A session of the lasting engine alone, on dealt stores, with a coordinator that may change what it carries.
use glaze_lasting::check::{self, Claim};
use glaze_lasting::deal;
use glaze_lasting::draws::Draws;
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::Form;
use glaze_lasting::session::{self, Plan, Session, Step};
use glaze_lasting::store::Loaded;
use harness::seed::fixed;
use moulin_core::field::Fp;
use moulin_mpc::channel::{Channel, Round};
use moulin_mpc::coins::Coins;
use moulin_mpc::gather::Gather;
use moulin_mpc::parties::Side;
use moulin_mpc::rounds::{commitments, nonces, toss};
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::toss::{Coin, Tosses};
use moulin_mpc::wire::Field;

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
    pub opened: Vec<Fp>,
    /// The last toss that opened.
    pub toss: Option<Coin>,
}

/// What a play may change in a round: the messages, with the seats that made them, and then the replies.
pub trait Play {
    fn messages(&mut self, _round: usize, _seats: &mut [Seat], _messages: &mut [Vec<u8>]) {}
    fn replies(&mut self, _round: usize, _seats: &[Seat], _replies: &mut [Vec<u8>]) {}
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
    /// By round, the digest after its reply and the total of the last toss.
    pub seen: Vec<[[u8; 64]; 2]>,
}

/// Messages by sender and receiver.
pub type Parts = [Vec<Vec<u8>>];

/// The round whose reply was refused, and what each place said.
pub type Stop = (usize, Vec<Option<Abort>>);

pub fn plan(slots: usize, groups: usize, lanes: usize) -> Plan {
    Plan { opened: (0..slots).map(|i| i % 3 == 0).collect(), groups, lanes }
}

fn fields(round: usize, plan: &Plan, s: usize) -> Vec<Field> {
    match round {
        0 => nonces(Side::Signers),
        1 => [vec![commitments(2)], session::fields(Step::Upload, plan, s)].concat(),
        2 => vec![toss(1)],
        3 => session::fields(Step::Project, plan, s),
        4 => vec![toss(2)],
        5 => session::fields(Step::Early, plan, s),
        _ => session::fields(Step::Multiply, plan, s),
    }
}

fn task(set: &[usize], name: &[u8; 64]) -> Task {
    let signers = set.iter().map(|&j| j as u8 + 1).collect();
    let (design, kind) = (*b"lasting?", Kind::Batch);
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
        let before = self.channel.digest;
        let landed = self.channel.receive(reply)?;
        let (sid, digest) = (self.channel.sid, self.channel.digest);
        let data = match (round, self.session.as_mut()) {
            (0, _) => {
                self.coins.derive(&sid);
                let (pairs, draws) = (Pairs::new(member, set), Draws::new(&self.secret, &sid));
                let (session, data) = Session::upload(loaded, pairs, plan.clone(), &sid, &digest, draws)?;
                self.session = Some(session);
                [vec![self.tosses.draw(&self.channel, &self.coins)?], data].concat()
            }
            (1, Some(s)) => {
                self.tosses.keep(&landed, 0);
                s.uploaded(loaded, &before, &landed, 1)?;
                vec![self.tosses.opening(1)]
            }
            (2, Some(s)) => s.project(self.toss.insert(self.tosses.open(&self.channel, &landed, 1)?))?,
            (3, Some(s)) => {
                s.projected(&landed, 0)?;
                vec![self.tosses.opening(2)]
            }
            (4, Some(s)) => {
                s.early(loaded, self.toss.insert(self.tosses.open(&self.channel, &landed, 2)?), &digest)?
            }
            (5, Some(s)) => {
                let write = s.test_early(loaded, &before, &landed, 0)?;
                if writes {
                    *disk = write.bytes().to_vec();
                    loaded.written(write)?;
                }
                s.multiply(loaded)?
            }
            (_, Some(s)) => {
                self.opened = s.multiplied(&landed, 0)?;
                return Ok(Vec::new());
            }
            _ => return Err(Abort::State),
        };
        Ok(self.channel.send(Round::new(fields(round + 1, plan, set.len()), data)).expect("a message"))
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

/// The seconds that place 0 spent on a core in each step, where the system shows them.
pub static SPENT: std::sync::Mutex<Vec<f64>> = std::sync::Mutex::new(Vec::new());

fn spent() {
    std::thread::yield_now();
    let text = std::fs::read_to_string("/proc/thread-self/schedstat").unwrap_or_default();
    let nanos = text.split(' ').next().and_then(|x| x.parse::<f64>().ok());
    SPENT.lock().expect("a lock").push(nanos.unwrap_or(0.0) / 1e9);
}

fn side_by_side<A: Send, T: Send>(jobs: Vec<A>, f: impl Fn(usize, A) -> T + Sync) -> Vec<T> {
    let f = &|i, job| {
        let out = f(i, job);
        if i == 0 {
            spent();
        }
        out
    };
    std::thread::scope(|scope| {
        let start = |(i, job)| {
            let thread = std::thread::Builder::new().stack_size(1 << 23);
            thread.spawn_scoped(scope, move || f(i, job)).expect("a thread")
        };
        let running: Vec<_> = jobs.into_iter().enumerate().map(start).collect();
        running.into_iter().map(|t| t.join().expect("a party ends")).collect()
    })
}

/// Rounds 0 to 6, or those up to the reply to the last named round.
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
            tosses: Tosses::new(1, 2),
            secret: fixed("session/draws", at),
            session: None,
            opened: Vec::new(),
            toss: None,
        }
    };
    let mut seats: Vec<Seat> = set.iter().enumerate().map(seat).collect();
    let first = |x: &mut Seat| x.channel.send(Round::new(fields(0, plan, s), vec![x.coins.nonce(&task)]));
    let mut messages: Vec<Vec<u8>> = seats.iter_mut().map(|x| first(x).expect("a nonce")).collect();
    let (mut hub, mut bytes) = (Channel::coordinator(task.clone(), 0, None), Vec::new());
    let (mut all, mut seen) = (Vec::new(), Vec::new());
    for round in 0..=last {
        play.messages(round, &mut seats, &mut messages);
        let mut gather = Gather::new(fields(round, plan, s), hub.parties.clone());
        for (place, message) in messages.iter().enumerate() {
            gather.take(place, message).expect("the coordinator takes the message");
        }
        let handed = session::hand_out(plan, s, gather.products());
        let (landed, private) = gather.close(handed);
        hub.absorb(&landed);
        let mut replies: Vec<Vec<u8>> = private.iter().map(|p| [landed.all_common(), p].concat()).collect();
        play.replies(round, &seats, &mut replies);
        bytes.push([messages[0].len(), replies[0].len()]);
        let (jobs, writes) = (seats.iter_mut().zip(seated(world, set)).collect(), play.writes());
        let done =
            side_by_side(jobs, |i, (seat, own)| seat.step(round, (set, plan, writes), own, &replies[i]));
        if done.iter().any(Result::is_err) {
            return Err((round, done.into_iter().map(Result::err).collect()));
        }
        seen.push([hub.digest, seats[0].toss.as_ref().map_or([0; 64], |t| *t.sum())]);
        all.push(core::mem::replace(&mut messages, done.into_iter().flatten().collect()));
    }
    Ok(Run { set: set.to_vec(), plan: plan.clone(), seats, bytes, messages: all, seen })
}

impl Run {
    /// The slots, as the sums of all shares.
    pub fn slots(&self) -> Vec<Fp> {
        let sum = |i| self.seats.iter().fold(Fp::ZERO, |x, s| x + s.session().slots()[i]);
        (0..self.plan.opened.len()).map(sum).collect()
    }

    /// True claims on a few slots.
    pub fn claims(&self, count: usize) -> Vec<Claim> {
        let (a, n) = (self.slots(), self.plan.opened.len());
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
        let (s, size) = (self.set.len(), check::bytes(self.plan.lanes));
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
        let jobs = self.seats.iter_mut().zip(seated(world, &self.set)).zip(calls).collect();
        side_by_side(jobs, |i, ((seat, own), call)| {
            let incoming: Vec<u8> = (0..s).flat_map(|j| parts[j][i].clone()).collect();
            let (tested, write) = seat.session.as_mut().expect("a session").test(own.1, call, &incoming)?;
            *own.2 = write.bytes().to_vec();
            own.1.written(write)?;
            seat.session().accept(own.1, tested)
        })
    }
}
