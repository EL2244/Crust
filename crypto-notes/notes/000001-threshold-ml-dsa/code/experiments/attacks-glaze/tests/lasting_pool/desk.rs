//! Pools of glaze-lasting that a test leads by hand. A seat is a process: a signer and a load on the files of a disk.
#[path = "../../../../glaze/joined/tests/common/keys.rs"]
mod deal;

use deal::{Listed, REDUCED};
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::{Group, Key};
use glaze_lasting::coordinator::Pool;
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::Form;
use glaze_lasting::pool::{DESIGN, Request};
use glaze_lasting::sign::{Signer, Step};
use glaze_lasting::store::Loaded;
use moulin_mpc::channel::Channel;
use moulin_mpc::commitment;
use moulin_mpc::labels::Echo;
use moulin_mpc::task::Task;
use moulin_mpc::toss::Coin;
use std::sync::Arc;

/// 5 of 5 on the verifier of ML-DSA-87.
pub const ROW: u8 = 207;

/// A dealt signing key of the plain kind, with the files of dealt stores.
pub struct World {
    listed: Listed,
    pub group: Arc<Group>,
    /// The store and the list of marks of each party.
    pub disks: Vec<[Vec<u8>; 2]>,
    /// The engine key, for the judge.
    pub engine_key: Vec<i64>,
}

impl World {
    pub fn new(form: Form) -> World {
        let listed = Listed::passing_in(Kind::PLAIN, &[ROW], 0, 1).under_reduced();
        let group = Arc::new(listed.group(ROW, REDUCED, listed.assumed(ROW, REDUCED)).expect("a group"));
        let mut world = World { listed, group, disks: Vec::new(), engine_key: Vec::new() };
        let members = Vec::from_iter((0..5).map(|i| world.member(i)));
        let (stores, key) = glaze_lasting::deal::stores(form, &members, &[3; 32]);
        world.disks = stores.into_iter().map(|s| s.write()).map(|(s, m)| [s.to_vec(), m]).collect();
        world.engine_key = key;
        world
    }

    pub fn key(&self, i: usize) -> Key {
        self.listed.keys(ROW).swap_remove(i)
    }

    pub fn member(&self, i: usize) -> Member {
        Member::of(&self.group, &self.key(i)).expect("a member")
    }

    /// The pair keys of a party, for pads and tags.
    pub fn pairs(&self, i: usize) -> Pairs {
        Pairs::new(&self.member(i), &[0, 1, 2, 3, 4])
    }

    /// A new process of a party, on its disk as it stands.
    pub fn seat(&self, i: usize) -> Seat {
        let loaded = Loaded::settled(&self.member(i), &self.disks[i][0], &self.disks[i][1]).expect("a load");
        Seat { signer: Signer::new(self.group.clone(), self.key(i)), loaded, marks: self.disks[i][1].clone() }
    }

    pub fn seats(&self) -> Vec<Seat> {
        (0..5).map(|i| self.seat(i)).collect()
    }

    pub fn request(&self, seat: &Seat, blocks: usize, groups: usize) -> Request {
        let (name, form) = (seat.loaded.name(), seat.loaded.form());
        Request::new(&self.group, name, form, &[0, 1, 2, 3, 4], blocks, groups, true).expect("a request")
    }
}

pub struct Seat {
    pub signer: Signer,
    pub loaded: Loaded,
    /// The list of marks that the process wrote last.
    pub marks: Vec<u8>,
}

impl Seat {
    /// A reply of the session. A write that is owed is made, and the step goes on.
    pub fn round(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        match self.signer.round(&mut self.loaded, reply)? {
            Step::Send(message) => Ok(message),
            Step::Ready => Ok(Vec::new()),
            Step::Write(write) => self.written(write),
        }
    }

    pub fn written(&mut self, write: glaze_lasting::store::Write) -> Result<Vec<u8>, Abort> {
        self.marks = write.bytes().to_vec();
        self.loaded.written(write)?;
        self.signer.resume(&self.loaded)
    }
}

/// One call at all seats, side by side.
pub fn each<T: Send>(seats: &mut [Seat], f: impl Fn(usize, &mut Seat) -> T + Sync) -> Vec<T> {
    let f = &f;
    std::thread::scope(|s| {
        let thread = || std::thread::Builder::new().stack_size(1 << 23);
        let start = |(p, x)| thread().spawn_scoped(s, move || f(p, x)).expect("a thread");
        let running = Vec::from_iter(seats.iter_mut().enumerate().map(start));
        running.into_iter().map(|t| t.join().expect("a seat ends")).collect()
    })
}

/// A pool at the coordinator, with all that it has relayed.
pub struct Run {
    pub hub: Pool,
    pub task: Vec<u8>,
    /// The messages by round and place, and the replies in the same way.
    pub sent: Vec<Vec<Vec<u8>>>,
    pub replies: Vec<Vec<Vec<u8>>>,
}

impl Run {
    /// Round 0, on a count and 64 bytes for each party.
    pub fn start(seats: &mut [Seat], request: &Request, coins: impl Fn(usize) -> (u64, u8) + Sync) -> Run {
        let (hub, task) = Pool::new(request);
        let first = each(seats, |p, x| {
            let (count, byte) = coins(p);
            x.signer.start(&x.loaded, request, &task, count, &[byte; 64]).expect("a start")
        });
        Run { hub, task, sent: vec![first], replies: Vec::new() }
    }

    /// The messages of the open round.
    pub fn open(&mut self) -> &mut [Vec<u8>] {
        self.sent.last_mut().expect("a round")
    }

    /// The replies to the open round.
    pub fn close(&mut self) -> &mut [Vec<u8>] {
        let last = self.sent.last().expect("a round");
        last.iter().enumerate().for_each(|(p, m)| self.hub.take(p, m).expect("a message"));
        self.replies.push(self.hub.close().expect("replies"));
        self.replies.last_mut().expect("replies")
    }

    /// Delivers the last replies to these seats, the first ones of the set. An error is the first refusal.
    pub fn deliver(&mut self, seats: &mut [Seat]) -> Result<(), Abort> {
        let replies = self.replies.last().expect("replies");
        let next = each(seats, |p, x| x.round(&replies[p]));
        self.sent.push(next.into_iter().collect::<Result<_, _>>()?);
        Ok(())
    }

    /// A toss, from the commitments and openings that were relayed.
    pub fn toss(&self, number: u8) -> Coin {
        let mut channel = Channel::coordinator(Task::read(DESIGN, &self.task).expect("a task"), 0, None);
        channel.sid = self.hub.public().sid;
        let (mut sum, at) = ([0u8; 64], number as usize);
        for (l, (listed, opening)) in self.sent[1].iter().zip(&self.sent[2 * at]).enumerate() {
            let listed = &listed[128 * (at - 1)..128 * at];
            let piece = commitment::open(&channel, l, Echo::Toss(number), listed, &opening[..64], 64).0;
            let mut carry = 0u32;
            for (x, y) in sum.iter_mut().zip(piece) {
                carry += *x as u32 + y as u32;
                (*x, carry) = (carry as u8, carry >> 8);
            }
        }
        Coin::on(channel.sid, number as u16, sum)
    }

    /// Rounds with no change, until the messages of this round are sent.
    pub fn upto(&mut self, seats: &mut [Seat], round: usize) -> Result<(), Abort> {
        while self.sent.len() <= round {
            self.close();
            self.deliver(seats)?;
        }
        Ok(())
    }
}
