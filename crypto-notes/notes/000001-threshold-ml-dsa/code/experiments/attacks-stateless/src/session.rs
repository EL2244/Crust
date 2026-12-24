//! Sessions of signing under a coordinator that the adversary runs: it picks roles, items and facts, asks again as
//! often as it likes, and sees the honest replies of a round before the corrupt party gives its own. Honest parties
//! are those of the crate, and their callers approve the message that a play names in its sessions.
use crate::fault;
use nunatak_stateless::Abort;
use nunatak_stateless::link::{
    Delivery, Fact, Given, Kind, Proof, Reply, Request, Session, Slots, next_view, slot_hash, slot_place,
};
use nunatak_stateless::oracle::View;
use nunatak_stateless::party::Party;

/// The exchanges E on plan 1, which all plays use, on both sides.
pub const E: usize = 3;
/// The reply that holds step 6.
pub const SIX: usize = E + 4;
/// The reply that holds step 7.
pub const SEVEN: usize = E + 5;
/// More replies than a session has.
pub const ALL: usize = E + 8;

/// Why no reply comes: the reason of a refusal, or none where two copies of a party differ.
pub type Stop = Option<Abort>;

/// Whoever answers in a role.
pub trait Seat {
    /// The reply to a request on the approved M'. early holds the replies that other roles have given in this round.
    fn answer(
        &mut self,
        request: &Request,
        approved: &[u8],
        early: &[Option<Reply>; 3],
    ) -> Result<Reply, Stop>;
}

impl Seat for Party {
    fn answer(&mut self, request: &Request, approved: &[u8], _: &[Option<Reply>; 3]) -> Result<Reply, Stop> {
        let (ctx, message) = approved[2..].split_at(approved[1] as usize);
        Ok(Reply::decode(&Party::answer(self, &request.encode(&[7; 32]), ctx, message)?)?)
    }
}

/// An honest party whose caller computes each reply twice, on two copies that hold their own decoded keys, and sends
/// it only if both agree. The crate has no such step.
pub struct Twice(pub Party, pub Party);

impl Seat for Twice {
    fn answer(
        &mut self,
        request: &Request,
        approved: &[u8],
        early: &[Option<Reply>; 3],
    ) -> Result<Reply, Stop> {
        let one = Seat::answer(&mut self.0, request, approved, early);
        let two = Seat::answer(&mut self.1, request, approved, early);
        if one == two { one } else { Err(None) }
    }
}

/// A role that no party is asked to fill. The coordinator leaves its slots empty.
pub struct Empty;

impl Seat for Empty {
    fn answer(&mut self, _: &Request, _: &[u8], _: &[Option<Reply>; 3]) -> Result<Reply, Stop> {
        Ok(Reply::default())
    }
}

/// What the coordinator saw of one session.
pub struct Played {
    /// The replies, by number and place.
    pub replies: Vec<[Option<Reply>; 3]>,
    /// The view under which each reply is encrypted.
    pub views: Vec<View>,
    /// The deliveries to each place.
    pub deliveries: [Vec<Delivery>; 3],
    /// The refusal that ended the session: the number of the reply, the place and the reason.
    pub refused: Option<(usize, usize, Stop)>,
}

impl Played {
    /// The facts that a place reported, each with its cookie.
    pub fn cookies(&self, place: usize) -> Vec<Given> {
        let reports = self.replies.iter().filter_map(|r| r[place].as_ref()).flat_map(|r| &r.report);
        reports.map(|r| Given { fact: r.fact.clone(), proof: Proof::Cookie(r.cookie) }).collect()
    }

    /// The signature, if a reply holds one.
    pub fn signature(&self) -> Option<Vec<u8>> {
        self.replies.iter().flatten().flatten().find_map(|r| r.signature.clone())
    }

    /// The ciphertext of a reply from one place to another.
    pub fn sent(&self, reply: usize, from: usize, to: usize) -> Option<&Vec<u8>> {
        self.replies.get(reply)?[from].as_ref()?.out[to].as_ref()
    }

    /// How the session ended, in words.
    pub fn end(&self) -> String {
        let name = |place: usize| ["D", "E1", "E2"][place];
        match self.refused {
            Some((r, m, Some(reason))) => format!("{} refuses reply {r} ({reason:?})", name(m)),
            Some((r, m, None)) => format!("the copies of {} differ on reply {r}", name(m)),
            None => "no refusal".into(),
        }
    }
}

/// The roundings among some facts.
pub fn roundings(given: &[Given]) -> Vec<(u32, Vec<u8>)> {
    let of = |g: &Given| if let Fact::Rounding(nu, g) = &g.fact { Some((*nu, g.clone())) } else { None };
    given.iter().filter_map(of).collect()
}

/// A session on plan 1.
pub fn session(kind: Kind, roles: [usize; 3], approved: &[u8], items: &[(u32, u32)]) -> Session {
    Session { kind, plan: 1, roles, message: approved.to_vec(), items: items.to_vec() }
}

/// A fault at the machine in one place, armed while it computes one reply.
#[derive(Clone, Copy)]
pub struct Strike {
    /// The place.
    pub place: usize,
    /// The number of the reply.
    pub reply: usize,
    /// The value for fault::arm.
    pub value: u64,
}

/// In the value of a fault, the mark that it strikes at each pass through its place while it is armed, and not once.
pub const LASTING: u64 = 1 << 63;

/// Runs a session for at most most replies. The place last is asked last in each round, and the session ends with
/// its part or at the first refusal.
pub fn play(
    (kd, mu): (&View, &[u8; 64]),
    seats: [&mut dyn Seat; 3],
    last: usize,
    session: &Session,
    given: [Vec<Given>; 3],
    strike: Option<Strike>,
    most: usize,
) -> Played {
    let mut view = session.first_view(kd, mu);
    let mut requests = given.map(|g| Some(Request::Start(session.clone(), g)));
    let mut seen = Played { replies: vec![], views: vec![], deliveries: Default::default(), refused: None };
    for r in 0..most {
        let mut replies: [Option<Reply>; 3] = Default::default();
        seen.views.push(view);
        for m in (0..3).filter(|&m| m != last).chain([last]) {
            let Some(request) = &requests[m] else { continue };
            let hit = strike.filter(|s| (s.place, s.reply) == (m, r));
            hit.inspect(|s| fault::arm(s.value));
            let answer = seats[m].answer(request, &session.message, &replies);
            hit.inspect(|_| fault::arm(0));
            match answer {
                Ok(reply) => replies[m] = Some(reply),
                Err(reason) => {
                    seen.refused = Some((r, m, reason));
                    seen.replies.push(replies);
                    return seen;
                }
            }
        }
        let out = |from: usize, to: usize| replies[from].as_ref().and_then(|x| x.out[to].clone());
        let mut slots: Slots = [None; 6];
        for (from, to) in [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] {
            slots[slot_place(from, to)] = out(from, to).map(|m| slot_hash(kd, &m));
        }
        view = next_view(&view, &slots);
        for m in 0..3 {
            requests[m] = replies[m].as_ref().filter(|x| !x.done).map(|_| {
                let d = Delivery { inbox: [out(0, m), out(1, m), out(2, m)], slots };
                seen.deliveries[m].push(d.clone());
                Request::Next(view, d)
            });
        }
        seen.replies.push(replies);
        if requests[last].is_none() {
            break;
        }
    }
    seen
}
