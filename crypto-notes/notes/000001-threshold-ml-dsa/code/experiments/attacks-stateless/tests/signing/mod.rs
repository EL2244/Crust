//! What the plays on signing share: one dealt key, a corrupt party 1 that runs the coordinator, and its sessions.
#![allow(dead_code)]
#[path = "../../../../nunatak-stateless/tests/common/mod.rs"]
pub mod common;
use attacks_stateless::algebra::{divide, forges, minus, polys};
use attacks_stateless::cheater::Cheater;
use attacks_stateless::session::{ALL, Played, Seat, Strike, play, roundings, session};
use common::{Approves, Verdict, World};
use harness::seed::Seeds;
use mldsa::ring::{add, from_signed, sub};
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::{Coordinator, Status};
use nunatak_stateless::keys::{Dealt, Keys};
use nunatak_stateless::link::{Given, Kind, formatted};
use nunatak_stateless::oracle::{Key, View};
use nunatak_stateless::params::G;
use nunatak_stateless::party::Party;
use nunatak_stateless::pieces::{Masks, Nonce, index};
use nunatak_stateless::sign;

/// The corrupt party.
pub const J: usize = 1;

/// A key, the stored keys of the corrupt party, and a message that the honest parties approve.
pub struct Game {
    pub w: World,
    pub j: Keys,
    pub m: Vec<u8>,
}

impl Game {
    pub fn new() -> Game {
        let w = World::generate(Seeds::Fixed("attacks-stateless/signing"));
        let j = Keys::decode(&w.stored[J]).expect("stored keys");
        Game { w, j, m: formatted(b"", b"message").expect("a form") }
    }

    /// The game on the first message of a list on which these attempts have these verdicts, so that short lists serve.
    pub fn with(wanted: &[(u32, u32, Verdict)]) -> Game {
        let mut game = Game::new();
        game.m = formatted(b"", &game.w.message_with("message", wanted)).expect("a form");
        game
    }

    /// Turns to message number i.
    pub fn turn(&mut self, i: usize) {
        self.m = formatted(b"", format!("message {i}").as_bytes()).expect("a form");
    }

    pub fn mu(&self) -> [u8; 64] {
        sign::mu(&self.j.tr(), &self.m)
    }

    /// An honest party, loaded from its store.
    pub fn party(&self, i: usize) -> Party {
        Party::decode(&self.w.stored[i]).expect("stored keys")
    }

    /// A session of the cheater beside an honest evaluator, which is given these facts, and an honest dealer.
    pub fn beside(
        &self,
        cheater: &mut Cheater,
        honest: &mut dyn Seat,
        roles: [usize; 3],
        (kind, items): (Kind, &[(u32, u32)]),
        given: &[Given],
        strike: Option<Strike>,
    ) -> Played {
        let (s, mut dealer, ids) =
            (session(kind, roles, &self.m, items), self.party(roles[0]), (&self.w.kd, &self.mu()));
        if roles[1] == J {
            play(ids, [&mut dealer, cheater, honest], 1, &s, [vec![], vec![], given.to_vec()], strike, ALL)
        } else {
            play(ids, [&mut dealer, honest, cheater], 2, &s, [vec![], given.to_vec(), vec![]], strike, ALL)
        }
    }

    /// A session for nonces, and the facts that the honest evaluator reports in it.
    pub fn round(
        &self,
        honest: &mut dyn Seat,
        roles: [usize; 3],
        nonces: u32,
        strike: Option<Strike>,
    ) -> (Played, Vec<Given>) {
        let items: Vec<(u32, u32)> = (0..nonces).map(|nu| (nu, 0)).collect();
        let mut cheater = Cheater::new(&self.j, &[]);
        let seen = self.beside(&mut cheater, honest, roles, (Kind::Nonces, &items), &[], strike);
        let facts = seen.cookies(if roles[1] == J { 2 } else { 1 });
        (seen, facts)
    }

    /// A session for attempts in which the cheater follows the protocol on the roundings among the facts.
    pub fn attempt(
        &self,
        honest: &mut dyn Seat,
        roles: [usize; 3],
        items: &[(u32, u32)],
        facts: &[Given],
        strike: Option<Strike>,
    ) -> (Played, Cheater<'_>) {
        let mut cheater = Cheater::new(&self.j, &roundings(facts));
        let seen = self.beside(&mut cheater, honest, roles, (Kind::Attempts, items), facts, strike);
        (seen, cheater)
    }

    /// A session of three honest parties.
    pub fn calm(
        &self,
        roles: [usize; 3],
        (kind, items): (Kind, &[(u32, u32)]),
        given: [Vec<Given>; 3],
        strike: Option<Strike>,
    ) -> Played {
        let [mut d, mut e1, mut e2] = roles.map(|i| self.party(i));
        let s = session(kind, roles, &self.m, items);
        play((&self.w.kd, &self.mu()), [&mut d, &mut e1, &mut e2], 1, &s, given, strike, ALL)
    }
}

/// The first attempts of the first nonces.
pub fn list(nonces: u32, attempts: u32) -> Vec<(u32, u32)> {
    (0..nonces).flat_map(|nu| (0..attempts).map(move |a| (nu, a))).collect()
}

/// A number below n from a fixed seed.
pub fn dice(label: &str, i: u64, n: usize) -> usize {
    (u64::from_le_bytes(harness::seed::fixed(label, i)) % n as u64) as usize
}

/// s1 from all four seeds and one signature: the seeds give the nonce y of each attempt, and z - y = c s1.
pub fn from_seeds(pk: &[u8], kd: &View, seeds: &[Key; 4], m: &[u8], sig: &[u8]) -> bool {
    let (mu, set) = (sign::mu(&mldsa::hash::tr(pk), m), mldsa::Set::MlDsa65);
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(mldsa::encode::sig_decode(set, sig, &mut z, &mut h));
    let c = mldsa::sample::challenge(set, &sig[..48]);
    list(8, 32).into_iter().any(|(nu, a)| {
        let pieces = seeds.map(|k| (Nonce::expand(&k, kd, &mu, nu), Masks::expand(&k, kd, &mu, nu, a)));
        let y = |i: usize| {
            let g = (pieces.iter().map(|p| index(p.0.x(i), 17)).sum::<u32>() + 1) >> 17 & 7;
            let all = pieces.iter().fold(0, |s, p| add(s, sub(p.0.y[i], from_signed(p.1.mask[i]))));
            sub(all, (2 * g + 1) * G)
        };
        let y = polys(&(0..1280).map(y).collect::<Vec<u32>>());
        let gap: Vec<_> = z.iter().zip(&y).map(|(z, y)| minus(z, y)).collect();
        divide(&gap, &c).is_some_and(|s1| forges(pk, &s1))
    })
}

/// A stock key pair from a fixed seed.
pub fn stock(i: u64) -> (Vec<u8>, Vec<u8>) {
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &harness::seed::fixed("stock", i), &mut pk, &mut sk));
    (pk, sk)
}

/// The four parties of a dealing.
pub fn parties(dealt: &Dealt) -> Vec<Party> {
    dealt.iter().map(|s| Party::decode(s).expect("stored keys")).collect()
}

/// A reply or a refusal.
pub type Answer = Result<Vec<u8>, Abort>;

/// Runs an honest coordinator to its end. Each answer passes through change, which takes the party and the request.
pub fn drive(
    parties: &mut [Party],
    c: &mut Coordinator,
    m: &[u8],
    mut change: impl FnMut(usize, &[u8], Answer) -> Answer,
) -> Option<Vec<u8>> {
    while *c.status() == Status::Going {
        for (p, request) in c.requests() {
            let answer = change(p, &request, parties[p].answer_on(&request, m));
            c.take(p, &request, answer);
        }
    }
    if let Status::Signed(sig) = c.status() { Some(sig.clone()) } else { None }
}

/// The answers as they are, but for one silent party, whose timer runs out.
pub fn silent(party: usize) -> impl FnMut(usize, &[u8], Answer) -> Answer {
    move |p, _, answer| if p == party { Err(Abort::Link) } else { answer }
}
