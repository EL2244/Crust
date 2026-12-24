//! The pool in the bound form: one draw, and then each request in two halves. The party first sends its gates on the
//! node of the request, and it runs the step of the plain form only on the gates of all others.
use super::{Awaited, Own, STRING};
use crate::keys::{Key, blank};
use crate::pool::{Pool, Request};
use crate::wire::Digest;
use moulin_mpc::channel::{Channel, Round, Wiped};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use moulin_mpc::error::{Abort, check, due};
use moulin_mpc::session::{Next, Session};
use moulin_mpc::wire::{common_to, len, private_to};
use zeroize::Zeroizing;

/// Bytes of the length at the head of a request.
pub const CUT: usize = 4;

/// What a signer holds once its pool is ready. It cannot be copied and serves one signer.
pub struct Ready {
    pub(crate) plain: Box<crate::pool::Ready>,
    pub(crate) own: Box<Own>,
    /// The last node of the pool.
    pub(crate) trunk: Digest,
}

/// What a party does on the gates.
pub enum Step {
    /// It sends this message and awaits the next request.
    Send(Vec<u8>),
    /// The pool is ready.
    Done(Ready),
}

/// What the party awaits.
enum Turn {
    /// All strings.
    Strings,
    /// The gates on the first node.
    Start(Awaited),
    /// The request after this node, with the lengths of its common and its private part.
    Request(Digest, [usize; 2]),
    /// The gates on the node of a request, whose two parts wait.
    Gates(Awaited, Zeroizing<Vec<u8>>),
    /// Nothing.
    Over,
}

/// The message of a round, and the lengths of the two parts of its reply.
fn send(channel: &mut Channel, round: Round) -> Result<(Vec<u8>, [usize; 2]), Abort> {
    let common = len(&common_to(&round.fields, &channel.parties, channel.place));
    let private = len(&private_to(&round.fields, &channel.parties, channel.place));
    Ok((due(channel.send(round))?, [common, private]))
}

/// One party in the session of a pool.
pub struct Party<E>(Held<E>);

/// The state has padding and unset parts, which take old bytes of the stack along, so its block is wiped.
type Held<E> = Wiped<State<E>>;

struct State<E> {
    request: Request,
    task: Vec<u8>,
    place: usize,
    string: Vec<u8>,
    own: Option<Box<Own>>,
    round: u32,
    turn: Turn,
    session: Option<Wiped<Pool<E>>>,
}

impl<E: Engine> Party<E> {
    /// A signer's start on the coordinator's task, which must be the task of the request that the caller approved,
    /// with a digest of its build and platform, a count and 64 bytes. Digest and bytes are not all zero. It gives the party's string.
    pub fn open(
        key: &Key,
        request: &Request,
        task: &[u8],
        build: &[u8; 32],
        count: u64,
        fresh: &[u8; 64],
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(1 << 13, {
            check(Abort::Task, super::gated(key.form))?;
            let place = request.admits(key, task)?;
            check(Abort::Task, *build != [0; 32])?;
            check(Abort::Draw, !blank(fresh))?;
            let (own, string) = Own::draw(key, build, task, count, fresh);
            let (request, task, turn) = (request.clone(), task.to_vec(), Turn::Strings);
            let own = Some(Box::new(own));
            let state =
                State { request, task, place, string: string.clone(), own, round: 0, turn, session: None };
            Ok((Party(Held::new(state)), string))
        })
    }

    /// The first half of a round. Request: all strings, and later the length of the common part (4), the digests of
    /// all private parts, the common part and the own private part. Reply: the gates on its node. A refusal changes
    /// nothing.
    pub fn take(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        self.0.take(msg)
    }

    /// The second half of the first round, under the key of the start. Request: the sum of the gates toward the party.
    /// Reply: the first message of the plain form. False gates, another key or a missing string change nothing.
    pub fn start(&mut self, crs: &Crs, key: &Key, gates: &[u8]) -> Result<Vec<u8>, Abort> {
        self.0.start(crs, key, gates)
    }

    /// The second half of a later round. False gates or a missing string change nothing, and any later failure ends
    /// the session.
    pub fn pass(&mut self, crs: &Crs, gates: &[u8]) -> Result<Step, Abort> {
        self.0.pass(crs, gates)
    }
}

impl<E: Engine> State<E> {
    fn take(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(1 << 13, {
            let (own, s) = (due(self.own.as_ref())?, self.request.setting());
            let (members, place) = (s.set.len(), self.place);
            match &self.turn {
                Turn::Strings => {
                    check(Abort::Form, msg.len() == STRING * members)?;
                    check(Abort::OwnEntry, msg[STRING * place..STRING * (place + 1)] == self.string[..])?;
                    let (gates, awaited) = own.gates(&super::first(&s.group, &self.task, msg));
                    self.turn = Turn::Start(awaited);
                    Ok(gates)
                }
                Turn::Request(before, [cut, rest]) => {
                    let front = CUT + 64 * members;
                    check(Abort::Form, msg.len() == front + cut + rest)?;
                    check(Abort::Form, msg[..CUT] == (*cut as u32).to_le_bytes())?;
                    let (parts, common, private) =
                        (&msg[CUT..front], &msg[front..front + cut], &msg[front + cut..]);
                    let listed = &parts[64 * place..64 * (place + 1)];
                    check(Abort::OwnEntry, *listed == super::part(s.set[place], private))?;
                    check(Abort::OwnEntry, due(self.session.as_ref())?.lists_own(common))?;
                    let (gates, awaited) = own.gates(&super::next(before, self.round, common, parts));
                    self.turn = Turn::Gates(awaited, Zeroizing::new(msg[front..].to_vec()));
                    Ok(gates)
                }
                _ => Err(Abort::OutOfTurn),
            }
        })
    }

    fn start(&mut self, crs: &Crs, key: &Key, gates: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(1 << 18, {
            let own = due(self.own.as_ref())?;
            let Turn::Start(awaited) = &self.turn else { return Err(Abort::OutOfTurn) };
            check(Abort::Task, own.of(key) && self.request.held(crs))?;
            check(Abort::Echo, awaited.met(gates))?;
            let (node, mut coins) = (awaited.node, Zeroizing::new([0u8; 64]));
            own.coins(&node, &[], &mut coins);
            self.turn = Turn::Over;
            let own = self.own.take();
            let (session, first) = Pool::begin(crs, key, &self.request, &self.task, 0, &coins)?;
            let mut session = Wiped::new(session);
            let (message, lengths) = send(session.channel(), first)?;
            (self.session, self.own) = (Some(session), own);
            (self.turn, self.round) = (Turn::Request(node, lengths), 1);
            Ok(message)
        })
    }

    fn pass(&mut self, crs: &Crs, gates: &[u8]) -> Result<Step, Abort> {
        ct::wiped!(1 << 18, {
            let Turn::Gates(awaited, _) = &self.turn else { return Err(Abort::OutOfTurn) };
            check(Abort::Task, self.request.held(crs))?;
            check(Abort::Echo, awaited.met(gates))?;
            let Turn::Gates(awaited, pending) = core::mem::replace(&mut self.turn, Turn::Over) else {
                return Err(Abort::OutOfTurn);
            };
            let (mut session, own) = (due(self.session.take())?, due(self.own.take())?);
            let landed = session.channel().receive(&pending)?;
            match session.step(crs, landed)? {
                Next::Round(round) => {
                    let (message, lengths) = send(session.channel(), round)?;
                    (self.session, self.own) = (Some(session), Some(own));
                    (self.turn, self.round) = (Turn::Request(awaited.node, lengths), self.round + 1);
                    Ok(Step::Send(message))
                }
                Next::Done => {
                    Ok(Step::Done(Ready { plain: session.party_result()?, own, trunk: awaited.node }))
                }
                _ => Err(Abort::OutOfTurn),
            }
        })
    }
}

#[cfg(feature = "lab")]
pub use lab::dealt;

/// For tests alone: a pool on coins from a dealer.
#[cfg(feature = "lab")]
mod lab {
    use super::*;
    use crate::bound::coordinator::Public;
    use crate::keys::Group;
    use glaze_proof::Fp;

    impl Ready {
        /// The pool of the plain form inside.
        pub fn plain(&self) -> &crate::pool::Ready {
            &self.plain
        }
    }

    /// A ready pool with no engine, as in the plain form. The seed also gives each party's draw and the last node.
    pub fn dealt(
        group: &Group,
        keys: &[Key],
        blocks: usize,
        seed: &[u8; 32],
        change: &dyn Fn(&mut [Fp]),
    ) -> Result<(Vec<Ready>, Public), Abort> {
        let (ready, plain) = crate::pool::dealt(group, keys, blocks, seed, change)?;
        let trunk = crate::wire::digest("glaze-joined/test-trunk", &[seed]);
        let own = |key| Box::new(Own::draw(key, &[0; 32], &[], 0, seed).0);
        let ready = ready.into_iter().zip(keys).map(|(plain, key)| Ready { plain, own: own(key), trunk });
        Ok((ready.collect(), Public { plain, trunk }))
    }
}
