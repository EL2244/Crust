//! Fix, Call toss and Open, which take the place of Prove and Weigh in the tossed form.
use super::steps::Taken;
use super::*;
use crate::relation::Short;
use crate::relation::tossed::{self as proof, Fixed as FirstPart, Positions};
use glaze_joined::tossed::{OPENING, call_secret, half, node};

/// The path of a leaf, which is wiped when it is dropped. The translation to Lean reads it as Vec.
#[cfg(not(lean))]
type Path = Zeroizing<Vec<u8>>;
#[cfg(lean)]
type Path = Vec<u8>;

/// What Fix keeps until Open.
pub(super) struct Held {
    called: Called,
    part: FirstPart,
    secret: Zeroizing<[u8; 32]>,
    path: Path,
}

/// What Call toss keeps: the view, all strings and the sums of the differences.
pub(super) struct Seen {
    view: View,
    strings: Vec<u8>,
    sums: Vec<moulin_core::field::Fp>,
}

/// What Open keeps: all strings, all replies to Call toss, and the positions by place.
pub(super) struct Opened {
    strings: Vec<u8>,
    sent: Vec<u8>,
    positions: Vec<Positions>,
}

impl Signer {
    /// Fix. Request: that of Prove. Reply: the share of the link (22), the string m (48) and the shares of the
    /// differences.
    pub fn fix(&mut self, loaded: &Loaded, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            check(Abort::Task, self.key.form.tossed())?;
            match &mut self.pool {
                Some(p) => p.fix(&self.group, &self.key, msg, fresh),
                None => Err(Abort::State),
            }
        })
    }

    /// Call toss. Request: the head, all shares of the link, all strings and the sums of the differences. Reply: the
    /// call secret (32) and the half (48).
    pub fn call(&mut self, loaded: &Loaded, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            match &mut self.pool {
                Some(p) => p.call(msg),
                None => Err(Abort::State),
            }
        })
    }

    /// Open. Request: the head and the reply of each member to Call toss. Reply: the messages of Check, the path of the
    /// leaf and both parts of the proof.
    pub fn open(&mut self, loaded: &Loaded, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            match &mut self.pool {
                Some(p) => p.open(loaded, msg),
                None => Err(Abort::State),
            }
        })
    }
}

/// For tests: after Fix, another string than the first part gives.
#[cfg(feature = "lab")]
impl Signer {
    /// Turns a bit of the own string of a block.
    pub fn bend_string(&mut self, b: usize) {
        if let Some(Block::Fixed(held)) = self.pool.as_mut().map(|p| &mut p.state[b]) {
            held.part.string[0] ^= 1;
        }
    }
}

/// The call secrets in the replies of t members to Call toss, and whether each reply opens its node.
fn opened(run: &Run, b: usize, t: usize, replies: &[u8]) -> (Vec<u8>, bool) {
    let (mut secrets, mut opens) = (Vec::with_capacity(32 * t), true);
    for l in 0..t {
        let sent = &replies[OPENING * l..OPENING * (l + 1)];
        let context = toss::context(run.sid(), run.request.set[l], b as u32);
        opens &= node(&context, &sent[32..], &sent[..32])[..SHORT] == *run.entry_of(&run.listed.list, l, b);
        secrets.extend_from_slice(&sent[..32]);
    }
    (secrets, opens)
}

/// The positions of each member, or None if a draw runs out.
fn positions(sid: &Digest, b: usize, view: &Digest, secrets: &[u8], set: &[usize]) -> Option<Vec<Positions>> {
    let mut out = Vec::with_capacity(set.len());
    for l in 0..set.len() {
        out.push(proof::positions(sid, b, view, secrets, set[l])?);
    }
    Some(out)
}

impl Pool {
    fn first_part(&self, g: &Group, key: &Key, b: usize, mut t: Taken) -> Result<(Held, Vec<u8>), Abort> {
        let called = self.called(g, b, &mut t)?;
        let st = self.statement(g, b, &called, self.run.place, called.link).ok_or(Abort::State)?;
        let (drawn, listed) = (&t.committed.drawn[called.attempt], &self.run.listed);
        let (block, pre, path) = self.witness(key, b, &st, drawn, called.attempt);
        #[cfg(not(lean))]
        let path = Path::new(path);
        let gamma = proof::coefficients(&listed.early, &st.context);
        let part = proof::fix(&st, &block, &listed.caps[b], &gamma, &pre, drawn.radius, &t.seed);
        let part = part.map_err(|_| Abort::Nobody)?;
        let mut out = wire::put_fps(&called.link);
        out.extend_from_slice(&part.string[..SHORT]);
        out.extend_from_slice(&self.differences(&called)?);
        Ok((Held { called, part, secret: call_secret(&st.context, &block.seed), path }, out))
    }

    /// For tests: Fix on a statement that the caller has changed.
    #[cfg(feature = "lab")]
    pub(super) fn fix_on(
        &mut self,
        key: &Key,
        b: usize,
        called: Called,
        st: &Statement,
        drawn: &Drawn,
        seed: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let (block, pre, path) = self.witness(key, b, st, drawn, called.attempt);
        let gamma = proof::coefficients(&self.run.listed.early, &st.context);
        let part = proof::fix(st, &block, &self.run.listed.caps[b], &gamma, &pre, drawn.radius, seed);
        let (part, secret) = (part.expect("a first part"), call_secret(&st.context, &block.seed));
        let out = [&wire::put_fps(&called.link), &part.string[..SHORT], &self.differences(&called)?].concat();
        self.state[b] = Block::Fixed(Wiped::new(Held { called, part, secret, path: Path::from(path) }));
        Ok(out)
    }

    fn fix(&mut self, g: &Group, key: &Key, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        let (b, taken) = self.take(g, key, msg, fresh)?;
        let made = self.first_part(g, key, b, taken);
        self.wipe(b);
        let (held, out) = made?;
        self.state[b] = Block::Fixed(Wiped::new(held));
        Ok(out)
    }

    fn call(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (b, t) = (self.block(msg)?, self.run.request.set.len());
        check(Abort::State, matches!(self.state[b], Block::Fixed(_)))?;
        let Block::Fixed(held) = core::mem::replace(&mut self.state[b], Block::Spent) else {
            return Err(Abort::State);
        };
        let (links_end, end) = (HEAD + t * LINK, HEAD + t * (LINK + SHORT));
        check(Abort::Form, msg.len() == end + self.sums_bytes())?;
        let (links, sums) = self.read_sums(&held.called, &msg[HEAD..links_end], &msg[end..])?;
        let at = links_end + SHORT * self.run.place;
        check(Abort::State, msg[at..at + SHORT] == held.part.string[..SHORT])?;
        let strings = msg[links_end..end].to_vec();
        let digest = strings::second_view(&held.called.first, &msg[HEAD..links_end], &strings, &msg[end..]);
        let mut out = Vec::with_capacity(OPENING);
        out.extend_from_slice(&held.secret[..]);
        out.extend_from_slice(&self.run.listed.halves[SHORT * b..SHORT * (b + 1)]);
        ct::open_slice(&out);
        self.state[b] = Block::Tossed(held, Wiped::new(Seen { view: View { digest, links }, strings, sums }));
        Ok(out)
    }

    fn open(&mut self, loaded: &Loaded, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (b, t) = (self.block(msg)?, self.run.request.set.len());
        check(Abort::State, matches!(self.state[b], Block::Tossed(..)))?;
        let Block::Tossed(held, seen) = core::mem::replace(&mut self.state[b], Block::Spent) else {
            return Err(Abort::State);
        };
        check(Abort::Form, msg.len() == HEAD + t * OPENING)?;
        let (run, (secrets, opens)) = (&self.run, opened(&self.run, b, t, &msg[HEAD..]));
        check(Abort::Opening, opens)?;
        let Seen { view, strings, sums } = unboxed!(seen);
        let positions =
            positions(run.sid(), b, &view.digest, &secrets, &run.request.set).ok_or(Abort::Nobody)?;
        let (vw, place) = (strings::tossed_lanes(run.sid(), b, &view.digest, &secrets), run.place);
        let Held { called, part, path, .. } = unboxed!(held);
        let (checking, mut out) = self.weighed(loaded, b, &called, &view.links, &sums, &vw)?;
        out.extend_from_slice(&path);
        out.extend_from_slice(&part.open(&positions[place]));
        ct::open_slice(&out);
        let opened = Opened { strings, sent: msg[HEAD..].to_vec(), positions };
        let weighed = Weighed { called, view, tossed: Some(opened) };
        self.state[b] = Block::Weighed(Wiped::new(weighed), Wiped::new(checking));
        Ok(out)
    }

    /// Whether the proof of the member at place l holds at its positions, fits its string and leads to its half.
    pub(super) fn fits(
        &self,
        b: usize,
        public: &Statement,
        opened: &Opened,
        l: usize,
        k: usize,
        path: &[Short],
        bytes: &[u8],
    ) -> bool {
        let listed = &self.run.listed;
        let root = strings::shorts(self.run.entry_of(&listed.roots, l, b))[0];
        let gamma = proof::coefficients(&listed.early, &public.context);
        let Some((got, string)) = proof::verify(public, &root, &gamma, &opened.positions[l], bytes) else {
            return false;
        };
        let over = strings::climb(&public.context, &got.leaf, k, path);
        string[..SHORT] == opened.strings[SHORT * l..SHORT * (l + 1)]
            && half(&public.context, &got.block, &over)[..SHORT]
                == opened.sent[OPENING * l + 32..OPENING * (l + 1)]
    }
}
