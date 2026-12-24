//! Tables from an ideal log, and members that cheat in a session, for tests and benchmarks.

use crate::{
    Prepared,
    board::{Entry, Parties, Session},
    posts, service,
    streams::Name,
};
use bytes::Bytes;
use varve::{
    Done, Identity, Member, Plan, Setup, Step, Voter, count, ext, hash, log,
    session::{phase_seed, process_seed},
    wire::{DIGEST, Digest},
};

fn draw(seed: u64, purpose: u8, j: u16) -> [u8; 32] {
    hash::bytes(hash::start(b"simplex-prepared/mock", &seed.to_be_bytes()).with(&[purpose, j as u8]))
}

/// The table that n honest parties make without those in `late`, all secrets, and the join list.
pub fn table(n: u16, plan: Plan, late: &[u16], seed: u64) -> (Prepared, Vec<Identity>, Vec<u8>) {
    let (identities, listings): (Vec<_>, Vec<_>) =
        (1..=n).map(|j| service::identity(&draw(seed, 0, j))).unzip();
    let setup = service::setup(plan, &[0; DIGEST], 0, &listings).expect("a valid plan");
    let (done, joins) = joined(&setup, &identities, late, seed);
    (Prepared { setup: setup.into(), table: done.table }, identities, joins)
}

/// The voter of party j on a table with this join list.
pub fn voter(prepared: &Prepared, joins: &[u8], j: u16, me: &Identity) -> Option<Voter> {
    Voter::on(&prepared.setup, me, j, &prepared.table.head, &prepared.table.capsules, joins)
}

/// One session on an ideal log.
pub fn session(setup: &Setup, identities: &[Identity], late: &[u16], seed: u64) -> Done {
    joined(setup, identities, late, seed).0
}

/// The same, with the join list.
pub fn joined(setup: &Setup, identities: &[Identity], late: &[u16], seed: u64) -> (Done, Vec<u8>) {
    let on_time = (1..).zip(identities).filter(|(j, _)| !late.contains(j));
    let mut members: Vec<_> = on_time
        .map(|(j, me)| (j, Member::at(setup, me, j, &draw(seed, 1, j)).expect("a listed member")))
        .collect();
    let mut replies = Vec::new();
    while members[0].1.posted().0 != Some(Step::Show) {
        let mut next = vec![Vec::new(); setup.n];
        for (j, member) in &mut members {
            let at = usize::from(*j) - 1;
            next[at] = member.round(setup, &identities[at], &log::deliver(&replies, *j)).expect("a post");
            ct::open_slice(&next[at]);
        }
        replies = next;
    }
    let (j, mut member) = members.swap_remove(0);
    let joins = member.joins().expect("a join list").to_vec();
    (member.finish(setup, &log::deliver(&replies, j)).expect("a table"), joins)
}

/// What a member does with a post.
pub enum Act {
    Keeps,
    /// It signs the changed post.
    Changes,
    /// It spoils the signature.
    Breaks,
    Drops,
}

/// A way to cheat. All calls do nothing by default.
pub trait Cheat: Send + Sync {
    /// The member may change the body and the parts of its post of this step.
    fn post(&self, _step: u8, _body: &mut Vec<u8>, _parts: &mut [Vec<u8>]) -> Act {
        Act::Keeps
    }

    /// The member looks at its fresh bytes for this session, before each post.
    fn drew(&self, _sid: &Digest, _fresh: &[u8; 32]) {}

    /// The node proposes no block.
    fn mute(&self) -> bool {
        false
    }

    /// The voter announces no block.
    fn hoards(&self) -> bool {
        false
    }

    /// The leader leaves out the entries that fail here.
    fn includes(&self, _entry: &Entry) -> bool {
        true
    }

    /// The member may change a receipt or a show, which then leaves at once, or drop it.
    fn claims(&self, _session: &Session, _entry: &mut Entry) -> Act {
        Act::Keeps
    }

    /// The member may serve other bytes for a stream, or none.
    fn serves(&self, _name: Name, bytes: Bytes) -> Option<Bytes> {
        Some(bytes)
    }

    /// The node looks at a request.
    fn asked(&self) {}

    /// The member keeps its signature on a root of this step to itself.
    fn keeps(&self, _step: u8) -> bool {
        false
    }

    /// The member takes no step after a post of this step.
    fn stalls(&self, _step: u8) -> bool {
        false
    }

    /// The member may name other digests than those of its parts. It is given its last head's digest.
    fn names(&self, _step: u8, _named: &mut [Digest], _last: &Digest) {}

    /// The readers to whom the member does not serve its own pieces of this kind and step.
    fn hides(&self, _kind: u8, _step: u8) -> Parties {
        0
    }
}

pub(crate) fn serve(cheat: Option<&dyn Cheat>, name: Name, bytes: Bytes) -> Option<Bytes> {
    match cheat {
        Some(cheat) => cheat.serves(name, bytes),
        None => Some(bytes),
    }
}

pub(crate) fn claim(
    cheat: Option<&dyn Cheat>,
    session: &Session,
    mut entry: Entry,
    waits: &mut bool,
) -> Option<Entry> {
    match cheat.map(|cheat| cheat.claims(session, &mut entry)) {
        Some(Act::Drops) => return None,
        Some(Act::Changes | Act::Breaks) => *waits = false,
        _ => {}
    }
    Some(entry)
}

pub(crate) fn alter(
    cheat: Option<&dyn Cheat>,
    (setup, identity, j, fresh, last): (&Setup, &Identity, u16, &[u8; 32], &mut Digest),
    context: Digest,
    mut reply: Vec<u8>,
) -> Option<Vec<u8>> {
    let Some(cheat) = cheat else { return Some(reply) };
    cheat.drew(&setup.sid, fresh);
    let (signed, parts) = posts::split(&reply)?;
    let step = signed[4];
    let mut body = posts::body(&signed)?[DIGEST * parts.len()..].to_vec();
    let mut parts: Vec<Vec<u8>> = parts.iter().map(|part| part.to_vec()).collect();
    let act = cheat.post(step, &mut body, &mut parts);
    let true_names: Vec<Digest> = parts.iter().map(|part| log::part_digest(part)).collect();
    let mut names = true_names.clone();
    cheat.names(step, &mut names, last);
    match act {
        Act::Drops => return None,
        Act::Breaks => reply[signed.len() - 100] ^= 1,
        Act::Keeps if names == true_names => {}
        Act::Keeps | Act::Changes => {
            let seed = process_seed(identity, j, fresh, &setup.sid);
            let table = step <= Step::Show as u8;
            let phase = count::signer(&if table { seed } else { phase_seed(&seed, j, &setup.sid) })?.0;
            let lasting = [Step::Join as u8, Step::Show as u8, varve_keys::Step::Show as u8].contains(&step);
            let key = if lasting { identity.signing_key() } else { &phase };
            let head = [&[step, names.len() as u8][..], &names.concat(), &body].concat();
            let id = hash::post(&context, j as u8, &head);
            let signature = ext::sign(key, b"varve-seed/post", &id, &[0; 32])?;
            let sized = |bytes: &Vec<u8>| [&(bytes.len() as u32).to_le_bytes()[..], bytes].concat();
            reply = [&head, &signature].into_iter().chain(&parts).flat_map(sized).collect();
        }
    }
    *last = posts::digest(&posts::split(&reply)?.0);
    Some(reply)
}
