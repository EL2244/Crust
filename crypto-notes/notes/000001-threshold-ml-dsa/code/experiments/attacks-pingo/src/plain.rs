//! Pools of the plain form on the engine, with a recording. A copy is a new process on the old bytes and the recorded
//! requests, and a repeat is a new process on the old bytes of some calls.
use harness::seed::Seeds;
use pingo::coordinator::{After, Coordinator, Session};
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::key::Key;
use pingo::params::{FOLD, SIZES};
use pingo::session::{Approval, Pool};
use pingo::{tree, wire};
use std::sync::Arc;

/// All messages of a pool up to Ready, which the coordinator has seen. Lists follow places.
pub struct Tape {
    /// The sizes of the pool.
    pub layout: Layout,
    /// The request of Name.
    pub request: Vec<u8>,
    /// The replies to Name.
    pub names: Vec<Vec<u8>>,
    /// Their list.
    pub list: Vec<u8>,
    /// The messages of each round of the engine.
    pub sent: Vec<Vec<Vec<u8>>>,
    /// The replies of the engine, but the last.
    pub replies: Vec<Vec<u8>>,
    /// The replies to Verdict.
    pub verdict: Vec<Vec<u8>>,
    /// The messages of Roots.
    pub roots: Vec<Vec<u8>>,
    /// The requests of Toss.
    pub lists: Vec<Vec<u8>>,
    /// The points of the toss.
    pub points: Vec<Vec<u8>>,
    /// The coefficients of the toss.
    pub toss: Vec<u8>,
}

/// An honest pool up to Ready. The signer at place p takes seeds.get("name", p, name) and seeds.get("roots", p, roots).
pub fn whole(
    keys: &[Arc<Key>],
    layout: Layout,
    seeds: Seeds,
    [name, roots]: [u64; 2],
) -> (Coordinator, Vec<Pool>, Tape) {
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), layout).unwrap();
    let named = |k: &Arc<Key>| Pool::name(k.clone(), &request, layout, &seeds.get("name", k.place(), name));
    let (mut pools, names): (Vec<_>, Vec<_>) = keys.iter().map(|k| named(k).unwrap()).unzip();
    let list = c.named(&names).unwrap();
    let mut now: Vec<_> = pools.iter_mut().map(|x| x.start(&list).unwrap()).collect();
    let (mut sent, mut replies) = (Vec::new(), Vec::new());
    let verdict = loop {
        sent.push(now.clone());
        match c.coins(&now).unwrap() {
            After::Coins(m) => {
                now = pools.iter_mut().map(|x| x.coins(&m).unwrap()).collect();
                replies.push(m);
            }
            After::Roots(m) => break m,
        }
    };
    let each = |(p, x): (usize, &mut Pool)| x.roots(&verdict[p], &seeds.get("roots", p, roots)).unwrap();
    let roots: Vec<_> = pools.iter_mut().enumerate().map(each).collect();
    let lists = c.rooted(&roots).unwrap();
    let points: Vec<_> = pools.iter_mut().zip(&lists).map(|(x, m)| x.toss(m).unwrap()).collect();
    let toss = c.tossed(&points).unwrap();
    pools.iter_mut().for_each(|x| x.ready(&toss).unwrap());
    (c, pools, Tape { layout, request, names, list, sent, replies, verdict, roots, lists, points, toss })
}

impl Tape {
    /// One signer alone, on these bytes of Name and the recorded replies, up to Roots on these bytes. It gives the
    /// message of Roots, or None if the signer refuses.
    pub fn rooted(&self, key: &Arc<Key>, name: &[u8; 64], roots: &[u8; 32]) -> Option<(Pool, Vec<u8>)> {
        let mut x = Pool::name(key.clone(), &self.request, self.layout, name).ok()?.0;
        x.start(&self.list).ok()?;
        for m in &self.replies {
            x.coins(m).ok()?;
        }
        let sent = x.roots(&self.verdict[key.place()], roots).ok()?;
        Some((x, sent))
    }

    /// The same up to Ready, on the recorded list and toss.
    pub fn ready(&self, key: &Arc<Key>, name: &[u8; 64], roots: &[u8; 32]) -> Option<Pool> {
        let mut x = self.rooted(key, name, roots)?.0;
        x.toss(&self.lists[key.place()]).ok()?;
        x.ready(&self.toss).ok()?;
        Some(x)
    }
}

/// The approval of the holder of a key for a message with the empty context.
pub fn approval(key: &Key, message: &[u8]) -> Approval {
    let (did, kid, set) = (key.group().did, key.group().kid, key.set().to_vec());
    Approval { did, kid, party: set[key.place()], set, ctx: Vec::new(), message: message.to_vec() }
}

/// The masked entries and the folding of a proof.
pub fn read_proof(key: &Key, layout: Layout, proof: &[u8]) -> (Vec<i128>, Vec<Fe>) {
    let (extra, mut r) = (key.group().d.extra, wire::Reader::new(proof));
    r.take(32 + 64 * tree::depth(layout.attempts)).unwrap();
    let masked = wire::unpack_masked(r.take(wire::masked_len(&SIZES, extra)).unwrap(), &SIZES, extra);
    (masked.unwrap(), (0..FOLD).map(|_| r.field().unwrap()).collect())
}

/// The score of attempt k in a reply to Score.
pub fn score(reply: &[u8], k: usize) -> u16 {
    u16::from_le_bytes([reply[2 * k], reply[2 * k + 1]])
}

/// A request of Prove on attempt k for the signer in one slot, with scores for the other slots that the coordinator
/// makes up so that the sum lies in the window.
pub fn made_up(
    c: &Coordinator,
    s: &mut Session,
    b: usize,
    slot: usize,
    own: &[u8],
    k: usize,
) -> Option<Vec<u8>> {
    let active = c.actives(b).len();
    (0..8192u16).step_by(512).find_map(|v| {
        let mut listed = vec![vec![0; own.len()]; active];
        listed[slot] = own.to_vec();
        listed[(slot + 1) % active][2 * k..2 * k + 2].copy_from_slice(&v.to_le_bytes());
        c.scored_from(s, &listed, k).unwrap().filter(|call| call.0 == k).map(|call| call.1)
    })
}
