//! Honest witnesses for the new relations.
use crate::relations::*;
use ledger::bundle::Plan;
use ledger::chain::Anchor;
use ledger::keys::Policy;
use ledger::net::Net;
use ledger::witness::{self as wt, join_bits, Book};
use ledger::{W, Z};

pub fn kid(a: &Anchor, k: &wt::Kid) -> Kid {
    let path = k.lift.as_ref().map_or(Default::default(), |p| p[..].try_into().unwrap());
    let (lift, free) = (k.lift.is_some(), k.anchor == Z);
    Kid { anchor: a.word, epoch: a.e, roots: [a.rt, a.hist, a.span], word: k.y, low: k.anchor, lift, free, path }
}
pub fn pick(book: &Book, root: W, word: W) -> Option<Pick> {
    let p = book.picks(root, PICK)(&word)?;
    Some(Pick { word, up: std::array::from_fn(|i| p.get(i).map_or(Default::default(), |s| (s.1, s.0, s.2))), stop: p.len() })
}
/// The shifted key with digest `kd`, whose link opens to `lk`, at seat `p` if it is not a dummy.
pub fn seat(net: &Net, policy: &Policy, p: Option<usize>, lk: W, kd: W) -> Seat {
    match p {
        Some(p) => Seat { on: true, other: policy.seats[p].0, lk, kd, path: policy.path(net, p).try_into().unwrap() },
        None => Seat { lk, kd, ..Default::default() },
    }
}
/// Group `j` of a plan, whose fact is joined to `word`.
pub fn group(net: &Net, plan: &Plan, j: usize, word: W) -> Group {
    let c = plan.groups.len();
    let (g, b) = (&plan.groups[j], &plan.groups[(j + c - 1) % c]);
    Group {
        word,
        select: true,
        join: false,
        head: j == 0,
        j: j as u64,
        zeta: g.zeta,
        beta: std::array::from_fn(|i| g.pos[i].beta),
        rest: g.link.rest(net),
        prev: plan.head.cells[(j + c - 1) % c],
        prev_zeta: b.zeta,
        prev_beta: b.pos[0].beta,
        prev_ak: std::array::from_fn(|i| b.pos[i + 1].ak),
        prev_rest: b.link.rest(net),
    }
}
/// Pads to 16 groups, and sets the bits so that the join of 16 is the full join of the words given.
pub fn pad(mut g: Vec<Group>) -> Vec<Group> {
    let bits = join_bits(GROUPS, g.len());
    g.resize(GROUPS, Group::default());
    g.iter_mut().zip(bits).for_each(|(g, b)| g.join = b);
    g
}
/// The linking step for the groups of a plan from `from` on, whose facts are joined to `words`.
pub fn link(net: &Net, policy: &Policy, seats: Vec<Seat>, plan: &Plan, from: usize, words: &[W], kid: Kid, pick: Pick) -> Link {
    let groups = pad(words.iter().enumerate().map(|(i, w)| group(net, plan, from + i, *w)).collect());
    let hi = plan.groups.len() as u64;
    Link { kid, pick, t: policy.t, root: policy.root(net), hv: policy.hv, lo: 0, hi, seats, groups }
}
/// A linking step that attaches nothing, and outputs the word that it picks. The keys are those of any link proof.
pub fn idle(keys: &[(W, W)], kid: Kid, pick: Pick) -> Link {
    let seats = keys.iter().map(|k| Seat { lk: k.0, kd: k.1, ..Default::default() }).collect();
    let groups = pad(vec![Group { word: pick.word, ..Default::default() }]);
    Link { kid, pick, t: 1, seats, groups, ..Default::default() }
}
