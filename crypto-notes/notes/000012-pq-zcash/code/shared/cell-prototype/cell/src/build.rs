//! From openings and signatures to witnesses (the relation side of proving).
use crate::{objects::*, relation::*, signature::*, tx::*}; use base::*;
/// One action's openings. inp.path is under root(h) (empty for a zero note); out.rho is ignored (it is nf).
#[derive(Clone, Default)] pub struct Plan { pub policy: Policy, pub inp: Spend, pub out: Note }
/// A signature on sc.msg(sh) under ak.
#[derive(Clone)] pub struct Approval { pub sc: Scope, pub ak: Dg, pub sig: Sig }
/// Rows for actions a0.., which must be whole scopes: a run = equal policy inside a scope; its first t actions carry the t lowest-index approvals.
pub fn acts(sg: &Sigs, sh: &Dg, a0: usize, pl: &[Plan], scopes: &[Scope], ap: &[Approval]) -> Option<Vec<Act>> { let (fa, fs) = sg.filler(); let (mut o, mut q): (Vec<Act>, Vec<(usize, &Approval)>) = (vec![], vec![]);
    for (k, p) in pl.iter().enumerate() { let a = (a0 + k) as u16; let sc = scopes.iter().find(|s| s.lo <= a && a <= s.hi)?; let sw = a == sc.lo || k == 0 || pl[k - 1].policy != p.policy;
        if sw { if !q.is_empty() { return None; } q = ap.iter().filter(|x| x.sc == *sc).filter_map(|x| Some((p.policy.index(&x.ak)?, x))).collect(); q.sort_by_key(|x| x.0); q.dedup_by_key(|x| x.0); if q.len() < p.policy.t as usize { return None; } q.truncate(p.policy.t as usize); q.reverse(); }
        let row = match q.pop() { Some((i, x)) => Row { act: 1, idx: i as u64, path: p.policy.path(i), ak: x.ak, uw: p.policy.keys[i].1, msg: sc.msg(sh), sig: x.sig.clone(), raw: None }, None => Row { ak: fa, sig: fs.clone(), ..Default::default() } };
        o.push(Act { inp: p.inp.clone(), out: p.out, sc: sc.words(), sw: sw as u64, row, hook: Z }); } q.is_empty().then_some(o) }
/// Witnesses for cells i0.. from the incoming state (Link::first(pub) at 0, else Link::closed(u, salt) from the neighbour). salt(i, state) salts link i.
/// Writes the links into tx (h8 and s are the caller's) and returns the last state.
pub fn cells(p: &Params, tx: &mut Tx, c: &Ctx, sh: &Dg, public: i64, i0: usize, mut lin: Link, acts: &[Act], salt: &mut dyn FnMut(usize, &Link) -> Dg) -> (Vec<Wit>, Link) { tx.links.resize(tx.m() - 1, Z); let mut o = vec![];
    for (k, a) in acts.chunks(2).enumerate() { let i = i0 + k; let mut w = Wit { x: tx.stmt(p.alg, c, sh, public, i), lin, a: [a[0].clone(), a[1].clone()], ..Default::default() }; lin = state_out(p, &w);
        if i + 1 < tx.m() { lin.salt = salt(i, &lin); (w.salt_out, tx.links[i]) = (lin.salt, lin.hash()); w.x.lk[1] = tx.links[i]; } o.push(w); } (o, lin) }
/// nf and cm of the cells from the openings
pub fn core(alg: u64, pl: &[Plan]) -> Vec<([Dg; 2], [Dg; 2])> { pl.chunks(2).map(|c| { let nf = [c[0].inp.nf(alg), c[1].inp.nf(alg)]; (nf, [0, 1].map(|j| Note { rho: nf[j], ..c[j].out }.cm())) }).collect() }
