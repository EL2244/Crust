// circuit-domain hashes, tree and ideal signature slot
pub fn h_pl(ak: &D, uw: &D) -> D { h("pl", &[ak, uw]) } pub fn h_plf(x: &D) -> D { h("plf", &[x]) }
pub fn kr(l: &[D; 16]) -> D { let mut v = l.to_vec(); let mut i = 0u8; while v.len() > 1 { v = v.chunks(2).map(|c| h("pn", &[&[i], &c[0], &c[1]])).collect(); i += 1; } v[0] }
pub fn h_pol(t: u8, kr: &D) -> D { h("pol", &[&[t], kr]) } pub fn h_ow(nk: &D, pol: &D) -> D { h("ow", &[nk, pol]) } pub fn h_pk(ow: &D, bl: &D) -> D { h("pk", &[ow, bl]) }
pub fn h_cm(v: u64, rho: &D, rcm: &D, pk: &D) -> D { h("cm", &[&le(v), rho, rcm, pk]) }
pub fn h_leaf(cm: &D, w: [u64; 4]) -> D { h("leaf", &[cm, &le(w[0]), &le(w[1]), &le(w[2]), &le(w[3])]) }
pub fn h_nf(nk: &D, rcm: &D, lam: &D, bl: &D) -> D { h("nf", &[nk, rcm, lam, bl]) }
pub fn h_msg(sh: &D, sc: [u64; 2]) -> D { h("msg", &[sh, &le(sc[0]), &le(sc[1])]) }
pub fn h_lk(salt: &D, w: [u64; 4], pol: &D) -> D { h("lk", &[salt, &le(w[0]), &le(w[1]), &le(w[2]), &le(w[3]), pol]) }
pub type Path = Vec<D>; pub type Sig = D;
pub fn xkeygen(sk: &D) -> D { keygen(sk) }
pub fn tree(l: &[D], _ends: &[usize], mut pos: usize) -> (D, Path) { let mut v = l.to_vec(); let (mut e, mut p) = (h("empty", &[]), vec![]); for _ in 0..13 { if v.len() % 2 == 1 || v.is_empty() { v.push(e); } if v.len() == 1 { v.push(e); }
  p.push(*v.get(pos ^ 1).unwrap_or(&e)); pos /= 2; v = v.chunks(2).map(|c| *blake3::keyed_hash(&c[0], &c[1]).as_bytes()).collect(); e = *blake3::keyed_hash(&e, &e).as_bytes(); } (v[0], p) }
pub fn climb(x: &D, mut pos: usize, p: &Path) -> D { let mut x = *x; for s in p { x = if pos & 1 == 0 { *blake3::keyed_hash(&x, s).as_bytes() } else { *blake3::keyed_hash(s, &x).as_bytes() }; pos /= 2; } x }
pub fn keygen(sk: &D) -> D { let ak = h("ak", &[sk]); SIG.with_borrow_mut(|s| s.insert(ak, *sk)); ak }
pub fn sigid(s: &Sig) -> D { *s }
pub fn sign(sk: &D, m: &D) -> Sig { h("sig", &[sk, m]) }
pub fn vf(ak: &D, m: &D, s: &Sig) -> bool { SIG.with_borrow(|g| g.get(ak).map_or(false, |sk| sign(sk, m) == *s)) }
