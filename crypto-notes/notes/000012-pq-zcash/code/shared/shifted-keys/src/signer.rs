//! The one-message key (schemes 1 and 2) and the twice-shifted key (scheme 3): keys, shifts, links, trials, verifier.
use crate::{keccak::*, ring::*, words::*};
use std::array::from_fn;
pub type V7 = [Poly; 7];
pub type V8 = [Poly; 8];
pub type B64 = [u8; 64];
pub const KEY: usize = 2560;
pub const SIG: usize = 4672;
pub const ROW: usize = KEY + SIG;
pub const EXPORT: usize = 5952;
pub const U: i32 = 392960;
pub const OMEGA: usize = 120;
pub const TRIALS: usize = 9362;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Scheme {
    Tower = 1,
    Debt = 2,
    Twice = 3,
}
pub struct Params {
    pub scheme: Scheme,
    pub chain: Chain,
    pub rho: Word,
    pub pid: Word,
    pub a: Box<[V7; 8]>,
    pub g: i32,
    pub beta: i32,
    pub r: (i32, i32),
    pub e: (i32, i32),
    pub z: i32,
}
impl Params {
    pub fn new(scheme: Scheme, chain: Chain) -> Params {
        let rho = shake256(&[b"shifted-keys/matrix 87"]).take();
        let (g, beta, r, e, z) =
            if scheme == Scheme::Twice { (3 << 17, 240, (-4094, 4093), (-4094, 4093), 523657) } else { (1 << 18, 120, (-4096, 4095), (-4095, 4096), 507783) };
        let n: Vec<u8> = [g, beta, -r.0, r.1, -e.0, e.1, z, U, OMEGA as i32].iter().flat_map(|x| x.to_le_bytes()).collect();
        let pid = f("pid", &[&[scheme as u8], &rho, &n, &chain.net.to_le_bytes(), &chain.id]).take();
        Params { scheme, chain, rho, pid, a: expand_a(&rho), g, beta, r, e, z }
    }
    fn twice(&self) -> bool {
        self.scheme == Scheme::Twice
    }
    /// The matrix in coefficients, centered.
    pub fn matrix(&self) -> Box<[V7; 8]> {
        Box::new(from_fn(|k| from_fn(|j| intt(&self.a[k][j]))))
    }
    pub fn f(&self, x1: &V7, x2: &V8) -> V8 {
        zip(&mv(&self.a, &nttv(x1)), x2, |a, b| md(a + b))
    }
    /// The digest of a shifted key.
    pub fn kd(&self, n: u8, key: &[u8]) -> Word {
        if self.scheme != Scheme::Tower {
            return Chain { net: self.chain.net, id: self.pid }.h(tag::KD, &[key]);
        }
        key.chunks(128).enumerate().fold(self.pid, |s, (i, b)| shake128(&[&s, b, &[16, n, i as u8, 0, 0, 0, 0]]).take())
    }
    /// The digest that is signed; bw only in scheme 3.
    pub fn mu(&self, kd: &Word, phi: &Word, n: u8, bw: Option<&Word>) -> B64 {
        assert!(bw.is_some() == self.twice());
        match bw {
            None => shake256(&[kd, &self.pid, phi, &(n as u64 + (1 << 16)).to_le_bytes()]).take(),
            Some(w) => shake256(&[kd, &self.pid, phi, w, &(n as u64 + (1 << 17)).to_le_bytes()[..7]]).take(),
        }
    }
}

pub fn account_seed(device: &Word, label: &Word) -> Word {
    f("account", &[device, label]).take()
}
pub fn signer_seed(account: &Word) -> Word {
    f("signer", &[account]).take()
}
pub fn upgrade_word(account: &Word) -> Word {
    f("upgrade", &[account]).take()
}
fn short(seed: &[u8]) -> (V7, V8) {
    (from_fn(|j| expand_s(seed, j)), from_fn(|j| expand_s(seed, 7 + j)))
}

pub struct Secret {
    pub s1: V7,
    pub s2: V8,
    pub k0: B64,
    pub kappa0: B64,
}
#[derive(Clone, PartialEq)]
pub struct Export {
    pub t: V8,
    pub kappa0: B64,
}
impl Secret {
    pub fn new(p: &Params, seed: &Word) -> Secret {
        let mut x = f("key", &[seed, &p.pid]);
        let (s1, s2) = short(&x.take::<64>());
        Secret { s1, s2, k0: x.take(), kappa0: x.take() }
    }
    pub fn export(&self, p: &Params) -> Export {
        Export { t: p.f(&self.s1, &self.s2), kappa0: self.kappa0 }
    }
}
impl Export {
    pub fn bytes(&self) -> Vec<u8> {
        [&pack(&self.t, 23, |x| x)[..], &self.kappa0].concat()
    }
    pub fn parse(b: &[u8]) -> Option<Export> {
        if b.len() != EXPORT {
            return None;
        }
        let t = unpack(&b[..5888], 23, |x| x);
        within(&t, 0, Q - 1).then(|| Export { t, kappa0: b[5888..].try_into().unwrap() })
    }
    pub fn h(&self) -> V8 {
        map(&self.t, |t| (t + 1023) >> 11)
    }
    pub fn t_lo(&self) -> V8 {
        map(&self.t, |t| t - ((t + 1023) >> 11 << 11))
    }
    pub fn salt(&self, p: &Params) -> B64 {
        if p.scheme == Scheme::Debt {
            f("debt-salt", &[&self.kappa0, &pack(&self.t, 23, |x| x)]).take()
        } else {
            f("salt", &[&self.kappa0, &pack(&self.t_lo(), 11, |x| x + 1023)]).take()
        }
    }
    /// The key word, which a seat holds.
    pub fn lk(&self, p: &Params) -> Word {
        lk(p, &self.salt(p), &self.h())
    }
}
pub fn lk(p: &Params, salt: &B64, h: &V8) -> Word {
    p.chain.h(tag::LK, &[salt, &planes(h, 12)])
}

/// The draw of scheme 3. seats: the number of rows, then each row's seat (255 for a dummy or no row).
#[derive(Clone, PartialEq, Debug)]
pub struct Draw {
    pub theta: B64,
    pub zeta: B64,
    pub seats: [u8; 4],
}
impl Draw {
    pub fn word(&self, n: u8, build: &Word, phi: &Word) -> Word {
        f("word", &[&self.zeta, &self.seats, &[n], build, phi]).take()
    }
    pub fn dummy_seed(&self, n: u8) -> Word {
        f("dummy", &[&self.zeta, &self.seats, &[n]]).take()
    }
}
pub fn bw(p: &Params, words: &[Word]) -> Word {
    f("words", &[&p.pid, &words.concat()]).take()
}
pub fn sr1(p: &Params, theta: &B64, kappa0: &B64, build: &Word, phi: &Word, n: u8) -> B64 {
    f("sr1", &[theta, &p.pid, kappa0, build, phi, &[n]]).take()
}
pub fn sr2(kappa0: &B64, theta: &B64, build: &Word, m: &Word) -> B64 {
    f("sr2", &[kappa0, theta, build, m]).take()
}
pub fn sr3(p: &Params, d: &Draw, kappa0: &B64, n: u8) -> B64 {
    f("sr3", &[&d.theta, &d.seats, &p.pid, kappa0, &[n]]).take()
}
/// The words (xi, tau, f) of a debt.
pub fn debt_words(p: &Params, sr: &B64, a: u16, m: &Word, iota: &Word) -> (Word, Word, Word) {
    let xi = f("xi", &[sr, &a.to_le_bytes()]).take();
    let tau = p.chain.h(tag::COV, &[&xi, m]);
    (xi, tau, p.chain.h(tag::TX, &[&tau, iota]))
}
pub fn debt(p: &Params, f: &Word, kd: &Word) -> Word {
    p.chain.h(tag::DEBT, &[f, kd])
}

/// One try that passed. The narrow shift is zero in schemes 1 and 2.
#[derive(Clone)]
pub struct Shift {
    pub sr: B64,
    pub a: u16,
    pub n: u8,
    pub salt: B64,
    pub a1: V7,
    pub a2: V8,
    pub r: V7,
    pub t1: V8,
    pub e: V8,
    pub key: Vec<u8>,
    pub kd: Word,
}
fn narrow(p: &Params, ex: &Export, sr: &B64) -> (V7, V8, V8) {
    if !p.twice() {
        return ([ZP; 7], [ZP; 8], ex.t);
    }
    let (a1, a2) = short(&f("narrow", &[sr]).take::<64>());
    let t = zip(&ex.t, &p.f(&a1, &a2), |a, b| md(a + b));
    (a1, a2, t)
}
fn wide(p: &Params, sr: &B64, a: u16) -> Option<V7> {
    let mut x = f("shift", &[sr, &a.to_le_bytes()]);
    if !p.twice() {
        return Some(unpack(&x.take::<2912>(), 13, |v| v - 4096));
    }
    let mut r = [ZP; 7];
    for c in &mut r {
        let b = x.take::<429>();
        let mut it = (0..264).map(|i| bits(&b, 13, i)).filter(|&v| v < 8188);
        for v in c {
            *v = it.next()? - 4094
        }
    }
    Some(r)
}
fn attempt(p: &Params, nw: &(V7, V8, V8), sr: &B64, n: u8, a: u16) -> Option<Shift> {
    let r = wide(p, sr, a)?;
    let v = p.f(&r, &nw.2);
    let (t1, e) = (map(&v, |x| p2r(x).0), map(&v, |x| p2r(x).1));
    if !within(&t1, 1, 1022) || !within(&e, p.e.0, p.e.1) {
        return None;
    }
    let key = planes(&t1, 10);
    Some(Shift { sr: *sr, a, n, salt: f("mask-salt", &[sr, &a.to_le_bytes()]).take(), a1: nw.0, a2: nw.1, r, t1, e, kd: p.kd(n, &key), key })
}
/// The device's side: the try that the request names.
pub fn shift_at(p: &Params, ex: &Export, sr: &B64, n: u8, a: u16) -> Option<Shift> {
    attempt(p, &narrow(p, ex, sr), sr, n, a)
}
/// The host's side: the first try that passes.
pub fn first_shift(p: &Params, ex: &Export, sr: &B64, n: u8) -> Shift {
    let w = narrow(p, ex, sr);
    (0..=u16::MAX).find_map(|a| attempt(p, &w, sr, n, a)).unwrap()
}

/// The witness of the link equation, with the opening of the key word.
#[derive(Clone)]
pub struct Link {
    pub salt: B64,
    pub h: V8,
    pub t1: V8,
    pub r: V7,
    pub e: V8,
}
impl Link {
    pub fn new(p: &Params, ex: &Export, s: &Shift) -> Link {
        Link { salt: ex.salt(p), h: ex.h(), t1: s.t1, r: zip(&s.r, &s.a1, |a, b| a + b), e: zip(&zip(&s.e, &ex.t_lo(), |a, b| a - b), &s.a2, |a, b| a - b) }
    }
    pub fn ranges(&self) -> bool {
        within(&self.r, -4096, 4095) && within(&self.e, -5120, 5119) && within(&self.h, 0, 4095) && within(&self.t1, 0, 1023)
    }
    pub fn equation(&self, p: &Params) -> bool {
        p.f(&self.r, &map(&self.h, |h| h << 11)) == zip(&self.t1, &self.e, |t, e| md((t << 13) + e))
    }
    pub fn holds(&self, p: &Params) -> bool {
        self.ranges() && self.equation(p)
    }
    pub fn lk(&self, p: &Params) -> Word {
        lk(p, &self.salt, &self.h)
    }
    pub fn key(&self) -> Vec<u8> {
        planes(&self.t1, 10)
    }
}

/// Departures from the signer, for tests only.
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Quirk {
    /// Another correct program: it maps the same stream to the mask 1 - y.
    pub mirror: bool,
    /// A fault adds 1 to the first coefficient of this polynomial of the mask, in this trial.
    pub mask: Option<(usize, usize)>,
    /// A fault makes this trial fail.
    pub skip: Option<usize>,
    /// The final test is left out.
    pub no_final: bool,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Refusal {
    Malformed = 1,
    Build = 2,
    Key = 3,
    Final = 4,
    Trials = 5,
    Fault = 6,
}
fn mask(p: &Params, x: &mut Streams, j: usize) -> Poly {
    let b: [u8; 680] = x.get(j, 680)[..680].try_into().unwrap();
    if !p.twice() {
        return from_fn(|i| ((1 << 19) - bits(&b, 20, i) + 1) >> 1);
    }
    let mut d = (576..).map(|i| x.get(j, i + 1)[i]).filter(|&v| v < 243).flat_map(|v| [v % 3, v / 3 % 3, v / 9 % 3, v / 27 % 3, v / 81]);
    from_fn(|i| p.g - bits(&b, 18, i) - ((d.next().unwrap() as i32) << 18))
}
fn encode(ct: &B64, z: &V7, hint: &V8) -> Vec<u8> {
    let (mut y, mut n) = ([0u8; OMEGA + 8], 0);
    for k in 0..8 {
        for i in 0..256 {
            if hint[k][i] == 1 && n < OMEGA {
                y[n] = i as u8;
                n += 1
            }
        }
        y[OMEGA + k] = n as u8
    }
    [&ct[..], &pack(z, 20, |x| (1 << 19) - x), &y].concat()
}
/// Signs mu under the shifted key. Returns the signature and the number of trials.
pub fn sign(p: &Params, k: &Secret, s: &Shift, build: &Word, mu: &B64, q: Quirk) -> Result<(Vec<u8>, usize), Refusal> {
    let rho = shake256(&[&f("coin", &[&k.k0, build, &s.salt]).take::<64>(), mu]).take();
    let (x1, x2) = (nttv(&zip(&k.s1, &s.a1, |a, b| a + b)), nttv(&zip(&k.s2, &s.a2, |a, b| a + b)));
    'trial: for j in 0..TRIALS {
        let mut st = Streams::new(&rho, 7 * j);
        let mut y: V7 = from_fn(|i| mask(p, &mut st, i));
        if q.mirror {
            y = map(&y, |v| 1 - v)
        }
        if let Some((t, i)) = q.mask {
            if t == j {
                y[i][0] += 1
            }
        }
        let w = mv(&p.a, &nttv(&y));
        let w1 = map(&w, |v| dec(v).0);
        let ct = shake256(&[mu, &pack(&w1, 4, |x| x)]).take();
        let Some(c) = ball(&ct) else { continue };
        let c = ntt(&c);
        let (mut z, mut v) = (y, w);
        for i in 0..7 {
            let d = mul(&c, &x1[i]);
            for t in 0..256 {
                z[i][t] += d[t]
            }
            if inf(&z[i..i + 1]) >= p.g - p.beta {
                continue 'trial;
            }
        }
        for i in 0..8 {
            let d = mul(&c, &x2[i]);
            v[i] = from_fn(|t| dec(v[i][t] - d[t]).1);
            if inf(&v[i..i + 1]) >= G2 - p.beta {
                continue 'trial;
            }
        }
        if q.skip == Some(j) {
            continue;
        }
        let z = zip(&z, &sc(&c, &nttv(&s.r)), |a, b| a + b);
        let u = zip(&v, &sc(&c, &nttv(&s.e)), |a, b| a + b);
        let hint = zip(&w1, &u, |w, u| (dec(2 * G2 * w + u).0 != w) as i32);
        let pass = within(&z, -p.z, p.z) && within(&u, 1 - U, U) && hint.iter().flatten().sum::<i32>() <= OMEGA as i32;
        return if pass || q.no_final { Ok((encode(&ct, &z, &hint), j + 1)) } else { Err(Refusal::Final) };
    }
    Err(Refusal::Trials)
}

/// A witness of the signature relation: A z - c 2^13 t1 = 2 gamma2 w1 + u.
#[derive(Clone)]
pub struct RowWitness {
    pub t1: V8,
    pub z: V7,
    pub u: V8,
    pub w1: V8,
    pub c: Poly,
    pub ct: B64,
}
/// The verifier's checks, which tests can switch off one at a time.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Check {
    T1,
    Order,
    Padding,
    Z,
    U,
    Hash,
}
pub fn verify(p: &Params, key: &[u8], mu: &B64, sig: &[u8]) -> Option<RowWitness> {
    verify_without(p, key, mu, sig, None)
}
pub fn verify_without(p: &Params, key: &[u8], mu: &B64, sig: &[u8], off: Option<Check>) -> Option<RowWitness> {
    let need = |c: Check, b: bool| (b || off == Some(c)).then_some(());
    if key.len() != KEY || sig.len() != SIG {
        return None;
    }
    let t1: V8 = unplanes(key);
    need(Check::T1, within(&t1, 1, 1022))?;
    let (ct, y): (B64, _) = (sig[..64].try_into().unwrap(), &sig[64 + 4480..]);
    let (mut hint, mut n) = ([ZP; 8], 0);
    for k in 0..8 {
        let end = y[OMEGA + k] as usize;
        if end < n || end > OMEGA {
            return None;
        }
        for i in n..end {
            need(Check::Order, i == n || y[i - 1] < y[i])?;
            hint[k][y[i] as usize] = 1
        }
        n = end;
    }
    need(Check::Padding, y[n..OMEGA].iter().all(|&b| b == 0))?;
    let z: V7 = unpack(&sig[64..64 + 4480], 20, |x| (1 << 19) - x);
    need(Check::Z, within(&z, -p.z, p.z))?;
    let c = ball(&ct)?;
    let (zh, ch) = (nttv(&z), ntt(&c.map(|c| -8192 * c)));
    let v: V8 = from_fn(|k| {
        let mut a = [ch; 8];
        a[..7].copy_from_slice(&p.a[k]);
        let mut x = [ntt(&t1[k]); 8];
        x[..7].copy_from_slice(&zh);
        dot(&a, &x)
    });
    let w1 = zip(&hint, &v, use_hint);
    let u = zip(&v, &w1, |v, w| cen(v - 2 * G2 * w));
    need(Check::U, within(&u, 1 - U, U))?;
    need(Check::Hash, shake256(&[mu, &pack(&w1, 4, |x| x)]).take() == ct)?;
    Some(RowWitness { t1, z, u, w1, c, ct })
}
