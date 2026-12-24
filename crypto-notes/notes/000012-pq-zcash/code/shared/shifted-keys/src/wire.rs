//! Requests, replies and rows: the signer's interface once the device has rebuilt its message and taken the approval.
use crate::{signer::*, words::*};

#[derive(Clone, PartialEq, Debug)]
pub enum Request {
    Tower { build: Word, theta: B64, a: u16, n: u8, kd: Word, phi: Word },
    Debt { build: Word, theta: B64, a: u16, kd: Word, m: Word, iota: Word },
    Twice { build: Word, draw: Draw, a: u16, n: u8, kd: Word, phi: Word, words: Vec<Word> },
}
struct Rd<'a>(&'a [u8]);
impl Rd<'_> {
    fn a<const N: usize>(&mut self) -> [u8; N] {
        let (x, y) = self.0.split_at(N);
        self.0 = y;
        x.try_into().unwrap()
    }
}
impl Request {
    pub fn bytes(&self) -> Vec<u8> {
        match self {
            Request::Tower { build, theta, a, n, kd, phi } => [&[1][..], build, theta, &a.to_le_bytes(), &[*n], kd, phi].concat(),
            Request::Debt { build, theta, a, kd, m, iota } => [&[2][..], build, theta, &a.to_le_bytes(), kd, m, iota].concat(),
            Request::Twice { build, draw: d, a, n, kd, phi, words } => {
                [&[3][..], build, &d.theta, &d.zeta, &d.seats, &a.to_le_bytes(), &[*n], kd, phi, &words.concat()].concat()
            }
        }
    }
    pub fn parse(b: &[u8]) -> Option<Request> {
        let mut r = Rd(b.get(1..)?);
        match (b[0], b.len()) {
            (1, 164) => Some(Request::Tower { build: r.a(), theta: r.a(), a: u16::from_le_bytes(r.a()), n: r.a::<1>()[0], kd: r.a(), phi: r.a() }),
            (2, 195) => Some(Request::Debt { build: r.a(), theta: r.a(), a: u16::from_le_bytes(r.a()), kd: r.a(), m: r.a(), iota: r.a() }),
            (3, 296 | 328) => {
                let m = (b.len() - 232) / 32;
                let q = Request::Twice {
                    build: r.a(),
                    draw: Draw { theta: r.a(), zeta: r.a(), seats: r.a() },
                    a: u16::from_le_bytes(r.a()),
                    n: r.a::<1>()[0],
                    kd: r.a(),
                    phi: r.a(),
                    words: (0..m).map(|_| r.a()).collect(),
                };
                (b[161] as usize == m && (b[167] as usize) < m).then_some(q)
            }
            _ => None,
        }
    }
    pub fn build(&self) -> &Word {
        match self {
            Request::Tower { build, .. } | Request::Debt { build, .. } | Request::Twice { build, .. } => build,
        }
    }
    fn scheme(&self) -> Scheme {
        match self {
            Request::Tower { .. } => Scheme::Tower,
            Request::Debt { .. } => Scheme::Debt,
            _ => Scheme::Twice,
        }
    }
    fn sr(&self, p: &Params, ex: &Export) -> B64 {
        match self {
            Request::Tower { build, theta, n, phi, .. } => sr1(p, theta, &ex.kappa0, build, phi, *n),
            Request::Debt { build, theta, m, .. } => sr2(&ex.kappa0, theta, build, m),
            Request::Twice { draw, n, .. } => sr3(p, draw, &ex.kappa0, *n),
        }
    }
    fn row(&self) -> u8 {
        match self {
            Request::Tower { n, .. } | Request::Twice { n, .. } => *n,
            _ => 0,
        }
    }
    fn named(&mut self) -> (&mut u16, &mut Word) {
        match self {
            Request::Tower { a, kd, .. } | Request::Debt { a, kd, .. } | Request::Twice { a, kd, .. } => (a, kd),
        }
    }
    /// The host's draw: finds the first try that passes, and writes it and kd into the request.
    pub fn draw(mut self, p: &Params, ex: &Export) -> (Request, Shift) {
        let s = first_shift(p, ex, &self.sr(p, ex), self.row());
        let (a, kd) = self.named();
        *a = s.a;
        *kd = s.kd;
        (self, s)
    }
    /// The shift that a request names, if that try passes and has the named digest.
    pub fn shift(&self, p: &Params, ex: &Export) -> Option<Shift> {
        let mut q = self.clone();
        let (a, kd) = q.named();
        shift_at(p, ex, &self.sr(p, ex), self.row(), *a).filter(|s| s.kd == *kd)
    }
    /// The digest to sign, and what the reply carries before the signature.
    pub fn mu(&self, p: &Params, s: &Shift) -> (B64, Vec<u8>) {
        match self {
            Request::Tower { n, phi, .. } => (p.mu(&s.kd, phi, *n, None), vec![]),
            Request::Debt { m, iota, .. } => {
                let (_, tau, f) = debt_words(p, &s.sr, s.a, m, iota);
                (p.mu(&s.kd, &f, 0, None), tau.to_vec())
            }
            Request::Twice { n, phi, words, .. } => (p.mu(&s.kd, phi, *n, Some(&bw(p, words))), vec![]),
        }
    }
}

/// A signer: a function of its seed, its build and the request. With two passes it signs twice and compares; a fault strikes the first pass.
#[derive(Clone)]
pub struct Signer {
    pub seed: Word,
    pub build: Word,
    pub passes: u8,
    pub quirk: Quirk,
}
impl Signer {
    pub fn new(seed: Word, build: Word) -> Signer {
        Signer { seed, build, passes: 1, quirk: Quirk::default() }
    }
    pub fn export(&self, p: &Params) -> Export {
        Secret::new(p, &self.seed).export(p)
    }
    /// The reply and the number of trials.
    pub fn answer(&self, p: &Params, q: &Request) -> Result<(Vec<u8>, usize), Refusal> {
        if q.scheme() != p.scheme {
            return Err(Refusal::Malformed);
        }
        if *q.build() != self.build {
            return Err(Refusal::Build);
        }
        if let Request::Twice { draw, n, phi, words, .. } = q {
            if words[*n as usize] != draw.word(*n, &self.build, phi) {
                return Err(Refusal::Key);
            }
        }
        let k = Secret::new(p, &self.seed);
        let s = q.shift(p, &k.export(p)).ok_or(Refusal::Key)?;
        let (mu, head) = q.mu(p, &s);
        let (sig, trials) = sign(p, &k, &s, &self.build, &mu, self.quirk)?;
        if self.passes > 1 && sign(p, &k, &s, &self.build, &mu, Quirk { mask: None, skip: None, ..self.quirk })?.0 != sig {
            return Err(Refusal::Fault);
        }
        Ok(([head, sig].concat(), trials))
    }
    /// Bytes in, bytes out.
    pub fn reply(&self, p: &Params, q: &[u8]) -> Vec<u8> {
        match Request::parse(q).ok_or(Refusal::Malformed).and_then(|q| self.answer(p, &q)) {
            Ok(r) => r.0,
            Err(Refusal::Build) => [&[2][..], &self.build].concat(),
            Err(e) => vec![e as u8],
        }
    }
}

/// Scheme 1: one row on the item phi.
pub fn verify_row(p: &Params, row: &[u8], phi: &Word, n: u8) -> Option<RowWitness> {
    if row.len() != ROW {
        return None;
    }
    verify(p, &row[..KEY], &p.mu(&p.kd(n, &row[..KEY]), phi, n, None), &row[KEY..])
}
/// Scheme 2: a riding row on the sighash iota. Returns f and kd with the witness; the debt is debt(f, kd).
pub fn verify_debt_row(p: &Params, row: &[u8], iota: &Word) -> Option<(Word, Word, RowWitness)> {
    if row.len() != ROW + 32 {
        return None;
    }
    let (f, kd) = (p.chain.h(tag::TX, &[&row[KEY..KEY + 32], iota]), p.kd(0, &row[..KEY]));
    Some((f, kd, verify(p, &row[..KEY], &p.mu(&kd, &f, 0, None), &row[KEY + 32..])?))
}
/// Scheme 3: bw and m rows on phi. Returns each row's kd and witness.
pub fn verify_rows(p: &Params, rows: &[u8], m: usize, phi: &Word) -> Option<Vec<(Word, RowWitness)>> {
    if rows.len() != 32 + m * ROW {
        return None;
    }
    let bw = rows[..32].try_into().unwrap();
    rows[32..]
        .chunks(ROW)
        .enumerate()
        .map(|(n, r)| {
            let kd = p.kd(n as u8, &r[..KEY]);
            Some((kd, verify(p, &r[..KEY], &p.mu(&kd, phi, n as u8, Some(bw)), &r[KEY..])?))
        })
        .collect()
}

/// A finished row with both witnesses' sources, for provers' tests: key, draw and signature from one seed.
pub struct Sample {
    pub signer: Signer,
    pub export: Export,
    pub request: Request,
    pub shift: Shift,
    pub link: Link,
    pub reply: Vec<u8>,
    pub trials: usize,
}
impl Sample {
    pub fn new(p: &Params, signer: Signer, q: Request) -> Result<Sample, Refusal> {
        let export = signer.export(p);
        let (request, shift) = q.draw(p, &export);
        let (reply, trials) = signer.answer(p, &request)?;
        Ok(Sample { link: Link::new(p, &export, &shift), signer, export, request, shift, reply, trials })
    }
    pub fn row(&self) -> Vec<u8> {
        [&self.shift.key[..], &self.reply].concat()
    }
}
/// A dummy of scheme 1 or 2: the same code on a throwaway seed, under the host's build. The request's build is the host's.
pub fn dummy(p: &Params, seed: Word, q: Request) -> Result<Sample, Refusal> {
    Sample::new(p, Signer { passes: 2, ..Signer::new(seed, *q.build()) }, q)
}
/// All rows of a payment in scheme 3, from its signers (None for a dummy, which signs under the host's build).
pub fn twice_rows(p: &Params, draw: &Draw, signers: &[Option<Signer>], host: &Word, phi: &Word) -> Result<(Vec<u8>, Vec<Sample>), Refusal> {
    let ss: Vec<Signer> = signers.iter().enumerate().map(|(n, s)| s.clone().unwrap_or_else(|| Signer::new(draw.dummy_seed(n as u8), *host))).collect();
    let words: Vec<Word> = ss.iter().enumerate().map(|(n, s)| draw.word(n as u8, &s.build, phi)).collect();
    let mut rows = bw(p, &words).to_vec();
    let out = ss
        .into_iter()
        .enumerate()
        .map(|(n, s)| {
            let build = s.build;
            Sample::new(p, s, Request::Twice { build, draw: draw.clone(), a: 0, n: n as u8, kd: ZERO, phi: *phi, words: words.clone() })
        })
        .collect::<Result<Vec<_>, _>>()?;
    for s in &out {
        rows.extend(s.row())
    }
    Ok((rows, out))
}
