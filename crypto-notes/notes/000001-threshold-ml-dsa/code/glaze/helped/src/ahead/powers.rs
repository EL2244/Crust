//! The engine for the powers of the secret coin: points of lambda z^u for u up to 30 and each series, on products
//! that the unknown lambda tests.
use super::values::pad;
use super::values::read;
use super::values::write;
use mldsa::keccak::Stream;
use pingo::Abort;
use pingo::engine::Parts;
use pingo::field::Fe;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::names::input;
use pingo::seeds::lagrange;
use zeroize::Zeroizing;

/// The highest power.
pub const TOP: usize = 30;
/// Rounds: the powers, the sum and Verdict.
pub const ROUNDS: usize = TOP + 2;

/// Bytes of a holder's message in round r.
pub fn sent(t: usize, series: usize, r: usize) -> usize {
    if r == ROUNDS { 32 * (t - 1) } else { got(series, r) }
}

/// Bytes of the reply to round r.
pub fn got(series: usize, r: usize) -> usize {
    if r <= TOP { 32 * series } else { 32 }
}

/// The digest of round r, and the stream that follows it.
fn chain(r: usize, before: &Digest, reply: &[u8]) -> (Digest, Stream) {
    let (mut s, mut g) = (hash::xof("pingo/helped-power-chain", &[&number(r), before, reply]), [0u8; 64]);
    s.squeeze(&mut g);
    (g, s)
}

/// A holder's state between two rounds.
pub struct Powers {
    pid: Digest,
    series: usize,
    round: usize,
    g: Digest,
    /// The points of z by series, and of mu_0 to mu_30 for each series.
    z: Zeroizing<Vec<Fe>>,
    mu: Zeroizing<Vec<Fe>>,
    /// The masks of the round last sent, or the message of Verdict that this holder keeps.
    kept: Zeroizing<Vec<Fe>>,
    #[cfg(feature = "lab")]
    pub(crate) off: u32,
    #[cfg(feature = "lab")]
    weights: Stream,
}

/// What a step gives.
pub enum Next {
    /// The next state and message.
    Send(Box<Powers>, Vec<u8>),
    /// The holder has passed, with 31 points for each series.
    Pass(Zeroizing<Vec<Fe>>),
}

impl Powers {
    /// Starts on the points of lambda and of each z, and gives the message of round 1.
    pub fn start(p: Parts, pid: &Digest, lambda: Fe, z: Zeroizing<Vec<Fe>>) -> (Box<Powers>, Vec<u8>) {
        let series = z.len();
        let mut mu = Zeroizing::new(vec![Fe::ZERO; (TOP + 1) * series]);
        for s in 0..series {
            mu[(TOP + 1) * s] = lambda;
        }
        let kept = Zeroizing::new(Vec::new());
        let mut e = Box::new(Powers {
            pid: *pid,
            series,
            round: 1,
            g: *pid,
            z,
            mu,
            kept,
            #[cfg(feature = "lab")]
            off: 0,
            #[cfg(feature = "lab")]
            weights: chain(0, pid, &[]).1,
        });
        let out = e.power(p);
        (e, out)
    }

    /// The message on one form for each place, under the masks and pads of this round.
    fn send(&mut self, p: Parts, mut forms: Zeroizing<Vec<Fe>>) -> Vec<u8> {
        let weight = lagrange(p.set.len())[p.place];
        let name = input(&self.pid, &[self.round]);
        self.kept = super::values::common(p, "pingo/helped-power-mask", &name, forms.len());
        #[cfg(feature = "lab")]
        if self.round > TOP && self.off & super::lab::LAST_MASK != 0 {
            self.kept.fill(Fe::ZERO);
        }
        for x in 0..forms.len() {
            forms[x] = weight * (forms[x] - self.kept[x]);
        }
        let mut name = number(self.round).to_vec();
        name.extend_from_slice(&self.g);
        pad(p, p.set.len(), "pingo/helped-power-pad", &name, &mut forms);
        write(&forms)
    }

    fn power(&mut self, p: Parts) -> Vec<u8> {
        let mut forms = Zeroizing::new(Vec::with_capacity(self.series));
        for s in 0..self.series {
            forms.push(self.mu[(TOP + 1) * s + self.round - 1] * self.z[s]);
        }
        self.send(p, forms)
    }

    /// The form of the sum, on weights from the chain.
    fn sum(&mut self, p: Parts, weights: &mut Stream) -> Vec<u8> {
        let mut form = Zeroizing::new(vec![Fe::ZERO]);
        for s in 0..self.series {
            let mu = &self.mu[(TOP + 1) * s..(TOP + 1) * (s + 1)];
            for u in 2..TOP + 1 {
                form[0] = form[0] + hash::field(weights) * (mu[1] * mu[u - 1] - mu[0] * mu[u]);
            }
        }
        #[cfg(feature = "lab")]
        let form = self.other_sum().unwrap_or(form);
        self.send(p, form)
    }

    /// The messages of Verdict toward all other places. It keeps the one toward itself.
    fn verdict(&mut self, p: Parts, error: Fe) -> Vec<u8> {
        let t = p.set.len();
        let blinds = super::values::common(p, "pingo/helped-power-blind", &self.g, t);
        #[cfg(feature = "lab")]
        let blinds = super::lab::blinds(blinds, self.off);
        let (weight, mut out) = (lagrange(t)[p.place], Vec::with_capacity(32 * t));
        for v in 0..t {
            let mut y = Zeroizing::new(vec![weight * blinds[v] * error]);
            pad(p, t, "pingo/helped-power-verdict", &input(&self.g, &[v]), &mut y);
            if v == p.place {
                self.kept = y;
            } else {
                out.extend_from_slice(&write(&y));
            }
        }
        out
    }

    /// Takes the reply to the last message.
    pub fn step(mut self: Box<Self>, p: Parts, reply: &[u8]) -> Result<Next, Abort> {
        let r = self.round;
        let e = read(reply, got(self.series, r) / 32)?;
        if r == ROUNDS {
            let left = (e[0] + self.kept[0]).words();
            let wrong = ct::open(core::hint::black_box(left[0] | left[1] | left[2] | left[3]) != 0);
            #[cfg(feature = "lab")]
            let wrong = wrong && self.off & super::lab::VERDICT == 0;
            if wrong {
                return Err(Abort::Test);
            }
            return Ok(Next::Pass(core::mem::take(&mut self.mu)));
        }
        let (g, mut weights) = chain(r, &self.g, reply);
        #[cfg(feature = "lab")]
        {
            self.weights = chain(r, &self.g, if self.off & super::lab::WEIGHTS == 0 { reply } else { &[] }).1;
        }
        (self.g, self.round) = (g, r + 1);
        if r > TOP {
            let out = self.verdict(p, e[0] + self.kept[0]);
            return Ok(Next::Send(self, out));
        }
        for s in 0..self.series {
            self.mu[(TOP + 1) * s + r] = e[s] + self.kept[s];
        }
        let out = if r < TOP { self.power(p) } else { self.sum(p, &mut weights) };
        Ok(Next::Send(self, out))
    }
}

/// The coordinator's part in round r: one sum for all, or at Verdict one for each place.
/// The messages begin at the byte from.
pub fn relay(
    t: usize,
    series: usize,
    r: usize,
    messages: &[Vec<u8>],
    from: usize,
) -> Result<Vec<Vec<u8>>, Abort> {
    let (count, last) = (sent(t, series, r) / 32, r == ROUNDS);
    let mut sums = vec![Fe::ZERO; count + last as usize];
    add_all(messages, from, count, last, &mut sums)?;
    let mut out = Vec::with_capacity(t);
    for v in 0..t {
        out.push(toward(&sums, last, v));
    }
    Ok(out)
}

/// Adds the values of all messages. In the last round a message skips the place of its sender.
fn add_all(
    messages: &[Vec<u8>],
    from: usize,
    count: usize,
    last: bool,
    sums: &mut [Fe],
) -> Result<(), Abort> {
    for j in 0..messages.len() {
        let values = read(&messages[j][from..], count)?;
        for x in 0..count {
            let at = if last && x >= j { x + 1 } else { x };
            sums[at] = sums[at] + values[x];
        }
    }
    Ok(())
}

/// The reply to a place.
fn toward(sums: &[Fe], last: bool, v: usize) -> Vec<u8> {
    if last { write(&sums[v..v + 1]) } else { write(sums) }
}

#[cfg(feature = "lab")]
impl Powers {
    pub fn kept(&self) -> Vec<Fe> {
        self.kept.to_vec()
    }

    /// The form of the sum with a rule left out, if one is.
    fn other_sum(&mut self) -> Option<Zeroizing<Vec<Fe>>> {
        use super::lab::{EACH_POWER, PRODUCTS, WEIGHTS};
        if self.off & (EACH_POWER | PRODUCTS | WEIGHTS) == 0 {
            return None;
        }
        let mut form = Fe::ZERO;
        for (mu, &z) in self.mu.chunks(TOP + 1).zip(self.z.iter()) {
            for u in 2..TOP + 1 {
                let w = hash::field(&mut self.weights);
                let known = self.off & PRODUCTS != 0;
                let term = if known { z * mu[u - 1] - mu[u] } else { mu[1] * mu[u - 1] - mu[0] * mu[u] };
                form = if u == TOP && self.off & EACH_POWER != 0 { form } else { form + w * term };
            }
        }
        Some(Zeroizing::new(vec![form]))
    }
}
