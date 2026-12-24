//! The chain of states. The aggregator grinds its way along it, and verifiers and wallets replay
//! it from bytes.

use crate::field::*;
use crate::oracle::*;
use crate::params::*;
use crate::relation::Challenges;
use crate::wire::*;

/// The prefix of the table that a session names.
#[derive(Clone, Copy, PartialEq, Default)]
pub struct Prefix {
    pub height: usize,
    pub rows: usize,
    pub root: Digest,
}

/// Where counters come from: found by grinding and written down, or read from bytes.
pub trait Counters {
    fn counter(&mut self, ty: Type, class: u32, state: &Digest, z: u32) -> Res<u64>;
}

impl Counters for Reader<'_> {
    fn counter(&mut self, _: Type, _: u32, _: &Digest, _: u32) -> Res<u64> {
        self.int(8)
    }
}

#[derive(Default)]
pub struct Grinder {
    pub written: Vec<u8>,
    pub seconds: f64,
    pub calls: u64,
}

impl Counters for Grinder {
    fn counter(&mut self, ty: Type, class: u32, state: &Digest, z: u32) -> Res<u64> {
        let start = std::time::Instant::now();
        let c = grind(ty, class, state, z, |_| true);
        self.seconds += start.elapsed().as_secs_f64();
        self.calls += c + 1;
        self.written.extend(c.to_le_bytes());
        Ok(c)
    }
}

#[derive(Clone)]
pub struct Transcript {
    pub state: Digest,
    /// the tweak of the state's class
    step: u32,
    /// the challenges and counters since the last state, as raw data
    raw: Vec<u8>,
}

/// An out-of-domain point: zeta, and the powers of kappa.
pub type Sample = (Vec<L>, Vec<L>);

impl Transcript {
    /// The state st_1.
    pub fn start(p: &Params, prefix: &Prefix, payee: &Digest, statements: &Digest, r0: &Digest) -> Transcript {
        let table = [prefix.height as u64, prefix.rows as u64];
        let digests = [prefix.root, *payee, *statements, *r0];
        let step = p.class();
        let state = hash(Type::State, step, &[bytes(&p.encoding()), bytes(&table), bytes(&digests)]);
        Transcript { state, step, raw: vec![] }
    }

    /// The next state hashes this one, the challenges since, and what was sent.
    pub fn advance(&mut self, sent: &[u8]) {
        self.step += 1;
        self.state = hash(Type::State, self.step, &[bytes(&self.state), &self.raw, sent]);
        self.raw.clear();
    }

    /// A challenge without zero bits.
    pub fn draw<T>(&mut self, ty: Type, read: impl FnOnce(&mut Answer) -> T) -> T {
        let mut a = challenge(ty, self.step, &self.state, 0, 0).unwrap();
        let value = read(&mut a);
        self.raw.extend(a.raw());
        value
    }

    /// A challenge with z zero bits.
    pub fn ground<T>(&mut self, ty: Type, z: u32, c: &mut dyn Counters, read: impl FnOnce(&mut Answer) -> T) -> Res<T> {
        let counter = c.counter(ty, self.step, &self.state, z)?;
        let mut a = challenge(ty, self.step, &self.state, counter, z).ok_or("challenge not valid")?;
        let value = read(&mut a);
        self.raw.extend(counter.to_le_bytes());
        self.raw.extend(a.raw());
        Ok(value)
    }

    pub fn multipliers(&mut self, p: &Params) -> Challenges {
        let read = |a: &mut Answer| (0..4).map(|_| (0..=p.multiplier).map(|_| a.fp()).collect()).collect();
        Challenges { multipliers: self.draw(Type::Multipliers, read), ..Default::default() }
    }

    /// The two out-of-domain points for message o.
    pub fn samples(&mut self, p: &Params, o: usize) -> Vec<Sample> {
        self.draw(Type::OutOfDomain, |a| {
            let mut one = || {
                let (zeta, kappa) = (a.exts(p.log_slots), a.ext());
                (zeta, powers(kappa, kappa, p.widths()[o]))
            };
            vec![one(), one()]
        })
    }

    /// The session's challenges after message o.
    pub fn after(&mut self, p: &Params, o: usize, ch: &mut Challenges, c: &mut dyn Counters) -> Res<()> {
        match o {
            Z => {
                ch.st2 = self.state;
                ch.chi = self.draw(Type::Chi, |a| a.triple());
                let z = p.zeros(Type::Rho, p.z_rho0);
                ch.rho0 = self.ground(Type::Rho, z, c, |a| std::array::from_fn(|_| a.ext()))?;
            }
            PI => {
                ch.zeta = self.ground(Type::Zeta, p.zeros(Type::Zeta, p.z_zeta), c, |a| a.ext())?;
                if ch.zeta == ZERO {
                    return Err("challenge not valid");
                }
            }
            F_BAR => {
                let width = p.positions / p.shown;
                let read = |a: &mut Answer| (0..p.shown).map(|s| s * width + a.below(width)).collect();
                ch.positions = self.ground(Type::Positions, p.zeros(Type::Positions, p.z_x), c, read)?;
            }
            l => {
                ch.rho.push(self.ground(Type::Rho, p.zeros(Type::Rho, p.z_fold[l - 1]), c, |a| a.ext())?);
                if l == FOLDS {
                    self.advance(&[]);
                    let z = p.zeros(Type::Lambda, p.z_lambda);
                    ch.lambda = self.ground(Type::Lambda, z, c, |a| a.exts(p.constraints()))?;
                    if !p.checks(Check::Outputs) {
                        ch.lambda[2..8].fill(ZERO);
                    }
                }
            }
        }
        Ok(())
    }
}

/// What a party knows of some slots when it replays a session.
pub struct Known<'a> {
    pub set: &'a [usize],
    pub statements: Vec<Digest>,
    /// the digests of each message, if the party holds the clear messages
    pub messages: Option<Vec<Vec<Digest>>>,
    /// the digests of step 3, given st_2, chi and rho_0
    pub links: &'a mut dyn FnMut(&Challenges) -> Res<Vec<Digest>>,
    /// for each of the t positions, the leaves of the slots
    pub leaves: &'a dyn Fn(&Challenges) -> Vec<Vec<Digest>>,
}

pub struct Replayed {
    pub ch: Challenges,
    pub transcript: Transcript,
    /// the commitments of Sigma, with their points and answers
    pub roots: Vec<Digest>,
    pub samples: Vec<Sample>,
    pub answers: Vec<L>,
}

/// Rebuilds all the states and challenges, and checks that the leaves lie under R_0.
pub fn replay(p: &Params, prefix: &Prefix, payee: &Digest, known: Known, r: &mut Reader) -> Res<Replayed> {
    let over_slots = |name, leaves: &[Digest], r: &mut Reader| root_from(name, p.log_slots, known.set, leaves, r);
    let statements = over_slots(Name::Statements, &known.statements, r)?;
    let r0 = r.words()?;
    let mut transcript = Transcript::start(p, prefix, payee, &statements, &r0);
    let mut ch = transcript.multipliers(p);
    let (mut roots, mut samples, mut answers) = (vec![], vec![], vec![]);
    for o in 0..MESSAGES {
        let mut sent = vec![];
        if p.has_clear() {
            sent.push(match &known.messages {
                Some(m) => over_slots(Name::Messages(o), &m[o], r)?,
                None => r.words()?,
            });
        }
        if o == 1 {
            sent.push(over_slots(Name::Links(p.class()), &(known.links)(&ch)?, r)?);
        }
        if p.has_sigma() {
            roots.push(r.words()?);
            sent.push(roots[o]);
        }
        transcript.advance(bytes(&sent));
        if p.has_sigma() {
            samples.extend(transcript.samples(p, o));
            answers.extend(r.exts(2)?);
            transcript.advance(bytes(&answers[2 * o..]));
        }
        transcript.after(p, o, &mut ch, r)?;
    }
    let at_positions = (known.leaves)(&ch).iter().map(|l| over_slots(Name::Slots, l, r)).collect::<Res<Vec<_>>>()?;
    if root_from(Name::Positions(p.log_slots), p.log_positions, &ch.positions, &at_positions, r)? != r0 {
        return Err("leaves not under R_0");
    }
    Ok(Replayed { ch, transcript, roots, samples, answers })
}
