//! A party's coins in one session. A fresh secret string gives the nonce, and after round 0 three keys. Each secret
//! draw reads a stream of its own under one of them, so the coins change with any other party's nonce.
use crate::engine::Draws;
use crate::error::{Abort, check};
use crate::hash::{Digest, Stream, prf};
use crate::labels;
use crate::secret::Secret;
use crate::task::Task;

/// The keys of a session's draws. Each is erased after its last use.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Key {
    /// The engine, tosses, ML-KEM, wide integers and dealt coefficients.
    Early,
    /// The dithers.
    Dither,
    /// The commitments to check shares.
    Check,
}

/// An erased secret is empty.
pub struct Coins {
    /// The long-term secret hk and the session's string st, until the keys are derived.
    secret: Secret<Vec<u8>>,
    string: Secret<Vec<u8>>,
    early: Secret<Vec<u8>>,
    dither: Secret<Vec<u8>>,
    check: Secret<Vec<u8>>,
}

fn erased() -> Secret<Vec<u8>> {
    Secret::new(Vec::new())
}

impl Coins {
    /// The coins of a party, on its long-term secret and 64 fresh bytes.
    pub fn new(secret: &[u8], fresh: &[u8; 64]) -> Self {
        let (secret, string) = (Secret::new(secret.to_vec()), Secret::new(fresh.to_vec()));
        Self { secret, string, early: erased(), dither: erased(), check: erased() }
    }

    /// The coordinator draws nothing.
    pub fn none() -> Self {
        Self { secret: erased(), string: erased(), early: erased(), dither: erased(), check: erased() }
    }

    /// The nonce of round 0, on the six or eight parts of the task.
    pub fn nonce(&self, task: &Task) -> Vec<u8> {
        self.nonce_stream(&task.parts()).bytes::<64>().to_vec()
    }

    fn nonce_stream(&self, p: &[Vec<u8>]) -> Stream {
        let st = &self.string;
        if p.len() == 6 {
            prf(&self.secret, labels::NONCE, &[st, &p[0], &p[1], &p[2], &p[3], &p[4], &p[5]])
        } else {
            prf(&self.secret, labels::NONCE, &[st, &p[0], &p[1], &p[2], &p[3], &p[4], &p[5], &p[6], &p[7]])
        }
    }

    fn derived(&self, sid: &Digest, name: &[u8]) -> Secret<Vec<u8>> {
        let mut key = Secret::new(vec![0; 64]);
        prf(&self.secret, labels::COINS, &[&self.string, sid, name]).fill(&mut key);
        key
    }

    /// Derives the three keys once sid is fixed, and erases what they came from.
    pub fn derive(&mut self, sid: &Digest) {
        self.early = self.derived(sid, b"early");
        self.dither = self.derived(sid, b"dither");
        self.check = self.derived(sid, b"check");
        self.secret = erased();
        self.string = erased();
    }

    /// Erases a key after its last use.
    pub fn erase(&mut self, key: Key) {
        match key {
            Key::Early => self.early = erased(),
            Key::Dither => self.dither = erased(),
            Key::Check => self.check = erased(),
        }
    }

    /// The stream of an early draw, which takes no further input.
    pub fn early(&self, step: &[u8], number: u16) -> Result<Stream, Abort> {
        check(Abort::OutOfTurn, self.early.len() == 64)?;
        Ok(prf(&self.early, labels::DRAW, &[step, &number.to_le_bytes()]))
    }

    /// The engine's key of draws for a round.
    pub fn engine(&self, round: u16) -> Result<Draws, Abort> {
        Ok(Draws::fresh(self.early(b"engine", round)?))
    }

    fn dither_stream(&self, number: u16, digest: &Digest) -> Stream {
        prf(&self.dither, labels::DRAW, &[b"dither", &number.to_le_bytes(), digest])
    }

    /// The four streams of dither number d, which is 2a for part 0 of attempt a and 2a + 1 for part 1.
    pub fn dither(&self, d: u16, digest: &Digest) -> Result<[Stream; 4], Abort> {
        check(Abort::OutOfTurn, self.dither.len() == 64)?;
        let (first, second) = (self.dither_stream(4 * d, digest), self.dither_stream(4 * d + 1, digest));
        Ok([first, second, self.dither_stream(4 * d + 2, digest), self.dither_stream(4 * d + 3, digest)])
    }

    /// The nonce of round 0 on the parts of a task that a design writes itself.
    pub fn nonce_of(&self, parts: &[Vec<u8>]) -> Vec<u8> {
        self.nonce_stream(parts).bytes::<64>().to_vec()
    }

    /// The stream of a commitment to a check share, on the digest and the committed value.
    pub fn check(&self, digest: &Digest, value: &[u8]) -> Result<Stream, Abort> {
        check(Abort::OutOfTurn, self.check.len() == 64)?;
        Ok(prf(&self.check, labels::DRAW, &[b"check-rnd", &[0, 0], digest, value]))
    }
}
