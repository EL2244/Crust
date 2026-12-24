//! The process of a party as its runs and its Participant reach it: the ML-KEM-1024 host key, the disk, the
//! random source and the mark of a failed source.
//!
//! The translation to Lean ends at this file, and no type of the crate ml-kem appears outside it.
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

use ml_kem::kem::KeyExport;
use ml_kem::{Decapsulate, DecapsulationKey1024, EncapsulationKey1024, Seed};

use super::runs::{Done, Duty, link_of, run};
use super::{Disk, Filled};
use crate::End;
use crate::engine::DrawKey;
use crate::hash::{Digest, Random, Source, Stream, digest, spans};
use crate::key_share::{KeyShare, holding};
use crate::link::line::{Line, Stand, Steps};
use crate::link::{Got, Sent, same};
use crate::secret::{Secret, Wipe};

/// What all runs of one party's process share: the host key, the disk and the random source.
pub struct Process {
    pub host: Arc<DecapsulationKey1024>,
    pub disk: Arc<dyn Disk>,
    random: Random,
    /// Whether the random source has failed.
    failed: Arc<AtomicBool>,
}

impl Process {
    /// Returns `End::Source` once the random source has failed, after which the process sends nothing more.
    pub fn sound(&self) -> Result<(), End> {
        if self.failed.load(Relaxed) { Err(End::Source) } else { Ok(()) }
    }

    /// A stream of fresh bytes. The step ends here if the source has failed, before any draw or test.
    pub fn fresh(&self, purpose: u64) -> Result<Stream, End> {
        let fresh = Stream::fresh(&self.random, purpose);
        self.sound().map(|()| fresh)
    }

    /// Marks the source as failed if the key of draws has a half of zeros, since a fill that was skipped or
    /// cut leaves it so. Returns the key if the source is still sound.
    pub fn filled(&self, draws: DrawKey) -> Result<DrawKey, End> {
        if opened!(draws.empty()) {
            self.failed.store(true, Relaxed);
        }
        self.sound().map(|()| draws)
    }
}

/// The host key of a seed. It lies on the heap, and its secret parts are wiped when it is dropped.
fn expand(seed: &[u8; 64]) -> Arc<DecapsulationKey1024> {
    clearing!(Arc::new(DecapsulationKey1024::from_seed(Seed::from(*seed))))
}

/// The public host key of a seed, as the committee lists it.
pub fn host_key(seed: &[u8; 64]) -> Vec<u8> {
    let key =
        clearing!(DecapsulationKey1024::from_seed(Seed::from(*seed)).encapsulation_key().to_bytes().to_vec());
    opened_slice!(&key);
    key
}

/// The host key of these bytes, if they pass the input check of FIPS 203 and no block of 32 coefficients of the
/// vector t is 0. Under t = 0, as in a place that was left blank, anyone reads the secret of a ciphertext.
fn checked(key: &[u8]) -> Option<EncapsulationKey1024> {
    let read = EncapsulationKey1024::new(key.try_into().ok()?).ok()?;
    key[..1536].chunks(48).all(|block| block.iter().any(|&byte| byte != 0)).then_some(read)
}

/// Whether these bytes pass the tests on a host key.
pub fn kem_valid(key: &[u8]) -> bool {
    checked(key).is_some()
}

/// A ciphertext to a host key on these 32 fresh bytes, and the secret it carries. None if the key fails the
/// tests on a host key.
pub fn encapsulate(key: &[u8], fresh: &[u8; 32]) -> Option<(Secret<Vec<u8>>, Secret<[u8; 32]>)> {
    let key = checked(key)?;
    clearing!({
        let (ciphertext, secret) = key.encapsulate_deterministic(&(*fresh).into());
        opened_slice!(&ciphertext);
        Some((Secret::new(ciphertext.to_vec()), Secret::new(secret.into())))
    })
}

/// The secret that a ciphertext carries under the host key. It panics unless the ciphertext has 1,568 bytes,
/// so the caller must have tested the length (Test::Encoding).
pub fn decapsulate(host: &DecapsulationKey1024, ciphertext: &[u8]) -> Secret<[u8; 32]> {
    Secret::new(host.decapsulate(ciphertext.try_into().expect("the length was tested")).into())
}

/// The process as its Participant holds it.
pub struct Host(Arc<Process>);

impl Host {
    /// A process on the seed of its host key followed by the hedge, 64 bytes each, with its disk and source.
    /// None if the seed has another length.
    pub fn new<F: Filled>(
        seed: &[u8],
        disk: Arc<dyn Disk>,
        mut source: impl FnMut(&mut [u8]) -> F + Send + 'static,
    ) -> Option<Self> {
        let ((host, hedge), failed) = (seed.split_first_chunk()?, Arc::new(AtomicBool::new(false)));
        (hedge.len() == 64).then_some(())?;
        let mark = failed.clone();
        let read = move |out: &mut [u8]| {
            // The mark stands while the source runs, so a source that panics counts as failed. Once the
            // source has failed it is not called again, zero bytes stand in for its bytes, and the process
            // sends nothing more.
            if mark.swap(true, Relaxed) || !source(out).filled() {
                out.fill(0);
            } else {
                mark.store(false, Relaxed);
            }
        };
        Some(Self(Arc::new(Process {
            host: expand(host),
            disk,
            random: Source::hedged(read, hedge),
            failed,
        })))
    }

    /// The process, which each run's line also holds.
    pub fn process(&self) -> Arc<Process> {
        self.0.clone()
    }

    /// Returns `End::Source` once the random source has failed, after which the process sends nothing more.
    pub fn sound(&self) -> Result<(), End> {
        self.0.sound()
    }

    /// Marks the source as failed, after which the process sends nothing more.
    pub fn fail(&mut self) {
        self.0.failed.store(true, Relaxed);
    }

    /// Whether the disk is known to hold no stored share under this hash of a committee.
    pub fn lacks(&self, committee: &Digest) -> bool {
        self.0.disk.lacks(committee)
    }

    /// The bytes on the disk under this hash of a committee, whole or damaged, if any.
    pub fn read(&self, committee: &Digest) -> Option<Secret<Vec<u8>>> {
        self.0.disk.read(committee)
    }

    /// Writes the mark on the sharing of this report if its share stands, and returns true once the mark is
    /// durable. The mark is the message of the key file, under the hash that this message holds.
    pub fn mark(&self, report: &[u8]) -> bool {
        let message = holding(report);
        self.stands(report).is_some() && self.0.disk.create(mark_name(&message), &message)
    }

    /// Some if the disk holds this party's share of the report whole.
    fn stands(&self, report: &[u8]) -> Option<()> {
        let parts = spans(report, 6)?;
        let (committee, name) = (digest(parts[0].of(report))?, digest(parts[1].of(report))?);
        let share = KeyShare::read(&name, &self.read(&committee)?)?;
        let own = share.committee.party(&self.own_key()) == Some(share.party);
        (own && same(&share.reported(), report)).then_some(())
    }

    /// Whether the disk holds the mark on the sharing of this report.
    pub fn marked(&self, report: &[u8]) -> bool {
        let message = holding(report);
        let mark = self.0.disk.read(mark_name(&message));
        mark.is_some_and(|mark| same(&mark, &message))
    }

    /// The public host key, as the committee lists it.
    pub fn own_key(&self) -> Vec<u8> {
        let key = self.0.host.encapsulation_key().to_bytes().to_vec();
        opened_slice!(&key);
        key
    }

    /// Sets the least count that the next stream of the source may take.
    pub fn count_from(&mut self, calls: u64) {
        self.0.random.lock().expect("the random source panicked earlier").calls = calls;
    }
}

/// The name of a mark on the disk. It is a hash under another label than that of a committee.
fn mark_name(message: &[u8]) -> &Digest {
    message.last_chunk().expect("the message ends with a hash")
}

/// A run or a signing session of a party, as steps that wait for their next answer.
pub struct Chain<Done>(Steps<Sent, Got, Done>);

impl Chain<Done> {
    /// The steps of a duty on the host's process: its link on a line, then its run.
    pub fn new(host: &Host, duty: Duty) -> Self {
        let process = host.process();
        Self(Steps::new(async move |port| {
            let mut link = link_of(Line::new(port, process), &duty)?;
            let mut done = run(&mut link, duty).await?;
            unmarked(&mut done).map(|()| done)
        }))
    }
}

/// Fails if a guard found a fault or a draw was spent in the last step of a run, and clears both marks. The
/// last message then never leaves, so it is wiped.
pub fn unmarked(done: &mut Done) -> Result<(), End> {
    let marks = crate::guard::clear().and(crate::hash::unspent());
    if let (Err(_), Done::Signing(Some(held)) | Done::Reshared(held) | Done::Helped(held)) = (marks, done) {
        held.wipe();
    }
    marks
}

impl<Done> Chain<Done> {
    /// Runs on with the answer to the last trade, if there was one. Each effect of the run goes through the
    /// process that its line holds, which is the host's, so the host argument is not read.
    pub fn run(&mut self, _host: &mut Host, got: Option<Got>) -> Result<Stand<Sent, Done>, End> {
        self.0.run(got)
    }

    /// What the steps left as they ended early.
    pub fn left(&mut self) -> Option<Sent> {
        self.0.left()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_last_message_behind_the_mark_of_a_guard_is_wiped() {
        let signing = |last| Done::Signing(Some(last));
        for (end, holds) in
            [signing, Done::Reshared, Done::Helped].iter().flat_map(|end| [(end, true), (end, false)])
        {
            let mut done = end(vec![7; 48]);
            crate::guard::hold(holds);
            assert_eq!(unmarked(&mut done), if holds { Ok(()) } else { Err(End::Source) });
            let (Done::Signing(Some(last)) | Done::Reshared(last) | Done::Helped(last)) = done else {
                panic!()
            };
            assert_eq!(last.len(), if holds { 48 } else { 0 });
            assert_eq!(crate::guard::clear(), Ok(()), "the mark is cleared");
        }
    }
}
