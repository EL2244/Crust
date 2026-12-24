//! Reports and key files. A key file shows under the key itself which committee and which sharing hold the key, so that
//! older committees can erase their shares. Its message starts with 255, which only the calls of this module take.
use moulin_core::field::Fq;
use moulin_core::fips::{LEN_K, Matrix, PublicKey};
use moulin_core::hash::{encode, hash, spans};
use moulin_core::pack::{Vector, fits, read_values, write_values};

use crate::channel::same;
use crate::committee::{Committee, Share, Shared, counted};
use crate::coordinator::Online;
use crate::prepare::placed;
use crate::sign::{Batch, Signing, Spent};
use crate::{Abort, require};

/// Hashes a report.
const HOLDS: &str = "m/1/holds";

/// The report on a sharing. old is the name of the sharing that it came from, and empty after key generation.
pub fn report(on: &Shared, old: &[u8]) -> Vec<u8> {
    let (rho, t) = (on.key.matrix().rho(), write_values(on.key.t()));
    encode(&[&on.committee.hash(), &on.name, rho, &t, &on.committee.form().version, old]).to_vec()
}

/// The string M' that a key file signs.
pub fn message(report: &[u8]) -> Vec<u8> {
    let mut out = [255].to_vec();
    out.extend_from_slice(&hash(HOLDS, &[report]));
    out
}

/// Takes these attempts, which must rise and be left, out of a batch of at most 256 for the message of a key file.
/// Crates above this one call it for a message that the party has formed itself.
pub fn spend(batch: &mut Batch, numbers: &[u8], message: &[u8], kind: &[u8]) -> Result<Spent, Abort> {
    require(batch.numbered(), Abort::Task)?;
    let (mut free, mut live) = (!numbers.is_empty(), Vec::new());
    for i in 0..numbers.len() {
        let left =
            (numbers[i] as usize) < batch.attempts.len() && batch.attempts[numbers[i] as usize].is_some();
        free = free && (i == 0 || numbers[i - 1] < numbers[i]) && left;
    }
    require(free, Abort::Task)?;
    for i in 0..numbers.len() {
        live.push(batch.attempts[numbers[i] as usize].take());
    }
    let (ch, numbers) = (batch.ch.branch(&counted(numbers), message, kind), numbers.to_vec());
    Ok(Spent { ch, numbers, live, mu: batch.key.mu(message) })
}

fn start(batch: &mut Batch, numbers: &[u8], message: &[u8]) -> Result<(Signing, Vec<u8>), Abort> {
    Ok(Signing::start(spend(batch, numbers, message, &[])?))
}

/// Round 1 of the online phase that signs the key file of the party's own share, on a batch of that share. The caller
/// has seen confirm pass on this sharing, and gives the old name from its approval.
pub fn sign(
    batch: &mut Batch,
    share: &Share,
    old: &[u8],
    request: &[u8],
) -> Result<(Signing, Vec<u8>), Abort> {
    ct::wiped!(131_072, {
        let committee = &share.public.committee;
        require(committee.is_own() && committee.admits(&batch.ch.group.old), Abort::Task)?;
        let (message, own) = (message(&report(&share.public, old)), placed(share, &batch.ch.group));
        require(same(&own, &batch.ch.pair_keys), Abort::Task)?;
        let Some(parts) = spans(request, 3) else { return Err(Abort::Task) };
        let numbers = parts[1].of(request);
        require(!numbers.is_empty() && batch.request(&numbers[1..], &message, &[]) == request, Abort::Task)?;
        start(batch, &numbers[1..], &message)
    })
}

/// The coordinator's side of that phase, and the request for the holders.
pub fn ask(batch: &mut Batch, set: &[u8], numbers: &[u8], report: &[u8]) -> Result<(Online, Vec<u8>), Abort> {
    let request = batch.request(numbers, &message(report), &[]);
    Ok((Online::on(start(batch, numbers, &message(report))?.0, set), request))
}

/// The key file from a signature of that phase.
pub fn write(on: &Shared, old: &[u8], signature: &[u8]) -> Vec<u8> {
    encode(&[on.committee.bytes(), &report(on, old), signature]).to_vec()
}

/// The sharing that a key file names, and the name of the sharing before it, if the file is valid. The caller tests
/// that the key is the one that it knows.
pub fn read(bytes: &[u8]) -> Option<(Shared, Vec<u8>)> {
    read_on(bytes, Committee::read(spans(bytes, 3)?[0].of(bytes))?)
}

/// The same for a key file of this committee, which may have another form.
pub fn read_on(bytes: &[u8], committee: Committee) -> Option<(Shared, Vec<u8>)> {
    let parts = spans(bytes, 3)?;
    let told = parts[1].of(bytes);
    let lines = spans(told, 6)?;
    let (t, old) = (lines[3].of(told), lines[5].of(told));
    let named = parts[0].of(bytes) == committee.bytes();
    if !named || !fits(&[Vector::values_q(LEN_K)], t) || !(old.is_empty() || old.len() == 64) {
        return None;
    }
    let key = PublicKey::new(Matrix::expand(&lines[2].of(told).try_into().ok()?), read_values::<Fq>(t));
    let on = Shared { name: lines[1].of(told).try_into().ok()?, committee, key };
    let signed =
        mldsa::verify_internal(mldsa::Set::MlDsa65, on.key.bytes(), &message(told), parts[2].of(bytes));
    if signed && report(&on, old) == told { Some((on, old.to_vec())) } else { None }
}
