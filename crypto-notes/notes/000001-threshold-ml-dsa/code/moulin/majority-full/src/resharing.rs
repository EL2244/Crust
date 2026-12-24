//! Resharing of a key to a new committee (Algorithm 14 in section 11 of specs/moulin-majority.md).
//!
//! S deals masks to the new parties, and opens the key less these masks in one padded sum for each field. A
//! coin that S dealt to itself then weighs the old shares and the new masks. The new parties test that both
//! lie on polynomials whose values at 0 differ by the weighed sums, and store mask plus sum.
use std::sync::Arc;

use crate::coordinator::{Finished, Relay};
use crate::dealt::{Deals, Points};
use crate::engine::check::fit_sum;
use crate::engine::deal::Both;
use crate::field::{Element, Fp, Fq, Lp, Lq, Scalar};
use crate::fips::PublicKey;
use crate::hash::Digest;
use crate::key::{self, COINS, LISTS, TIES};
use crate::key_share::{Committee, KeyShare, SHARE, SHARE_Q, key_hash};
use crate::link::{Link, PAIR_KEY, Received, placed};
use crate::moved;
use crate::prep::Running;
use crate::quorum::Side;
use crate::rounds::{self, CIPHERTEXT};
use crate::secret::Secret;
use crate::task::{Kind, Task};
use crate::wire::{Field, Name, Route, Vector, write_values};
use crate::{End, Test, check};

pub mod approval;

use approval::Joining;

/// The values that move in each field: the stored vector, followed by the blind of its row.
const MOVED: [usize; 2] = [SHARE + Lp::DEGREE, SHARE_Q + Lq::DEGREE];
/// One element of the extension field modulo P (16 values) and one modulo q (32 values).
const ELEMENTS: [Vector; 2] = [Vector::values(Lp::DEGREE), Vector::values_q(Lq::DEGREE)];

/// The fields of round 1: the nonces and the ciphertexts of the pairwise key exchange.
fn first() -> Vec<Field> {
    vec![rounds::nonces(), ciphertext(Side::Old, Side::New), ciphertext(Side::New, Side::All)]
}

/// A field of ciphertexts of the pairwise key exchange from one side to another.
fn ciphertext(from: Side, to: Side) -> Field {
    Field::new(Route::Direct, [Vector::bytes(CIPHERTEXT)]).between(from, to)
}

/// S deals itself a coin and a blind in each field, and deals the masks with their blinds to the new parties.
fn deals() -> Deals {
    Deals::resharing([SHARE, SHARE_Q])
}

fn dealt() -> Vec<Field> {
    rounds::between(Name::Dealt, Side::All, Side::All)
}

/// The echo of round 6, from all parties to the new ones. The new parties and the coordinator test it. It is
/// the last message of S.
fn rows() -> Vec<Field> {
    vec![Field::new(Route::Echo(Name::Rows), ELEMENTS).between(Side::All, Side::New)]
}

fn stored() -> Vec<Field> {
    rounds::between(Name::Stored, Side::New, Side::New)
}

/// The opened sums d and d_q, each with the sum on the blinds at its end, and the coins r and r_q.
struct Opened {
    d: (Vec<Fp>, Vec<Fq>),
    r: (Lp, Lq),
}

/// Rounds 4 and 5 on the party's entries, which only S has. Round 4 opens the padded sums, and round 5 opens
/// the coins, whose lists must fit at degree f (`Test::OpenedDegree`).
async fn open<R: Running>(role: &mut R, sent: Vec<u8>, mut coins: Secret<Vec<u8>>) -> Result<Opened, End> {
    let d = moved::sums(role, MOVED, sent).await?;
    let field = Field::new(Route::Echo(Name::Coin), ELEMENTS).between(Side::Old, Side::All);
    let received = role.carry(vec![field], vec![core::mem::take(&mut *coins)]).await?;
    let ((r, fits), (r_q, fits_q)) = (key::coin(&received, 0, 0)?, key::coin(&received, 0, 1)?);
    role.noted(COINS, check(Test::OpenedDegree, fits && fits_q))?;
    Ok(Opened { d, r: (Lp::read(&r, 0), Lq::read(&r_q, 0)) })
}

/// Whether the lists of S and of the new parties each fit, and whether their values at 0 differ by the sums
/// weighed on the coin.
fn differ<F: Scalar, W: Element<F>>(received: &Received, vector: usize, r: W, d: &[F]) -> [bool; 2] {
    let (old, old_fits) = key::at_zero::<F>(received, 0, Side::Old, vector);
    let (new, new_fits) = key::at_zero::<F>(received, 0, Side::New, vector);
    [old_fits & new_fits, write_values(&gap(&old, &new)) == *fit_sum(r, &[], d)]
}

/// The differences of corresponding values, up to the shorter length.
fn gap<F: Scalar>(old: &[F], new: &[F]) -> Vec<F> {
    let count = old.len().min(new.len());
    let mut gap = Vec::with_capacity(count);
    for i in 0..count {
        gap.push(old[i] - new[i]);
    }
    gap
}

impl Opened {
    /// A party's entry in round 6, weighed on the coins over its shares or masks.
    fn entry(&self, held: &Both) -> Vec<u8> {
        clearing!(core::mem::take(&mut *twice!(self.formed(held))))
    }

    /// One computation of the entry, which `entry` computes twice.
    fn formed(&self, held: &Both) -> Secret<Vec<u8>> {
        let mut entry = Secret::new(Vec::new());
        entry.extend_from_slice(&fit_sum(self.r.0, &[], &held.0));
        entry.extend_from_slice(&fit_sum(self.r.1, &[], &held.1));
        entry
    }

    /// Round 6 at a new party or the coordinator. Each list must fit its degree (`Test::OpenedDegree`), and
    /// the values at 0 must differ by the weighed sums (`Test::ResharedRows`).
    async fn test<R: Running>(&self, role: &mut R, entry: Vec<u8>) -> Result<(), End> {
        let received = role.carry(rows(), vec![entry]).await?;
        let ([fits, ties], [fits_q, ties_q]) =
            (differ(&received, 0, self.r.0, &self.d.0), differ(&received, 1, self.r.1, &self.d.1));
        role.noted(LISTS, check(Test::OpenedDegree, fits && fits_q))?;
        role.noted(TIES, check(Test::ResharedRows, ties && ties_q))
    }
}

/// Rounds 2 and 3 at a party. It gives the party's dealt shares, and an old party's own parts of the masks'
/// secrets. The run keys are erased after the deal.
async fn deal(link: &mut Link) -> Result<(Points, Both), End> {
    let deals = deals();
    let (own, data) = clearing!(deals.send(link));
    let parts = clearing!((deals.0[1].totals(link, &own.1.0), deals.0[1].totals(link, &own.1.1)));
    let received = link.exchange(deals.fields(&link.quorum), data).await?;
    let points = clearing!(deals.take_at(link, own, &received, 0));
    drop(received);
    link.drop_run_keys();
    link.exchange(dealt(), vec![Vec::new()]).await?;
    Ok((points, parts))
}

/// A share followed by the blind of its row.
fn blinded<F: Scalar>(share: &[F], plain: &[F], degree: usize) -> Secret<Vec<F>> {
    let blind = &plain[degree..];
    let mut blinded = Secret::new(Vec::with_capacity(share.len() + blind.len()));
    blinded.extend_from_slice(share);
    blinded.extend_from_slice(blind);
    blinded
}

/// The party's Lagrange weight times these values, less its own parts of the masks' secrets.
fn given<F: Scalar>(link: &Link, held: &[F], parts: &[F]) -> Secret<Vec<F>> {
    let weight: F = link.quorum.weight(Side::Old, link.place);
    let count = held.len().min(parts.len());
    let mut given = Secret::new(Vec::with_capacity(count));
    for i in 0..count {
        given.push(weight * held[i] - parts[i]);
    }
    given
}

/// Resharing at an old party, on the run's link. It returns the party's last message, which has no reply.
pub async fn reshare_old(
    link: &mut Link,
    task: &Task,
    mut key_share: KeyShare,
    new: Committee,
) -> Result<Vec<u8>, End> {
    // The run holds the pairwise keys of S alone, so they leave the stored share here.
    let keys = placed(core::mem::take(&mut key_share.keys), &link.quorum);
    key::exchange_keys(link, task, ([&key_share.committee, &new], &task.hash()), first(), keys).await?;
    key::degree_holds((&new, &task.new.ok_or(End::NoRun)?), link.quorum.new_f);
    let (points, parts) = deal(link).await?;
    // All parties have tagged one transcript hash after the deal, so the stored share may now be read.
    let (held, sent, coins) = clearing!({
        let (p, q) = (
            blinded(&key_share.share, &points.plain, Lp::DEGREE),
            blinded(&key_share.share_q, &points.plain_q, Lq::DEGREE),
        );
        let sent = clearing!({
            core::mem::take(&mut *twice!(moved::entry(
                link,
                given(link, &p, &parts.0),
                given(link, &q, &parts.1)
            )))
        });
        let mut coins = Secret::new(write_values(&points.plain[..Lp::DEGREE]));
        coins.extend_from_slice(&Secret::new(write_values(&points.plain_q[..Lq::DEGREE])));
        ((p, q), sent, coins)
    });
    drop((key_share, points, parts));
    let opened = open(link, sent, coins).await?;
    link.owes(&[COINS])?;
    Ok(link.last(&rows(), vec![opened.entry(&held)]))
}

/// A new party's share: its masks without the blind, each plus its public sum.
fn shifted<F: Scalar>(masks: &[F], sums: &[F], degree: usize) -> Secret<Vec<F>> {
    clearing!(plus(&masks[..masks.len() - degree], sums))
}

fn plus<F: Scalar>(masks: &[F], sums: &[F]) -> Secret<Vec<F>> {
    let count = masks.len().min(sums.len());
    let mut share = Secret::new(Vec::with_capacity(count));
    for i in 0..count {
        share.push(masks[i] + sums[i]);
    }
    share
}

/// Resharing at a new party, on the run's link. It writes the stored share before the echo of round 7 and
/// returns the bytes of the report.
pub async fn join_on(link: &mut Link, task: &Task, joining: Joining) -> Result<Vec<u8>, End> {
    let Joining { old, new, key } = joining;
    let (keys, participants) = (Secret::new(vec![0; PAIR_KEY * link.quorum.len()]), link.quorum.old.len());
    key::exchange_keys(link, task, ([&old, &new], &task.hash()), first(), keys).await?;
    let (Points { kept, kept_q, .. }, _) = deal(link).await?;
    let (masks, opened) = ((kept, kept_q), open(link, Vec::new(), Secret::default()).await?);
    let entry = opened.entry(&masks);
    opened.test(link, entry).await?;
    let key_share = KeyShare {
        name: link.digest,
        committee: new,
        party: link.party(),
        key: PublicKey::clone(&key),
        origin: match task.key_share {
            Some(key_share) => key_share.to_vec(),
            None => Vec::new(),
        },
        share: shifted(&masks.0, &opened.d.0, Lp::DEGREE),
        share_q: shifted(&masks.1, &opened.d.1, Lq::DEGREE),
        keys: Arc::new(link.keys[PAIR_KEY * participants..].to_vec().into()),
    };
    drop(masks);
    link.owes(&[COINS, LISTS, TIES])?;
    key::store(&mut link.line, &key_share)?;
    link.exchange(stored(), vec![Vec::new()]).await?;
    Ok(key_share.reported())
}

/// The task of a resharing.
pub fn task(committee: Digest, parties: &[u8], key_share: Digest, key: &PublicKey, new: &Committee) -> Task {
    let (parties, new, key) = (parties.to_vec(), Some(new.hash()), Some(key_hash(key)));
    let w = parties.len() as u8;
    Task {
        kind: Kind::Resharing,
        attempts: 0,
        committee,
        parties,
        key_share: Some(key_share),
        new,
        key,
        k: 1,
        w,
    }
}

/// The coordinator's side of a resharing. It ends with the name of the new stored share.
pub async fn carry(relay: &mut Relay, task: Task) -> Result<Finished, End> {
    relay.open(&task, first()).await?;
    relay.exchange(deals().fields(&relay.quorum)).await?;
    relay.exchange(dealt()).await?;
    open(relay, Vec::new(), Secret::default()).await?.test(relay, Vec::new()).await?;
    let name = relay.digest;
    relay.exchange(stored()).await?;
    Ok(Finished::Key(name))
}
