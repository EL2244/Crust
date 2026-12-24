//! A batch of majority Moulin (section 7 of specs/moulin-majority.md): the deal, the rounding candidates, the circuit of
//! rounds 3 to 10, the check, the commit point and the key's entry (Algorithm 6). A packed batch branches off
//! to `crate::packed::prepare` before the deal.

use crate::End;
use crate::audit::{Drawn, Rounding, candidates, rounded, seed_hash, seeds_of};
use crate::circuit::{Block, Coin};
use crate::coordinator::{Finished, Relay};
use crate::dealt::{Points, Sizes};
use crate::dist::{ATTEMPTS, BLOCK, CANDIDATES, COORDINATES};
use crate::engine::check;
use crate::field::{Fp, Fq, Scalar};
use crate::fips::{LEN_K, LEN_L, PublicKey};
use crate::hash::{Digest, FOR_BATCH};
use crate::key::afresh;
use crate::key_share::{Committee, KeyShare};
use crate::link::{Base, Link, RUN_KEY, Received, TOLD};
use crate::ntt::{self, N};
use crate::open::{Opener, spread_and_list};
use crate::params::{self, PART_1, POLYNOMIALS, Params};
use crate::pick::OffsetTable;
use crate::prep::{self, reveal, reveal_beside};
use crate::program::{By, Dealt, Mapping, Masked, Program, Wires};
use crate::quorum::{Quorum, Side};
use crate::rounds;
use crate::secret::Secret;
use crate::signing::{Attempt, Attempts, Entered, add_into, image};
use crate::task::{Kind, Task};
use crate::wire::{Field, Name, Route, Vector, len, read_values, write_values};

/// Each coordinate of a block takes 22 signs, and each attempt takes 764 bits for its noise E and its two
/// mask candidates.
const BLOCK_RUNS: usize = 22;
const BLOCK_SIGNS: usize = BLOCK_RUNS * BLOCK;
const COIN_SIGNS: usize = 764;

/// A ready batch at a party: the base that the links of its signing sessions take over, the name of its
/// stored share, and its attempts.
pub struct Ready {
    pub base: Base,
    pub key_share: Digest,
    pub attempts: Attempts,
}

/// A ready batch at a signer, or, at a helper of a packed batch, its last message, the echo committed, which
/// gets no reply.
pub enum Prepared {
    Ready(Box<Ready>),
    Helped(Vec<u8>),
}

/// What the coordinator brings to a batch beside the key: the first and second salt, and round 1 with the
/// hashes of the dither seeds.
pub(crate) struct CoordinatorPart {
    pub(crate) fresh: [Digest; 2],
    pub(crate) first: Received,
}

/// A role in a batch. Only the coordinator audits the rounding, so the default audit does nothing.
pub(crate) trait Preparing: Opener {
    fn audit(&mut self, _: &Drawn, _: &Rounding, _: &Received, _: &[Fq], _: &Received) -> Result<(), End> {
        Ok(())
    }
}

impl Preparing for Link {}

impl Preparing for Relay {
    fn audit(
        &mut self,
        drawn: &Drawn,
        on: &Rounding,
        first: &Received,
        dy: &[Fq],
        told: &Received,
    ) -> Result<(), End> {
        drawn.test(self, on, first, dy, told)
    }
}

/// The blocks of a batch, and the noise and mask circuits of its attempts.
struct Circuit {
    blocks: Vec<Block>,
    coins: Vec<Coin>,
}

/// Where the values of an attempt that is not void were revealed: its number, the first place of its revealed
/// x less x hat, its masked u', and the kept E + r with the cell bits of its first good candidate.
struct Revealed {
    number: usize,
    nx: usize,
    u: Masked,
    coin: Masked,
}

impl Circuit {
    /// Builds the blocks and the noise and mask circuits on the dealt sources, then the products of round 4:
    /// step 2 of Block for each block and the digit products of each attempt.
    fn new(program: &mut Program, attempts: usize) -> Self {
        let mut blocks = Vec::new();
        for b in 0..attempts / ATTEMPTS {
            let mut runs = [Wires::dealt(0..0); BLOCK_RUNS];
            for j in 0..BLOCK_RUNS {
                let at = BLOCK_SIGNS * b + BLOCK * j;
                runs[j] = Wires::dealt(at..at + BLOCK);
            }
            blocks.push(Block::new(program, runs));
        }
        let first = BLOCK_SIGNS * blocks.len();
        let mut coins = Vec::new();
        for i in 0..attempts {
            let at = first + COIN_SIGNS * i;
            coins.push(Coin::new(program, Wires::dealt(at..at + COIN_SIGNS)));
        }
        for b in 0..blocks.len() {
            blocks[b].lb_lc(program);
        }
        for i in 0..coins.len() {
            coins[i].pairs(program);
        }
        Self { blocks, coins }
    }

    /// Adds level r of every comparison, and for levels 1 and 2 also the joins.
    fn level(&mut self, program: &mut Program, r: usize) {
        for i in 0..self.coins.len() {
            self.coins[i].level(program, r);
        }
        if r < 3 {
            for i in 0..self.coins.len() {
                self.coins[i].joins(program, r);
            }
        }
    }

    /// Rounds 5 to 10, on the masks x hat of the live candidates and on the key mask s hat in `m`. It returns
    /// each attempt that is not void.
    async fn run<P: Preparing>(
        mut self,
        role: &mut P,
        program: &mut Program,
        params: &Params,
        live: Wires,
        m: Wires,
    ) -> Result<Vec<Revealed>, End> {
        let mut nonces = Vec::with_capacity(self.blocks.len());
        for b in 0..self.blocks.len() {
            nonces.push(self.blocks[b].nonces(program, live.slice(BLOCK * b..BLOCK * (b + 1))));
        }
        self.level(program, 1);
        afresh();
        reveal(role, program).await?;
        let slots = program.map(m, Mapping::Slots);
        let mut mirrored = Vec::with_capacity(N * POLYNOMIALS);
        for k in 0..N {
            for b in 0..POLYNOMIALS {
                mirrored.push(program.at(slots, N * b + N - 1 - k));
            }
        }
        let mirrored = program.list(&mirrored);
        let (mut starts, mut made) =
            (Vec::with_capacity(self.coins.len()), Vec::with_capacity(self.coins.len()));
        for i in 0..self.coins.len() {
            let (revealed, nx) = &nonces[i / ATTEMPTS];
            let at = COORDINATES * (i % ATTEMPTS);
            starts.push(revealed.start + at);
            made.push(Some(cross(program, params, nx.slice(at..at + COORDINATES), mirrored)));
        }
        // A ? inside a loop does not translate to Lean, so the loop stops at the first error and raises it
        // after the loop.
        let (mut r, mut revealed) = (2, Ok(()));
        while r < 6 && revealed.is_ok() {
            self.level(program, r);
            afresh();
            revealed = reveal(role, program).await;
            r += 1;
        }
        revealed?;
        for i in 0..self.coins.len() {
            self.coins[i].bounds(program);
        }
        let mut tied = Vec::with_capacity(CANDIDATES * self.coins.len());
        for i in 0..self.coins.len() {
            for c in 0..CANDIDATES {
                let gn_gr = self.coins[i].gn_gr(program, c);
                let hot = self.coins[i].hot(program, c);
                let both = program.concat(&[Wires::run(gn_gr, 1), hot]);
                tied.push(Some(program.tie(both)));
            }
        }
        afresh();
        reveal(role, program).await?;
        let (mut attempts, mut number, mut good) = (Vec::new(), 0, Ok(None));
        while number < self.coins.len() && good.is_ok() {
            good = self.coins[number].good(program);
            if let Ok(Some(c)) = good {
                if c < CANDIDATES {
                    let (coin, u) = (tied[CANDIDATES * number + c].take(), made[number].take());
                    if let (Some(coin), Some(u)) = (coin, u) {
                        let start = starts[number];
                        attempts.push(Revealed { number, nx: start, u, coin });
                    }
                }
            }
            number += 1;
        }
        good?;
        Ok(attempts)
    }
}

/// Reveals u' less output masks, as 256 inner products in the NTT domain. Product k takes NTT slot k of each
/// polynomial of x, times its scale g, and slot 255 - k of the same polynomial of s hat, which gives the
/// conjugate; `mirrored` holds these slots in product order.
pub(crate) fn cross(program: &mut Program, params: &Params, nx: Wires, mirrored: Wires) -> Masked {
    let slots = program.map(nx, Mapping::Slots);
    let first = scaled(program, params, slots, 0, N * PART_1);
    let second = scaled(program, params, slots, N * PART_1, COORDINATES);
    let mut wires = Vec::with_capacity(N * POLYNOMIALS);
    for k in 0..N {
        for b in 0..POLYNOMIALS {
            let wire = if b < PART_1 {
                program.at(first, N * b + k)
            } else {
                program.at(second, N * (b - PART_1) + k)
            };
            wires.push(wire);
        }
    }
    let scaled = program.list(&wires);
    program.masked(Dealt::Kept, N, [scaled, mirrored], None)
}

/// The NTT slots from `start` to `end`, all in one part, times the scale g of that part.
fn scaled(program: &mut Program, params: &Params, slots: Wires, start: usize, end: usize) -> Wires {
    let scale = By::number(Fp::small(params.scale(start / N)));
    program.lanes(&[(slots.slice(start..end), scale)])
}

/// What a party keeps past the commit point: its shares of s hat, and each attempt that is not void with its
/// revealed x less x hat.
pub(crate) struct Outputs {
    pub(crate) m: Secret<Vec<Fp>>,
    pub(crate) attempts: Vec<Option<(usize, Vec<Fp>, Attempt)>>,
}

/// The values of candidate c among those of all candidates, or none at a party that holds none.
fn candidate<T>(all: &[T], c: usize) -> &[T] {
    let (start, end) = (COORDINATES * c, COORDINATES * (c + 1));
    if end <= all.len() { &all[start..end] } else { &all[..0] }
}

/// The coordinator's first salt (k = 0) or second salt (k = 1), and nothing at a party.
pub(crate) fn fresh_of(coordinator: &Option<CoordinatorPart>, k: usize) -> Vec<u8> {
    match coordinator {
        Some(coordinator) => coordinator.fresh[k].to_vec(),
        None => Vec::new(),
    }
}

/// Gives a packed batch the products of the key's matrix with its vectors, through the coordinator's caller,
/// so that no file of the packed batch names the key.
impl crate::packed::prepare::Images for PublicKey {
    fn images(&self, values: &[Fq]) -> Vec<Fq> {
        let mut images = Vec::with_capacity(values.len() / COORDINATES * LEN_K);
        let mut at = 0;
        while at + COORDINATES <= values.len() {
            images.extend_from_slice(&image(self, &values[at..at + COORDINATES]));
            at += COORDINATES;
        }
        images
    }
}

/// The coordinator's products of the key's matrix with the live candidates of `dy`, in order, which it sends
/// in round 4.
fn images_of(key: &PublicKey, dy: &[Fq], live: &[usize]) -> Vec<Fq> {
    let mut images = Vec::new();
    for i in 0..live.len() {
        images.extend_from_slice(&image(key, candidate(dy, live[i])));
    }
    images
}

/// A party's entries in the audit's fields, and two empty ones at the coordinator.
pub(crate) fn entries_of(
    link: Option<&Link>,
    drawn: &Drawn,
    params: &Params,
    points: &Points,
) -> Vec<Vec<u8>> {
    match link {
        Some(link) => clearing!(drawn.entries(link, params, points)),
        None => {
            let mut data = Vec::with_capacity(3);
            data.push(Vec::new());
            data.push(Vec::new());
            data
        }
    }
}

/// A party's hashes of its run keys, and nothing at the coordinator.
fn key_hashes_of(link: Option<&Link>) -> Vec<u8> {
    match link {
        Some(link) => link.key_hashes(),
        None => Vec::new(),
    }
}

/// A rounding party's rounding messages of round 3 on its dealt candidate masks, and nothing at the
/// coordinator.
fn field_of(link: Option<&Link>, on: &Rounding, points: &Points, count: usize) -> Vec<u8> {
    match link {
        Some(link) => clearing!(on.field(link, &points.kept[..count], &points.kept_q[..count])),
        None => Vec::new(),
    }
}

/// The coordinator's audit of round 4; a party makes none.
fn audited<P: Preparing>(
    role: &mut P,
    coordinator: &Option<CoordinatorPart>,
    drawn: &Drawn,
    on: &Rounding,
    dy: &[Fq],
    told: &Received,
) -> Result<(), End> {
    match coordinator {
        Some(coordinator) => role.audit(drawn, on, &coordinator.first, dy, told),
        None => Ok(()),
    }
}

/// Rounds 2 to 10, up to the check: the deal with the hashes of the run keys and the first salt, the squares
/// with the rounding messages and the second salt, the audit, and the circuit.
async fn early<P: Preparing>(
    role: &mut P,
    attempts: usize,
    params: &Params,
    coordinator: Option<CoordinatorPart>,
    key: Option<&PublicKey>,
) -> Result<(Program, Points, Outputs), End> {
    let (count, word) = (2 * attempts * COORDINATES, Field::new(Route::Added, [Vector::bytes(64)]));
    let all = TOLD * role.quorum().count(Side::Old);
    let dealers = TOLD * role.quorum().count(Side::Dealers);
    let hashes =
        Field::new(Route::Told, [Vector::bytes(all - TOLD)]).with_other_entry(vec![Vector::bytes(dealers)]);
    let mut fields = Vec::with_capacity(2);
    fields.push(hashes);
    fields.push(word.clone());
    let mut data = Vec::with_capacity(2);
    data.push(key_hashes_of(role.link()));
    data.push(fresh_of(&coordinator, 0));
    let (points, mut program, received) = prep::deal(role, &Sizes::batch(attempts), fields, data).await?;
    let first_salt = received.common(3).try_into().expect("a salt has 64 bytes");
    let on = Rounding::of(*params, role.quorum(), role.rid(), first_salt);
    drop(received);
    let (cx, m) = (program.take(Dealt::Kept, count), program.take(Dealt::Kept, COORDINATES));
    let mut fields = rounds::empty(Name::Dealt);
    fields.push(Field::new(Route::Kept, [Vector::values_q(count)]).from(Side::Rounders));
    fields.push(word);
    let mut data = Vec::with_capacity(3);
    data.push(Vec::new());
    data.push(field_of(role.link(), &on, &points, count));
    data.push(fresh_of(&coordinator, 1));
    let received = reveal_beside(role, &mut program, fields, data).await?;
    program.test_squares()?;
    let drawn = Drawn::new(&on.rid, received.common(3), attempts);
    let held = received.held(2);
    let mut dy: Vec<Fq> = Vec::new();
    for i in 0..held.len() {
        dy.extend_from_slice(&read_values::<Fq>(&held[i]));
    }
    drop(received);
    let mut live = Vec::with_capacity(drawn.live.len());
    for i in 0..drawn.live.len() {
        let c = drawn.live[i];
        live.push(cx.slice(COORDINATES * c..COORDINATES * (c + 1)));
    }
    let (live, circuit) = (program.concat(&live), Circuit::new(&mut program, attempts));
    let mut fields = drawn.fields();
    fields.push(Field::new(Route::Added, [Vector::values_q(LEN_K * attempts)]));
    let images = match key {
        Some(key) => images_of(key, &dy, &drawn.live),
        None => Vec::new(),
    };
    let mut data = entries_of(role.link(), &drawn, params, &points);
    data.push(write_values(&images));
    let received = reveal_beside(role, &mut program, fields, data).await?;
    audited(role, &coordinator, &drawn, &on, &dy, &received)?;
    let images: Vec<Fq> = received.values(3);
    drop(received);
    let revealed = circuit.run(role, &mut program, params, live, m).await?;
    let outputs = clearing!(outputs(&program, &points, &drawn.live, &images, &dy, &revealed, attempts));
    Ok((program, points, outputs))
}

/// What a party keeps past the commit point, from the attempts that are not void.
fn outputs(
    program: &Program,
    points: &Points,
    live: &[usize],
    images: &[Fq],
    dy: &[Fq],
    revealed: &[Revealed],
    attempts: usize,
) -> Outputs {
    let m = Secret::new(candidate(&points.kept, 2 * attempts).to_vec());
    let mut kept = Vec::with_capacity(revealed.len());
    for i in 0..revealed.len() {
        kept.push(Some(keep(program, points, live, images, dy, &revealed[i])));
    }
    Outputs { m, attempts: kept }
}

/// An attempt that is not void, as a party keeps it: its number, its revealed x less x hat, and its values.
fn keep(
    program: &Program,
    points: &Points,
    live: &[usize],
    images: &[Fq],
    dy: &[Fq],
    made: &Revealed,
) -> (usize, Vec<Fp>, Attempt) {
    let (number, c) = (made.number, live[made.number]);
    let (revealed, coin) =
        (program.revealed(made.nx..made.nx + COORDINATES), points.unmasked(program, &made.coin));
    let mut nx = points.plus(COORDINATES * c..COORDINATES * (c + 1), revealed);
    ntt::forward_each(&mut nx);
    let u = points.unmasked(program, &made.u);
    let mut gate = Secret::new(Vec::with_capacity(nx.len() + u.len()));
    gate.extend_from_slice(&nx);
    gate.extend_from_slice(&u);
    let image = images[LEN_K * number..][..LEN_K].to_vec();
    let z = candidate(dy, c);
    let z = z[..if z.len() < LEN_L { z.len() } else { LEN_L }].to_vec();
    let mq = Secret::new(candidate(&points.kept_q, c).to_vec());
    (number, revealed.to_vec(), Attempt { image, z, gate, coin, mq })
}

/// The share of s less the share of s hat, over the shorter of the two.
fn less(share: &[Fp], m: &[Fp]) -> Secret<Vec<Fp>> {
    let count = if share.len() < m.len() { share.len() } else { m.len() };
    let mut points = Secret::new(Vec::with_capacity(count));
    for k in 0..count {
        points.push(share[k] - m[k]);
    }
    points
}

/// The values of a share past index `first`.
fn past(share: &[Fp], first: usize) -> Secret<Vec<Fp>> {
    Secret::new(if share.len() > first { share[first..].to_vec() } else { Vec::new() })
}

/// The key's entry (Algorithm 6). After passing the commit point a party opens s tilde = s less s hat by
/// OpenLong. It returns the attempts of the batch, beside its shares of Gamma and of s1 modulo q.
async fn load<P: Opener>(
    role: &mut P,
    key: PublicKey,
    params: Params,
    share: Secret<Vec<Fp>>,
    sq: Secret<Vec<Fq>>,
    outputs: Outputs,
) -> Result<Attempts, End> {
    let Outputs { m, attempts: mut made } = outputs;
    let points = clearing!(twice!(less(&share, &m)));
    let gm = clearing!(past(&share, COORDINATES));
    drop((share, m));
    let mut slots = spread_and_list(role, [Name::Load, Name::Loaded], points, COORDINATES).await?;
    // The second round gives s tilde. Each attempt completes its public nonce part and w^pub with the
    // rounding of its revealed x less x hat, and the batch is ready.
    ntt::forward_each(&mut slots);
    let mut attempts = Vec::new();
    for i in 0..made.len() {
        if let Some((number, revealed, mut own)) = made[i].take() {
            let y = rounded(&params, &revealed, &vec![0; COORDINATES]);
            add_into(&mut own.image, &image(&key, &y));
            add_into(&mut own.z, &y);
            attempts.truncate(number);
            while attempts.len() < number {
                attempts.push(None);
            }
            attempts.push(Some(Box::new(own)));
        }
    }
    Ok(Attempts::new(Entered { table: OffsetTable::new(key.matrix()), key, params, slots, gm, sq }, attempts))
}

/// The fields of round 1: the nonces, and the hashes of the rounding parties' dither seeds, one for each
/// candidate.
fn first(kind: Kind, attempts: usize) -> Vec<Field> {
    let mut fields = Vec::with_capacity(2);
    fields.push(rounds::nonces());
    fields.push(
        Field::new(Route::Told, [Vector::bytes(TOLD * candidates(kind, attempts))]).from(Side::Rounders),
    );
    fields
}

/// The bytes of a dealer's two entries in the deal of a plain batch on these parties.
pub fn deal_bytes(quorum: &Quorum, attempts: usize) -> usize {
    let fields = Sizes::batch(attempts).deals().fields(quorum);
    let mut bytes = 0;
    for i in 0..fields.len() {
        bytes += len(&fields[i].sent_in(quorum, 0));
    }
    bytes
}

/// Whether the deal of a batch fits the cap of Test::TaskForm, 2^24 bytes. The deal grows with the parties
/// beyond the dealers, and no key generation or resharing comes near the cap. In a packed batch the deal is
/// one field, whose entry at the last party of S is the longest.
pub fn carried(task: &Task, committee: &Committee) -> bool {
    let quorum = Quorum::of(task, committee, None);
    let bytes = if task.kind == Kind::Packed {
        crate::packed::deal::entry_bytes(&quorum, task.attempts as usize)
    } else {
        deal_bytes(&quorum, task.attempts as usize)
    };
    bytes <= 1 << 24
}

/// The hashes of the dither seeds, each seed of RUN_KEY bytes, bound to the nonce, the party and the seed's
/// number.
fn seed_hashes(seeds: &[u8], nonce: &[u8], party: u16) -> Vec<u8> {
    let (mut hashes, mut at, mut c) = (Vec::new(), 0, 0);
    while at < seeds.len() {
        let end = if at + RUN_KEY < seeds.len() { at + RUN_KEY } else { seeds.len() };
        hashes.extend_from_slice(&seed_hash(&seeds[at..end], nonce, party, c));
        (at, c) = (end, c + 1);
    }
    hashes
}

/// The rounds of a batch before its commit point at a party, on its nonce and dither seeds: 1 to 16 in a
/// plain batch, and 1 to 17 in a packed batch, whose check opens in round 17.
async fn checked(
    link: &mut Link,
    task: &Task,
    params: &Params,
    nonce: Vec<u8>,
    seeds: Secret<Vec<u8>>,
) -> Result<Outputs, End> {
    let hashes = clearing!(seed_hashes(&seeds, &nonce, link.quorum.number(link.place)));
    let mut data = Vec::with_capacity(2);
    data.push(nonce);
    data.push(hashes);
    link.open(task, first(task.kind, task.attempts as usize), data).await?;
    link.key_run();
    link.may_disclose(seeds);
    if task.kind == Kind::Packed {
        return crate::packed::prepare::prepare_packed(
            link,
            task.attempts as usize,
            params,
            None,
            None::<&PublicKey>,
        )
        .await;
    }
    let (program, points, outputs) = early(link, task.attempts as usize, params, None, None).await?;
    check::run(link, program, points).await?;
    Ok(outputs)
}

/// A batch at a party, at its link's place in S. The link holds the pairwise keys of the batch's parties, and
/// the stored share's own copies of the keys are dropped unread. A helper of a packed batch ends at the
/// commit point with its last message and keeps nothing.
pub async fn prepare_on(link: &mut Link, task: &Task, mut key_share: KeyShare) -> Result<Prepared, End> {
    // The link holds the pairwise keys of this batch's parties alone, so the stored share's keys for all
    // parties are dropped before any round.
    drop(core::mem::take(&mut key_share.keys));
    let params = params::named(key_share.committee.params()).ok_or(End::NoRun)?;
    let mut fresh = link.line.fresh(FOR_BATCH)?;
    let nonce = prep::nonce(&mut fresh);
    let mut seeds =
        Secret::new(vec![0; RUN_KEY * seeds_of(&link.quorum, link.place, task.attempts as usize)]);
    clearing!(fresh.fill(&mut seeds));
    drop(fresh);
    let outputs = checked(link, task, &params, nonce, seeds).await?;
    if link.quorum.is_helper(link.place) {
        drop((outputs, key_share));
        return Ok(Prepared::Helped(link.commit_last()?));
    }
    link.commit().await?;
    let KeyShare { name, key, share, share_q, .. } = key_share;
    let attempts = load(link, key, params, share, share_q, outputs).await?;
    Ok(Prepared::Ready(Box::new(Ready { base: link.base(), key_share: name, attempts })))
}

/// The coordinator's replay of the party at its link's place (step 3 of Algorithm 10), on the nonce that it
/// listed and the seeds that it disclosed.
pub async fn replayed_on(
    link: &mut Link,
    task: &Task,
    params: usize,
    nonce: Vec<u8>,
    seeds: Secret<Vec<u8>>,
) -> Result<(), End> {
    let params = params::named(params).ok_or(End::NoRun)?;
    checked(link, task, &params, nonce, seeds).await?;
    Ok(())
}

/// The coordinator's side of a batch, on its relay. It returns the run identifier, the transcript hash after
/// the key's entry and the attempts.
pub async fn carry_on(
    relay: &mut Relay,
    task: &Task,
    committee: &Committee,
    key: PublicKey,
    fresh: [Digest; 2],
) -> Result<Finished, End> {
    let params = params::named(committee.params()).ok_or(End::NoRun)?;
    let first = relay.open(task, first(task.kind, task.attempts as usize)).await?;
    let coordinator = Some(CoordinatorPart { fresh, first });
    let outputs = if task.kind == Kind::Packed {
        crate::packed::prepare::prepare_packed(
            relay,
            task.attempts as usize,
            &params,
            coordinator,
            Some(&key),
        )
        .await?
    } else {
        let (program, _, outputs) =
            early(relay, task.attempts as usize, &params, coordinator, Some(&key)).await?;
        check::follow(relay, program).await?;
        outputs
    };
    relay.commit().await?;
    let attempts = load(relay, key, params, Default::default(), Default::default(), outputs).await?;
    Ok(Finished::Batch(relay.rid, relay.digest, attempts))
}
