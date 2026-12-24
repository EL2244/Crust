//! The protocol between T' >= T signers and an untrusted coordinator (proofs/glaze.md, Protocol), as values with calls
//! from bytes to bytes. A signer keeps a pool for one signer set: it commits to the values fixed before the toss of
//! every attempt, joins the toss, and then, block by block, commits to nonces, reveals once the message is approved,
//! scores, proves its score on the attempt that the coordinator names, and answers with a masked response.
//!
//! The exponential, the link's masks and their MACs come from the engine of glaze-engine, or from the tests' dealer.
//! After the toss the signers open the links and check their MACs (module link) before any block is used.
use crate::centred::Name;
use crate::comb;
use crate::draw;
use crate::draw::Draw;
use crate::fips;
use crate::key::Tested;
use crate::latent;
use crate::latent::Fixed;
use crate::latent::Latent;
use crate::latent::Toss;
use crate::link;
use crate::link::F3;
use crate::list;
use crate::list::List;
use crate::nonce;
use crate::nonce::Nonce;
use crate::nonce::Samplers;
use crate::params::Derived;
use crate::params::P;
use crate::params::Q;
use crate::params::Row;
use crate::ring;
use crate::ring::Int;
use crate::ring::N;
use crate::rotation::Rotation;
use crate::score;
use crate::steer;
use crate::steer::Pick;
use crate::tables;
use crate::tree;
use crate::tree::Digest;
use crate::tree::Tree;
#[cfg(not(lean))]
use crate::wiped::Wiped;
use glaze_proof::Fp;
use glaze_proof::Pre;
use glaze_proof::Statement;
use mldsa::keccak::Xof;
use mldsa::ring as modq;
#[cfg(lean)]
use std::boxed::Box as Wiped;
use std::sync::Arc;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a call on secrets overwrites when it ends; gauss goes deeper and wipes its own frames.
const DEPTH: usize = 1 << 17;

/// Why a step refuses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// Bytes do not decode, or have the wrong length.
    Malformed,
    /// The coordinator changed or dropped this party's own message, or sent a request that does not fit the state.
    Coordinator,
    /// A value from party j fails a test. The name is no evidence against the party: the coordinator relays.
    Party(usize),
    /// A test failed that names nobody.
    Nobody,
    /// The signer's key does not belong to the group, was tested under another row, or has another scale, a zero or
    /// repeated pair key or a share that does not fit its rest, or its coins were made for another party, key or row.
    Key,
}

/// The digest that names a group's key in a signer's key and coins: H_glaze/pool-group of the encoded public key, as the
/// engine's request names it.
pub fn group_digest(g: &Group) -> [u8; 64] {
    key_name(&g.public)
}

/// The same, from the public key.
pub fn key_name(public: &fips::Public) -> [u8; 64] {
    digest("glaze/pool-group", &[&public.pk])
}

/// What all parties and the coordinator share about a key. Only the calls of [crate::dealer] make it. Its parts can be
/// read, and changed only under the feature testing.
pub struct Group {
    pub(crate) row: Row,
    pub(crate) derived: Derived,
    pub(crate) public: fips::Public,
    pub(crate) steering: steer::Table,
    pub(crate) samplers: Samplers,
    pub(crate) proof: glaze_proof::Params,
    pub(crate) per_block: usize,
    pub(crate) centre: Option<Vec<Int>>,
    pub(crate) name: Option<Name>,
}

impl Group {
    /// The row.
    pub fn row(&self) -> &Row {
        &self.row
    }

    /// Its numbers.
    pub fn derived(&self) -> &Derived {
        &self.derived
    }

    /// The public key, with t0.
    pub fn public(&self) -> &fips::Public {
        &self.public
    }

    /// The tables of steering.
    pub fn steering(&self) -> &steer::Table {
        &self.steering
    }

    /// The samplers of the nonce.
    pub fn samplers(&self) -> &Samplers {
        &self.samplers
    }

    /// The parameters of the argument.
    pub fn proof(&self) -> &glaze_proof::Params {
        &self.proof
    }

    /// Attempts in a block.
    pub fn per_block(&self) -> usize {
        self.per_block
    }

    /// u_0 of a recentred key (proofs/glaze.md, Key), l + k polynomials: the key is s - u_0, and the coordinator takes
    /// c u_0 off the summed response. None for a key that is the sum of the shares.
    pub fn centre(&self) -> &Option<Vec<Int>> {
        &self.centre
    }

    /// The steering name of the file behind the tables, on a centred row.
    pub fn name(&self) -> Option<Name> {
        self.name
    }
}

/// One doc test for each field of a group, which must not compile.
#[cfg(doctest)]
mod private {
    macro_rules! fields {
        ($($name:ident)*) => {$(
            #[doc = concat!("```compile_fail\nfn f(g: &glaze::session::Group) { let _ = &g.", stringify!($name), "; }\n```")]
            mod $name {}
        )*};
    }
    fields!(row derived public steering samplers proof per_block centre name);
}

/// The parts of a group, for tests that change them.
#[cfg(feature = "testing")]
#[allow(missing_docs)]
pub struct Parts<'a> {
    pub row: &'a mut Row,
    pub derived: &'a mut Derived,
    pub public: &'a mut fips::Public,
    pub steering: &'a mut steer::Table,
    pub samplers: &'a mut Samplers,
    pub proof: &'a mut glaze_proof::Params,
    pub per_block: &'a mut usize,
    pub centre: &'a mut Option<Vec<Int>>,
    pub name: &'a mut Option<Name>,
}

#[cfg(feature = "testing")]
impl Group {
    /// The parts, to be changed.
    pub fn parts(&mut self) -> Parts<'_> {
        let Group { row, derived, public, steering, samplers, proof, per_block, centre, name } = self;
        Parts { row, derived, public, steering, samplers, proof, per_block, centre, name }
    }
}

/// A signer's key: its number, its share (l + k polynomials on a scale), its tested rest, and a key with each other
/// party.
pub struct Key {
    /// The party's number, from 0.
    pub id: usize,
    /// The share, times the scale.
    pub share: Vec<Int>,
    /// The scale of the share: the response takes c share / scale mod q.
    pub scale: i64,
    /// What the key check gave.
    pub tested: Box<Tested>,
    /// The pair keys, by party. The own entry is the own key, which no other party holds and each draw hashes.
    pub pairs: Vec<[u8; 32]>,
    /// The signer set that the share and the rest belong to, in increasing order; a pool for another set is refused.
    pub set: Vec<usize>,
    /// The digest of the public key that the share belongs to (group_digest); a pool of another group is refused.
    pub group: [u8; 64],
    /// The rows and sets that the key may sign at, for a key with a centred row. In a box, None leaves no byte unset.
    pub list: Option<Box<List>>,
}

/// 1 if two keys are equal, and 0 if not, in fixed time.
pub(crate) fn equal_keys(a: &[u8; 32], b: &[u8; 32]) -> u8 {
    let mut differ = 0u8;
    for i in 0..32 {
        differ |= a[i] ^ b[i];
    }
    (differ == 0) as u8
}

/// 1 if key is the pair key of one of the first count members of the set other than me.
fn repeats(pairs: &[[u8; 32]], set: &[usize], me: usize, count: usize, key: &[u8; 32]) -> u8 {
    let mut found = 0u8;
    for j in 0..count {
        if set[j] != me && set[j] < pairs.len() {
            found |= equal_keys(&pairs[set[j]], key);
        }
    }
    found
}

/// Whether the pair keys of me with the other members of the set are not zero and all differ. The verdict is opened.
pub fn pairs_apart(pairs: &[[u8; 32]], set: &[usize], me: usize) -> bool {
    let mut weak = 0u8;
    for i in 0..set.len() {
        if set[i] != me && set[i] < pairs.len() {
            weak |= equal_keys(&pairs[set[i]], &[0; 32]) | repeats(pairs, set, me, i, &pairs[set[i]]);
        }
    }
    ct::open(weak == 0)
}

/// Whether me has an own key that is not zero and differs from each pair key. The verdict is opened.
pub fn own_apart(pairs: &[[u8; 32]], me: usize) -> bool {
    if me >= pairs.len() {
        return false;
    }
    let mut weak = equal_keys(&pairs[me], &[0; 32]);
    for j in 0..pairs.len() {
        if j != me {
            weak |= equal_keys(&pairs[j], &pairs[me]);
        }
    }
    ct::open(weak == 0)
}

/// Whether the share lies below 2^40, is the rest at N = T, and is zero if the rest is. The verdict is opened.
fn share_fits(row: &Row, key: &Key) -> bool {
    let (share, rest) = (&key.share, &key.tested.rest.x);
    if share.len() != rest.len() {
        return false;
    }
    let other = (row.n == row.t) & (list::differences(share, rest) != 0);
    ct::open(!(list::long(share) | other | list::bare(share, rest)))
}

/// The steps that draw, as the hedge names them. All but Prove take fresh bytes.
pub mod step {
    /// A session of the engine.
    pub const ENGINE: u8 = 0;
    /// Pool1.
    pub const START: u8 = 1;
    /// Pool5.
    pub const CHECK: u8 = 2;
    /// Commit.
    pub const COMMIT: u8 = 3;
    /// Score.
    pub const SCORE: u8 = 4;
    /// Prove.
    pub const PROVE: u8 = 5;
}

/// The stream that stands for a call's fresh bytes: H_glaze/hedge of the own key, the key's name, the party, the step,
/// the request and these bytes. So bytes that others know give a secret seed. Pool1 and the engine refuse a key with
/// no own key.
pub fn hedge(key: &Key, step: u8, request: &[u8], fresh: &[u8]) -> Draw {
    let own = if key.id < key.pairs.len() { key.pairs[key.id] } else { [0; 32] };
    Draw::new("glaze/hedge", &[&own, &key.group, &(key.id as u16).to_le_bytes(), &[step], request, fresh])
}

/// Bytes of stack that are overwritten after a call that has held its seed.
const SEED: usize = 1 << 10;

/// The seed of a call of a pool, from its request and 32 fresh bytes, or zeros at Prove.
fn hedged(key: &Key, step: u8, request: &[u8], fresh: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    ct::wiped!(1 << 13, { Zeroizing::new(hedge(key, step, request, fresh).key()) })
}

/// What one signer holds of one attempt's coin, from the engine or a dealer: its shares of E and of the four masks
/// of the link, of the attempt's MAC key Delta in F_(P^3), and of the MACs Delta E and Delta mu_1..4. It is wiped when
/// it is dropped.
pub struct Coin {
    /// The share of E.
    pub e: Fp,
    /// The shares of mu.
    pub mu: [Fp; 4],
    /// The share of the MAC key, by its coordinates on 1, Y and Y^2.
    pub key: F3,
    /// The shares of the MACs of E and of mu_1..4, in that order.
    pub macs: [F3; 5],
}

/// One signer's coins for one pool, with what they were made for. Coins serve one pool alone, since two openings of
/// the links give a share of E away: the value cannot be copied, read or named anew, and take_coins consumes it.
pub struct Coins {
    pool: [u8; 32],
    set: Vec<usize>,
    party: usize,
    group: [u8; 64],
    chain: usize,
    far: u64,
    name: Option<Name>,
    shares: Vec<Coin>,
}

impl Coins {
    /// For the maker of the coins, the engine or a dealer: the pool id, the signer set, the party, the key's digest
    /// (group_digest), the chain's length, the value far (comb::far) and the steering name that it made them for, and
    /// the coins, attempt by attempt.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        pool: [u8; 32],
        set: Vec<usize>,
        party: usize,
        group: [u8; 64],
        chain: usize,
        far: u64,
        name: Option<Name>,
        shares: Vec<Coin>,
    ) -> Coins {
        Coins { pool, set, party, group, chain, far, name, shares }
    }

    /// The id of the pool that the coins serve.
    pub fn pool(&self) -> [u8; 32] {
        self.pool
    }

    /// For tests of the maker (feature lab): the coins themselves.
    #[cfg(feature = "lab")]
    pub fn shares_mut(&mut self) -> &mut [Coin] {
        &mut self.shares
    }
}

/// The shifts of the toss for a party and an attempt; its rotation is Rotation::expand(seed, party, attempt).
fn toss_of(seed: &Digest, party: usize, attempt: usize) -> Toss {
    let mut d =
        Draw::new("glaze/toss-out", &[seed, &(party as u64).to_le_bytes(), &(attempt as u64).to_le_bytes()]);
    Toss { shift: d.below(32) as usize, shift2: d.below(32) as usize }
}

/// lambda' of the link, from the toss.
fn link_challenge(seed: &Digest) -> [Fp; 4] {
    let mut d = Draw::new("glaze/link", &[seed]);
    [Fp::new(d.below(P)), Fp::new(d.below(P)), Fp::new(d.below(P)), Fp::new(d.below(P))]
}

fn digest(label: &str, parts: &[&[u8]]) -> Digest {
    draw::labelled(label, parts).digest64()
}

/// The inverse of a nonzero x mod q, by Fermat.
fn inverse_mod_q(x: i64) -> u32 {
    let (mut base, mut e, mut acc) = (modq::reduce_signed(x), modq::Q - 2, 1u32);
    while e > 0 {
        if e & 1 == 1 {
            acc = modq::mul(acc, base);
        }
        base = modq::mul(base, base);
        e >>= 1;
    }
    acc
}

/// The pad of the cells of one attempt of a block: 256 k values below 2^bits, under a hash that names pool, party and
/// block.
#[allow(clippy::too_many_arguments)]
fn cell_pad(
    pool: &[u8; 32],
    party: usize,
    block: usize,
    seed: &[u8; 32],
    attempt: usize,
    k: usize,
    bits: u32,
) -> Vec<u16> {
    let mut d = Draw::new(
        "glaze/cell-pad",
        &[
            pool,
            &(party as u16).to_le_bytes(),
            &(block as u16).to_le_bytes(),
            seed,
            &(attempt as u64).to_le_bytes(),
        ],
    );
    let mut out = Vec::with_capacity(k * 256);
    let mut b = [0u8; 2];
    for _ in 0..k * 256 {
        d.fill(&mut b);
        out.push(u16::from_le_bytes(b) & ((1u16 << bits) - 1));
    }
    out
}

/// The mask of a pair for one attempt: 256 l values mod q, each an 80-bit integer reduced mod q, in two halves of 40
/// bits and with no division.
fn pair_mask(key: &[u8; 32], content: &Digest, attempt: usize, l: usize) -> Vec<i64> {
    let mut d = Draw::new("glaze/mask", &[key, content, &(attempt as u64).to_le_bytes()]);
    let mut out = Vec::with_capacity(l * 256);
    let mut b = [0u8; 10];
    for _ in 0..l * 256 {
        d.fill(&mut b);
        let (mut low, mut high) = (0u64, 0u64);
        for i in 0..5 {
            low |= (b[i] as u64) << (8 * i);
            high |= (b[5 + i] as u64) << (8 * i);
        }
        out.push(modq::add(modq::mul(modq::reduce(high), modq::reduce(1 << 40)), modq::reduce(low)) as i64);
    }
    out
}

/// Packs values below 2^bits, little-endian bit order.
fn pack_bits(vals: &[u64], bits: u32, out: &mut Vec<u8>) {
    let mut acc: u128 = 0;
    let mut n = 0u32;
    for &v in vals {
        acc |= (v as u128) << n;
        n += bits;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
}

/// Unpacks count values of the given width; None unless the bytes are exactly that long.
fn unpack_bits(b: &[u8], bits: u32, count: usize) -> Option<Vec<u64>> {
    if b.len() != (count * bits as usize).div_ceil(8) {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let mut acc: u128 = 0;
    let mut n = 0u32;
    let mut at = 0;
    for _ in 0..count {
        while n < bits {
            acc |= (b[at] as u128) << n;
            at += 1;
            n += 8;
        }
        out.push((acc & ((1u128 << bits) - 1)) as u64);
        acc >>= bits;
        n -= bits;
    }
    // Bits past the last value must be zero.
    if acc != 0 {
        return None;
    }
    Some(out)
}

/// Bytes of a packed value of F_P.
pub const FP_BYTES: usize = 6;

fn put_fp(out: &mut Vec<u8>, x: Fp) {
    out.extend_from_slice(&x.to_u64().to_le_bytes()[..FP_BYTES]);
}

fn put_fps(out: &mut Vec<u8>, x: &[Fp]) {
    for i in 0..x.len() {
        put_fp(out, x[i]);
    }
}

fn put_digests(out: &mut Vec<u8>, x: &[Digest]) {
    for i in 0..x.len() {
        out.extend_from_slice(&x[i]);
    }
}

/// A reader that refuses reads past the end.
struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn new(b: &'a [u8]) -> Reader<'a> {
        Reader { b, at: 0 }
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], Abort> {
        if self.b.len() - self.at < n {
            return Err(Abort::Malformed);
        }
        let s = &self.b[self.at..self.at + n];
        self.at += n;
        Ok(s)
    }
    fn array<const K: usize>(&mut self) -> Result<[u8; K], Abort> {
        let mut a = [0u8; K];
        a.copy_from_slice(self.take(K)?);
        Ok(a)
    }
    fn u16(&mut self) -> Result<u16, Abort> {
        Ok(u16::from_le_bytes(self.array::<2>()?))
    }
    fn u32(&mut self) -> Result<u32, Abort> {
        Ok(u32::from_le_bytes(self.array::<4>()?))
    }
    /// n strings of K bytes.
    fn arrays<const K: usize>(&mut self, n: usize) -> Result<Vec<[u8; K]>, Abort> {
        let b = self.take(n * K)?;
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let mut a = [0u8; K];
            a.copy_from_slice(&b[i * K..(i + 1) * K]);
            out.push(a);
        }
        Ok(out)
    }
    /// n numbers of parties.
    fn parties(&mut self, n: usize) -> Result<Vec<usize>, Abort> {
        let all = self.arrays::<2>(n)?;
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(u16::from_le_bytes(all[i]) as usize);
        }
        Ok(out)
    }
    /// n values of F_P.
    fn fps(&mut self, n: usize) -> Result<Vec<Fp>, Abort> {
        let b = self.take(n * FP_BYTES)?;
        let mut out = Vec::with_capacity(n);
        let mut below = true;
        for i in 0..n {
            let mut a = [0u8; 8];
            a[..FP_BYTES].copy_from_slice(&b[i * FP_BYTES..(i + 1) * FP_BYTES]);
            let x = u64::from_le_bytes(a);
            below &= x < P;
            out.push(Fp::new(x));
        }
        if below { Ok(out) } else { Err(Abort::Malformed) }
    }
    fn done(&self) -> Result<(), Abort> {
        if self.at == self.b.len() { Ok(()) } else { Err(Abort::Malformed) }
    }
}

impl Group {
    /// Bytes of the packed cells of one attempt: 256 k values of cell_bits bits (1,920 at ML-DSA-65 with 10 bits,
    /// 2,816 at ML-DSA-87 with 11).
    pub fn cells_bytes(&self) -> usize {
        self.row.format.k() * 256 * self.row.cell_bits as usize / 8
    }

    /// Bytes of a packed response: 256 l values of 23 bits (3,680 at ML-DSA-65, 5,152 at ML-DSA-87).
    pub fn response_bytes(&self) -> usize {
        self.row.format.l() * 256 * 23 / 8
    }
}

/// The values of one attempt after its block is committed.
struct Drawn {
    latent: Latent,
    nonce: Nonce,
}

/// A block that is bound to one content.
struct Bound {
    content: Digest,
    mu: [u8; 64],
    sums: Vec<u8>,
    cms: Vec<Digest>,
    picks: Vec<Option<Box<Pick>>>,
    scores: Vec<Fp>,
}

/// The phase of one block.
enum Block {
    Fresh,
    Committed {
        drawn: Vec<Drawn>,
        pad_seed: Zeroizing<[u8; 32]>,
        cm: Digest,
    },
    Bound {
        drawn: Vec<Drawn>,
        bound: Bound,
    },
    /// Only the nonce of the proved attempt stays, with the share of its link that the proof sent.
    Proved {
        y: Zeroizing<Vec<Int>>,
        links: [Fp; 4],
        bound: Bound,
        attempt: usize,
        sent: Vec<Fp>,
    },
    Used,
}

/// A pool: the values of every attempt for one signer set, fixed before the toss.
struct Pool {
    id: [u8; 32],
    set: Vec<usize>,
    place: usize,
    blocks: usize,
    coins: Vec<Coin>,
    fixed: Vec<Fixed>,
    block_seeds: Zeroizing<Vec<[u8; 32]>>,
    block_digests: Vec<Digest>,
    salts: Zeroizing<Vec<Vec<u8>>>,
    tree: Tree,
    toss_secret: [u8; 32],
    toss_commit: Digest,
    check_secret: [u8; 32],
    check_commit: Digest,
    roots: Vec<Digest>,
    toss_commits: Vec<Digest>,
    check_commits: Vec<Digest>,
    link: Link,
    /// The toss seed, lambda' and the opened links, once the MAC check has passed.
    toss: Option<Checked>,
    state: Vec<Block>,
}

/// What a pool keeps of the toss once its MAC check has passed.
struct Checked {
    seed: Digest,
    lambda: [Fp; 4],
    links: Vec<[Fp; 4]>,
}

/// Where a pool stands from its start to its MAC check. Each step moves it on once, and never back.
enum Link {
    /// Started; the list of roots and commitments has not yet come back.
    Started,
    /// The own entries of the list are tested and the toss secret is sent.
    Echoed,
    /// The toss is made and this signer's shares of the links are sent.
    Tossed { seed: Digest, lambda: [Fp; 4], sent: Vec<[Fp; 4]> },
    /// The links are open and the check secret is sent.
    Opened { seed: Digest, lambda: [Fp; 4], links: Vec<[Fp; 4]> },
    /// The check share is committed.
    Committed {
        seed: Digest,
        lambda: [Fp; 4],
        links: Vec<[Fp; 4]>,
        share: F3,
        salt: [u8; 32],
        commit: Digest,
    },
    /// The commitments have come back and the opening is sent.
    Settling { seed: Digest, lambda: [Fp; 4], links: Vec<[Fp; 4]>, commits: Vec<Digest> },
    /// The check passed; the pool's values are in toss.
    Ready,
}

/// One signer. The fields of its coins and of its pool lie in two blocks that are wiped whole when they are freed.
pub struct Signer {
    group: Arc<Group>,
    key: Key,
    coins: Option<Wiped<Coins>>,
    pool: Option<Wiped<Pool>>,
    /// The id of the last pool started, which a new pool may not repeat.
    last_pool: Option<[u8; 32]>,
    /// Units that a cheating signer adds to its scores, in tests.
    #[cfg(feature = "lab")]
    shift: i64,
}

impl Drop for Key {
    fn drop(&mut self) {
        self.share.zeroize();
        self.pairs.zeroize();
    }
}

impl Zeroize for Coin {
    fn zeroize(&mut self) {
        self.e.zeroize();
        self.mu.zeroize();
        self.key.zeroize();
        self.macs.zeroize();
    }
}

impl Drop for Coin {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl Pool {
    /// The refusal of a value at this place that misses its commitment. It names the signer there, unless the place is
    /// the own one, whose value only the coordinator can have changed.
    fn blame(&self, place: usize) -> Abort {
        if place == self.place { Abort::Coordinator } else { Abort::Party(self.set[place]) }
    }

    /// Wipes what the pool fixed for a block before the toss: directions, indices, coins, salts and the mask seed.
    /// Called when Prove takes the block, whether or not it gives a proof, and when the block is retired.
    fn wipe(&mut self, b: usize, per_block: usize) {
        for k in b * per_block..(b + 1) * per_block {
            self.fixed[k].zeroize();
            self.coins[k].zeroize();
            self.salts[k].zeroize();
        }
        self.block_seeds[b].zeroize();
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        self.toss_secret.zeroize();
        self.check_secret.zeroize();
        if let Link::Committed { share, salt, .. } = &mut self.link {
            share.zeroize();
            salt.zeroize();
        }
        // The unset bytes of a block can hold old bytes of the stack. The translation to Lean has no such bytes.
        #[cfg(not(lean))]
        {
            self.state.clear();
            self.state.spare_capacity_mut().zeroize();
        }
    }
}

/// The context of a block in the argument: pool, party and block.
fn block_context(pool: &[u8; 32], party: usize, block: usize) -> Vec<u8> {
    let mut c = pool.to_vec();
    c.extend_from_slice(&(party as u16).to_le_bytes());
    c.extend_from_slice(&(block as u16).to_le_bytes());
    c
}

/// The proof of an attempt.
#[cfg(not(feature = "lab"))]
fn argue(
    g: &Group,
    _shift: i64,
    st: &Statement,
    pre: &Pre,
    radius: u32,
    block: &[u8; 32],
    seed: &[u8; 32],
) -> Result<Vec<u8>, glaze_proof::Fail> {
    glaze_proof::prove(&g.proof, st, pre, radius, block, seed)
}

/// The proof of an attempt; a signer that cheats (feature lab) proves from its true score.
#[cfg(feature = "lab")]
fn argue(
    g: &Group,
    shift: i64,
    st: &Statement,
    pre: &Pre,
    radius: u32,
    block: &[u8; 32],
    seed: &[u8; 32],
) -> Result<Vec<u8>, glaze_proof::Fail> {
    if shift == 0 {
        return glaze_proof::prove(&g.proof, st, pre, radius, block, seed);
    }
    let honest = st.sent - Fp::from_i64(shift);
    let cheat = glaze_proof::proof::Cheat { sent_for_witness: Some(honest), ..Default::default() };
    glaze_proof::proof::prove_cheating(&g.proof, st, pre, radius, block, seed, &cheat)
}

/// The witness fixed before the toss for one attempt.
fn pre_of(f: &Fixed, tested: &Tested, coin: &Coin) -> Pre {
    let mut a = [0i32; 257];
    for t in 0..257 {
        a[t] = f.a[t] as i32;
    }
    let mut kappa = [0i32; 128];
    for t in 0..128 {
        kappa[t] = tested.kappa[t] as i32;
    }
    Pre { a, kappa, index: f.j as u8, index_top: f.j2 as u8, e: coin.e, mu: coin.mu }
}

/// What a party's proof for attempt k of block b reads of the pool and the toss.
struct Public {
    party: [u8; 2],
    attempt: u64,
    challenge: [i8; 256],
    rotation: Vec<i16>,
    shifts: [u8; 2],
    link: [Fp; 4],
    context: Vec<u8>,
}

/// What the party claims in its reply to Prove.
struct Claimed<'a> {
    content: &'a Digest,
    sent: Fp,
    links: [Fp; 4],
    block: &'a Digest,
    opened: &'a [Fp],
}

impl Public {
    fn new(g: &Group, pool: &[u8; 32], toss: &Checked, party: usize, b: usize, k: usize, c: &Int) -> Public {
        let gk = b * g.per_block + k;
        let shifts = toss_of(&toss.seed, party, gk);
        Public {
            party: (party as u16).to_le_bytes(),
            attempt: gk as u64,
            challenge: challenge_i8(c),
            rotation: Rotation::expand(&toss.seed, party, gk).rounded(),
            shifts: [shifts.shift as u8, shifts.shift2 as u8],
            link: toss.lambda,
            context: block_context(pool, party, b),
        }
    }
}

/// The public input of a party's proof, from the group, a Public and a Claimed.
macro_rules! statement {
    ($g:expr, $public:expr, $claimed:expr) => {
        Statement {
            party: &$public.party,
            content: $claimed.content,
            attempt: $public.attempt,
            challenge: &$public.challenge,
            rotation: &$public.rotation,
            shifts: $public.shifts,
            low: &tables::LOW,
            high: &tables::HIGH,
            link_challenge: $public.link,
            sent: $claimed.sent,
            links: $claimed.links,
            b_scaled: $g.derived.b as u64,
            half_b2: Fp::from_i64($g.derived.half_b2_units),
            multiplier: $g.derived.m0 as u64,
            block_context: &$public.context,
            block: $claimed.block,
            opened: $claimed.opened,
        }
    };
}

fn challenge_i8(c: &Int) -> [i8; 256] {
    let mut out = [0i8; 256];
    for i in 0..256 {
        out[i] = c[i] as i8;
    }
    out
}

impl Signer {
    /// A signer on its key. Pool1 tests that the key belongs to the group.
    pub fn new(group: Arc<Group>, key: Key) -> Signer {
        Signer {
            group,
            key,
            coins: None,
            pool: None,
            last_pool: None,
            #[cfg(feature = "lab")]
            shift: 0,
        }
    }

    /// For tests of soundness (feature lab): the signer adds this many units to each score it sends, and proves as a
    /// cheater would, with its witness made from the true score.
    #[cfg(feature = "lab")]
    pub fn cheat_by(&mut self, units: i64) {
        self.shift = units;
    }

    /// The units that the signer adds to each score: none, but for a cheater in tests.
    fn shift(&self) -> i64 {
        #[cfg(feature = "lab")]
        return self.shift;
        #[cfg(not(feature = "lab"))]
        0
    }

    /// The signer's key, which the engine's session for each further pool reads.
    pub fn key(&self) -> &Key {
        &self.key
    }

    /// Takes this signer's coins for a pool, from the engine or a dealer, out of band. Coins that it held before are
    /// wiped. Pool1 uses them up, and refuses coins made for another pool, set, party, key or row.
    pub fn take_coins(&mut self, coins: Coins) {
        self.coins = Some(Wiped::new(coins));
    }

    /// Retires a block of the pool that the caller will not use, such as one with no passing attempt: the block is
    /// Used from now on, and its nonces, latents and coins are wiped.
    pub fn retire(&mut self, block: usize) -> Result<(), Abort> {
        match &mut self.pool {
            Some(p) => p.retire(&self.group, block),
            None => Err(Abort::Coordinator),
        }
    }

    /// Whether the key belongs to the group: dealt under its public key, tested under its row, and of its lengths.
    fn key_fits(&self) -> bool {
        let (g, key) = (&self.group, &self.key);
        let polys = g.row.format.l() + g.row.format.k();
        // (B6) A key with a list signs at its listed rows and sets, and a centred row has its file.
        key.group == group_digest(g)
            && listed(&key.list, &g.row, &key.set)
            && key.tested.row == g.row.number
            && g.name.is_some() == g.row.centred()
            && key.tested.wide == crate::key::three_variances(&g.derived)[1]
            && key.tested.variances == crate::key::draw_variances(&g.derived)
            && key.tested.bound == (g.derived.m0, g.derived.b)
            && key.tested.l == g.row.format.l()
            && key.tested.rest.x.len() == polys
            && key.share.len() == polys
            && key.pairs.len() == g.row.n
            && key.scale == key.tested.rest.scale
            && key.scale > 0
            && key.scale < Q
    }

    /// Whether the signer holds coins for this pool, set and count of attempts, made for its key and row.
    fn coins_fit(&self, id: &[u8; 32], count: usize) -> Result<(), Abort> {
        let g = &self.group;
        let held = match &self.coins {
            Some(held) => held,
            None => return Err(Abort::Coordinator),
        };
        // The coins name the party, the key, the chain, the value far and (B5) the file that they were made for.
        let far = comb::far(g.derived.level, g.derived.window);
        if held.party != self.key.id
            || held.group != self.key.group
            || held.chain != g.row.chain
            || held.far != far
            || held.name != g.name
        {
            return Err(Abort::Key);
        }
        if held.pool != *id
            || held.set != self.key.set
            || held.shares.len() != count
            || count == 0
            || self.last_pool == Some(*id)
        {
            return Err(Abort::Coordinator);
        }
        Ok(())
    }

    /// Pool, round 1. Request: pool id (32), the size T' of the signer set (2), the signer set (2 each), blocks (2).
    /// Reply: the root over the pool's commitments (64), a commitment to the toss (64) and a commitment to the check's
    /// toss (64). The size must be the row's number of signers. The own key and the share are tested first.
    pub fn pool_start(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(SEED, {
            if !own_apart(&self.key.pairs, self.key.id) || !share_fits(&self.group.row, &self.key) {
                return Err(Abort::Key);
            }
            let seed = hedged(&self.key, step::START, msg, fresh);
            self.pool_start_on(msg, &seed)
        })
    }

    fn pool_start_on(&mut self, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, { self.start(msg, seed) })
    }

    fn start(&mut self, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(msg);
        let id = r.array::<32>()?;
        let t = r.u16()? as usize;
        if t != self.group.row.signers {
            return Err(Abort::Malformed);
        }
        let set = r.parties(t)?;
        let blocks = r.u16()? as usize;
        r.done()?;
        if !rising_below(&set, self.group.row.n) {
            return Err(Abort::Malformed);
        }
        // (V1) The key's share and rest are for one signer set; a pool for another is refused.
        if set != self.key.set {
            return Err(Abort::Coordinator);
        }
        // A key signs in its own group alone, and under the row that tested it.
        if !self.key_fits() {
            return Err(Abort::Key);
        }
        // Another scale or weak pair keys would pass all steps and show the share.
        if self.key.scale != list::scale(&self.group.row) {
            return Err(Abort::Key);
        }
        if !pairs_apart(&self.key.pairs, &self.key.set, self.key.id) {
            return Err(Abort::Key);
        }
        let place = place_of(&set, self.key.id);
        if place == t {
            return Err(Abort::Coordinator);
        }
        self.coins_fit(&id, blocks * self.group.per_block)?;
        // From here the coins are used up, whatever follows.
        let coins = match self.coins.take() {
            #[cfg(not(lean))]
            Some(held) => held.into_inner().shares,
            #[cfg(lean)]
            Some(held) => held.shares,
            None => return Err(Abort::Coordinator),
        };
        let pool = Pool::new(&self.group, &self.key, id, set, place, blocks, coins, seed)?;
        let mut out = pool.tree.root().to_vec();
        out.extend_from_slice(&pool.toss_commit);
        out.extend_from_slice(&pool.check_commit);
        self.last_pool = Some(id);
        self.pool = Some(Wiped::new(pool));
        Ok(out)
    }

    /// Pool, round 2. Request: every signer's root and two toss commitments (192 each). Reply: the toss's secret (32).
    pub fn pool_echo(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.pool {
            Some(p) => p.echo(msg),
            None => Err(Abort::Coordinator),
        }
    }

    /// Pool, round 3. Request: every signer's toss secret (32 each). Reply: this signer's shares of the links
    /// l_k = mu_k + lambda' E_k of every attempt (four values each).
    pub fn pool_toss(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) => p.toss(&self.group, msg),
                None => Err(Abort::Coordinator),
            }
        })
    }

    /// Pool, round 4. Request: the opened links of every attempt (four values each), which the coordinator sums from
    /// the signers' shares. Reply: the secret of the check's toss (32). A false or uneven sum fails the MAC check.
    pub fn pool_link(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.pool {
            Some(p) => p.open_links(msg),
            None => Err(Abort::Coordinator),
        }
    }

    /// Pool, round 5. Request: every signer's secret of the check's toss (32 each). Reply: a commitment to this
    /// signer's check share (64).
    pub fn pool_check(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(SEED, {
            let seed = hedged(&self.key, step::CHECK, msg, fresh);
            self.pool_check_on(msg, &seed)
        })
    }

    fn pool_check_on(&mut self, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) => p.check(&self.key, msg, seed),
                None => Err(Abort::Coordinator),
            }
        })
    }

    /// Pool, round 6. Request: every signer's commitment to its check share (64 each). Reply: the share (18) and
    /// the salt of its commitment (32).
    pub fn pool_settle(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.pool {
            Some(p) => p.settle(msg),
            None => Err(Abort::Coordinator),
        }
    }

    /// Pool, delivery. Message: every signer's check share and salt (50 each). One that misses its commitment
    /// names its signer, unless it is this signer's own; a sum other than 0 ends the pool. Else it is ready.
    pub fn pool_ready(&mut self, msg: &[u8]) -> Result<(), Abort> {
        let zero = match &mut self.pool {
            Some(p) => p.ready(msg),
            None => Err(Abort::Coordinator),
        };
        if zero? {
            return Ok(());
        }
        self.pool = None;
        Err(Abort::Nobody)
    }
}

/// Whether the numbers rise and lie below n.
fn rising_below(set: &[usize], n: usize) -> bool {
    let mut ok = true;
    for i in 0..set.len() {
        ok &= set[i] < n && (i == 0 || set[i - 1] < set[i]);
    }
    ok
}

/// The first place of a party in the set, or the size of the set.
fn place_of(set: &[usize], party: usize) -> usize {
    let mut i = 0;
    while i < set.len() && set[i] != party {
        i += 1;
    }
    i
}

/// The first place at which two lists of digests differ, or n.
fn first_miss(made: &[Digest], commits: &[Digest], n: usize) -> usize {
    let mut i = 0;
    while i < n && made[i] == commits[i] {
        i += 1;
    }
    i
}

/// Every third digest, from place at on.
fn thirds(all: &[Digest], at: usize, n: usize) -> Vec<Digest> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(all[3 * i + at]);
    }
    out
}

/// Values in groups of four.
fn fours(all: &[Fp], n: usize) -> Vec<[Fp; 4]> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push([all[4 * i], all[4 * i + 1], all[4 * i + 2], all[4 * i + 3]]);
    }
    out
}

/// The seed and the commitment of each block. None if kappa does not fit its digits.
fn commit_blocks(
    g: &Group,
    key: &Key,
    id: &[u8; 32],
    blocks: usize,
    d: &mut Draw,
    seeds: &mut Vec<[u8; 32]>,
) -> Option<Vec<Digest>> {
    let mut kappa_half = [0i32; 128];
    for t in 0..128 {
        kappa_half[t] = key.tested.kappa[t] as i32;
    }
    let mut digests = Vec::with_capacity(blocks);
    let mut fit = true;
    for b in 0..blocks {
        if fit {
            let s = d.key();
            match glaze_proof::block_commit(&g.proof, &block_context(id, key.id, b), &s, &kappa_half) {
                Ok(c) => digests.push(c),
                Err(_) => fit = false,
            }
            seeds.push(s);
        }
    }
    if fit { Some(digests) } else { None }
}

/// The salt and the digest of the leaf at this place of a block. None if the direction does not fit its digits.
fn commit_leaf(
    g: &Group,
    context: &[u8],
    place: usize,
    seed: &[u8; 32],
    pre: &Pre,
    d: &mut Draw,
) -> Option<(Vec<u8>, Digest)> {
    let mut values = match glaze_proof::leaf(&g.proof, context, seed, pre) {
        Ok(values) => values,
        Err(_) => return None,
    };
    let mut salt = vec![0u8; g.proof.salt_bytes];
    d.fill(&mut salt);
    let leaf = glaze_proof::leaf_digest(&g.proof, context, place as u64, &values, &salt);
    values.zeroize();
    Some((salt, leaf))
}

impl Pool {
    /// Draws and commits to the values of every attempt.
    #[allow(clippy::too_many_arguments)]
    fn new(
        g: &Group,
        key: &Key,
        id: [u8; 32],
        set: Vec<usize>,
        place: usize,
        blocks: usize,
        coins: Vec<Coin>,
        seed: &[u8; 32],
    ) -> Result<Pool, Abort> {
        let count = coins.len();
        let me = (key.id as u16).to_le_bytes();
        // The stream names pool and party, so repeated fresh bytes in two pools give different values.
        let mut d = Draw::new("glaze/pool", &[seed, &id, &me]);
        let mut fixed = Vec::with_capacity(count);
        for _ in 0..count {
            fixed.push(latent::fix(&mut d));
        }
        let mut block_seeds = Zeroizing::new(Vec::with_capacity(blocks));
        let block_digests = match commit_blocks(g, key, &id, blocks, &mut d, &mut block_seeds) {
            Some(digests) => digests,
            None => return Err(Abort::Nobody),
        };
        let mut leaves = block_digests.clone();
        let mut salts = Zeroizing::new(Vec::with_capacity(count));
        let mut fit = true;
        for k in 0..count {
            if fit {
                let b = k / g.per_block;
                let pre = pre_of(&fixed[k], &key.tested, &coins[k]);
                let context = block_context(&id, key.id, b);
                match commit_leaf(g, &context, k % g.per_block, &block_seeds[b], &pre, &mut d) {
                    Some((salt, leaf)) => {
                        leaves.push(leaf);
                        salts.push(salt);
                    }
                    None => fit = false,
                }
            }
        }
        if !fit {
            return Err(Abort::Nobody);
        }
        let tree = Tree::new(&leaves);
        let toss_secret = d.key();
        let toss_commit = ct::open(digest("glaze/toss-commit", &[&id, &me, &toss_secret]));
        let check_secret = d.key();
        let check_commit = ct::open(digest("glaze/check-toss-commit", &[&id, &me, &check_secret]));
        let mut state = Vec::with_capacity(blocks);
        for _ in 0..blocks {
            state.push(Block::Fresh);
        }
        Ok(Pool {
            id,
            set,
            place,
            blocks,
            coins,
            fixed,
            block_seeds,
            block_digests,
            salts,
            tree,
            toss_secret,
            toss_commit,
            check_secret,
            check_commit,
            roots: Vec::new(),
            toss_commits: Vec::new(),
            check_commits: Vec::new(),
            link: Link::Started,
            toss: None,
            state,
        })
    }

    fn retire(&mut self, g: &Group, block: usize) -> Result<(), Abort> {
        // Until the MAC check has passed, the pool's steps read the coins of every block.
        if block >= self.blocks || self.toss.is_none() {
            return Err(Abort::Coordinator);
        }
        self.state[block] = Block::Used;
        self.wipe(block, g.per_block);
        Ok(())
    }

    fn echo(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        if !matches!(self.link, Link::Started) {
            return Err(Abort::Coordinator);
        }
        let t = self.set.len();
        let mut r = Reader::new(msg);
        let all = r.arrays::<64>(3 * t)?;
        r.done()?;
        let (roots, commits, checks) = (thirds(&all, 0, t), thirds(&all, 1, t), thirds(&all, 2, t));
        if roots[self.place] != ct::open(self.tree.root())
            || commits[self.place] != self.toss_commit
            || checks[self.place] != self.check_commit
        {
            return Err(Abort::Coordinator);
        }
        self.roots = roots;
        self.toss_commits = commits;
        self.check_commits = checks;
        self.link = Link::Echoed;
        Ok(self.toss_secret.to_vec())
    }

    /// The seed of the toss from the key, the pool's public values and the opened secrets.
    fn toss_seed(&self, g: &Group, secrets: &[[u8; 32]]) -> Digest {
        let mut x = Xof::labelled(b"glaze/toss");
        x.absorb_string(&g.public.tr);
        if let Some(name) = &g.name {
            x.absorb_string(name);
        }
        x.absorb_string(&self.id);
        for i in 0..self.set.len() {
            x.absorb_string(&(self.set[i] as u16).to_le_bytes());
            x.absorb_string(&self.roots[i]);
            x.absorb_string(&self.toss_commits[i]);
            x.absorb_string(&secrets[i]);
        }
        x.digest64()
    }

    /// Reads every signer's secret and tests it against its commitment under this label.
    fn secrets(&self, msg: &[u8], label: &str, commits: &[Digest]) -> Result<Vec<[u8; 32]>, Abort> {
        let t = self.set.len();
        let mut r = Reader::new(msg);
        let secrets = r.arrays::<32>(t)?;
        r.done()?;
        let mut made = Vec::with_capacity(t);
        for i in 0..t {
            made.push(digest(label, &[&self.id, &(self.set[i] as u16).to_le_bytes(), &secrets[i]]));
        }
        let miss = first_miss(&made, commits, t);
        if miss < t {
            return Err(self.blame(miss));
        }
        Ok(secrets)
    }

    fn toss(&mut self, g: &Group, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        if !matches!(self.link, Link::Echoed) {
            return Err(Abort::Coordinator);
        }
        let secrets = self.secrets(msg, "glaze/toss-commit", &self.toss_commits)?;
        let seed = self.toss_seed(g, &secrets);
        let lambda = link_challenge(&seed);
        let sent = link::shares(&self.coins, &lambda);
        let mut out = Vec::with_capacity(sent.len() * 4 * FP_BYTES);
        for k in 0..sent.len() {
            put_fps(&mut out, &sent[k]);
        }
        self.link = Link::Tossed { seed, lambda, sent };
        Ok(out)
    }

    fn open_links(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (seed, lambda, count) = match &self.link {
            Link::Tossed { seed, lambda, sent } => (*seed, *lambda, sent.len()),
            _ => return Err(Abort::Coordinator),
        };
        let mut r = Reader::new(msg);
        let all = r.fps(4 * count)?;
        r.done()?;
        self.link = Link::Opened { seed, lambda, links: fours(&all, count) };
        Ok(self.check_secret.to_vec())
    }

    /// The seed of the check's toss from the toss seed and the opened secrets.
    fn check_seed(&self, toss: &Digest, secrets: &[[u8; 32]]) -> Digest {
        let mut x = Xof::labelled(b"glaze/check");
        x.absorb_string(&self.id);
        x.absorb_string(toss);
        for i in 0..self.set.len() {
            x.absorb_string(&(self.set[i] as u16).to_le_bytes());
            x.absorb_string(&self.check_commits[i]);
            x.absorb_string(&secrets[i]);
        }
        x.digest64()
    }

    fn check(&mut self, key: &Key, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        if !matches!(self.link, Link::Opened { .. }) {
            return Err(Abort::Coordinator);
        }
        let secrets = self.secrets(msg, "glaze/check-toss-commit", &self.check_commits)?;
        let (toss, lambda, links) = match core::mem::replace(&mut self.link, Link::Ready) {
            Link::Opened { seed, lambda, links } => (seed, lambda, links),
            _ => return Err(Abort::Coordinator),
        };
        let check_seed = self.check_seed(&toss, &secrets);
        let rho = link::coefficients(&check_seed, links.len());
        let view = link::view(&toss, &check_seed, &links);
        let share = link::add(
            link::check_share(&self.coins, &lambda, &links, &rho),
            link::check_pad(&key.pairs, key.id, &self.set, &self.id, &view),
        );
        // The stream names the pool and the party, so that equal fresh bytes in two pools give other salts.
        let salt = Draw::new("glaze/check-salt", &[seed, &self.id, &(key.id as u16).to_le_bytes()]).key();
        let commit = ct::open(check_commit(&self.id, key.id, &share, &salt));
        self.link = Link::Committed { seed: toss, lambda, links, share, salt, commit };
        Ok(commit.to_vec())
    }

    fn settle(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let own = match &self.link {
            Link::Committed { commit, .. } => *commit,
            _ => return Err(Abort::Coordinator),
        };
        let mut r = Reader::new(msg);
        let commits = r.arrays::<64>(self.set.len())?;
        r.done()?;
        if commits[self.place] != own {
            return Err(Abort::Coordinator);
        }
        let (seed, lambda, links, share, salt) = match core::mem::replace(&mut self.link, Link::Ready) {
            Link::Committed { seed, lambda, links, share, salt, .. } => (seed, lambda, links, share, salt),
            _ => return Err(Abort::Coordinator),
        };
        let mut out = Vec::with_capacity(3 * FP_BYTES + 32);
        put_fps(&mut out, &share);
        out.extend_from_slice(&salt);
        self.link = Link::Settling { seed, lambda, links, commits };
        Ok(out)
    }

    /// The sum of the check shares, once each has opened its commitment.
    fn opened_sum(&self, msg: &[u8], commits: &[Digest]) -> Result<F3, Abort> {
        let t = self.set.len();
        let mut r = Reader::new(msg);
        let all = r.arrays::<OPENING>(t)?;
        r.done()?;
        let mut sum = [Fp::new(0); 3];
        let mut made = Vec::with_capacity(t);
        let mut below = true;
        for i in 0..t {
            match read_opening(&all[i]) {
                Ok((share, salt)) => {
                    made.push(check_commit(&self.id, self.set[i], &share, &salt));
                    sum = link::add(sum, share);
                }
                Err(_) => below = false,
            }
        }
        if !below {
            return Err(Abort::Malformed);
        }
        let miss = first_miss(&made, commits, t);
        if miss < t {
            return Err(self.blame(miss));
        }
        Ok(sum)
    }

    /// Whether the check shares sum to zero, which makes the pool ready.
    fn ready(&mut self, msg: &[u8]) -> Result<bool, Abort> {
        let sum = match &self.link {
            Link::Settling { commits, .. } => self.opened_sum(msg, commits),
            _ => Err(Abort::Coordinator),
        };
        if sum? != [Fp::new(0); 3] {
            return Ok(false);
        }
        match core::mem::replace(&mut self.link, Link::Ready) {
            Link::Settling { seed, lambda, links, .. } => self.toss = Some(Checked { seed, lambda, links }),
            _ => return Err(Abort::Coordinator),
        }
        Ok(true)
    }
}

/// Bytes of an opened check share with its salt.
const OPENING: usize = 3 * FP_BYTES + 32;

fn read_opening(b: &[u8; OPENING]) -> Result<(F3, [u8; 32]), Abort> {
    let mut r = Reader::new(b);
    let share = r.fps(3)?;
    let salt = r.array::<32>()?;
    Ok(([share[0], share[1], share[2]], salt))
}

/// The commitment to a check share.
fn check_commit(pool: &[u8; 32], party: usize, share: &F3, salt: &[u8; 32]) -> Digest {
    let mut b = Vec::with_capacity(3 * FP_BYTES);
    put_fps(&mut b, share);
    digest("glaze/check-commit", &[pool, &(party as u16).to_le_bytes(), &b, salt])
}

/// The commitment to a block's pad seed.
fn pad_commit(pool: &[u8; 32], party: usize, block: usize, seed: &[u8; 32]) -> Digest {
    digest("glaze/pad-commit", &[pool, &(party as u16).to_le_bytes(), &(block as u16).to_le_bytes(), seed])
}

/// The content of a block: pool, toss seed, block, signer set, mu, the commitments to the pads and the padded sums.
fn content_of(
    pool: &[u8; 32],
    toss: &Digest,
    block: usize,
    set: &[usize],
    mu: &[u8; 64],
    cms: &[Digest],
    sums: &[u8],
) -> Digest {
    let mut x = Xof::labelled(b"glaze/content");
    x.absorb_string(pool);
    x.absorb_string(toss);
    x.absorb_string(&(block as u16).to_le_bytes());
    for &s in set {
        x.absorb_string(&(s as u16).to_le_bytes());
    }
    x.absorb_string(mu);
    for c in cms {
        x.absorb_string(c);
    }
    x.absorb_string(sums);
    x.digest64()
}

/// The opened sums of cells of each attempt of a block: padded sums less every signer's pad, mod 2^cell_bits. pads
/// lists the pad seeds in the order of the signer set.
pub fn open_sums(
    g: &Group,
    pool: &[u8; 32],
    set: &[usize],
    block: usize,
    sums: &[u8],
    pads: &[[u8; 32]],
) -> Option<Vec<Vec<[u16; 256]>>> {
    let (per_block, k_rows, bits) = (g.per_block, g.row.format.k(), g.row.cell_bits);
    let cells_mod = 1u32 << bits;
    let vals = unpack_bits(sums, bits, per_block * k_rows * 256)?;
    if pads.len() != set.len() {
        return None;
    }
    let mut out = Vec::with_capacity(per_block);
    for k in 0..per_block {
        let mut cells = vec![[0u16; 256]; k_rows];
        let mut pad_sum = vec![0u32; k_rows * 256];
        for l in 0..pads.len() {
            let pad = cell_pad(pool, set[l], block, &pads[l], k, k_rows, bits);
            for x in 0..k_rows * 256 {
                pad_sum[x] += pad[x] as u32;
            }
        }
        for r in 0..k_rows {
            for i in 0..256 {
                let x = r * 256 + i;
                cells[r][i] = ((vals[k * k_rows * 256 + x] as u32 + cells_mod - pad_sum[x] % cells_mod)
                    % cells_mod) as u16;
            }
        }
        out.push(cells);
    }
    Some(out)
}

/// Adds the cells of a reply to the sums; false unless the reply has their length.
fn add_cells(acc: &mut [u64], reply: &[u8], bits: u32) -> bool {
    let v = match unpack_bits(reply, bits, acc.len()) {
        Some(v) => v,
        None => return false,
    };
    for x in 0..acc.len() {
        acc[x] = (acc[x] + v[x]) % (1u64 << bits);
    }
    true
}

fn add_all_cells(acc: &mut [u64], padded: &[&[u8]], from: usize, bits: u32) -> bool {
    if from >= padded.len() {
        return true;
    }
    add_cells(acc, padded[from], bits) && add_all_cells(acc, padded, from + 1, bits)
}

/// The padded sums: the sum of every signer's padded cells, mod 2^cell_bits.
pub fn sum_cells(g: &Group, padded: &[&[u8]]) -> Option<Vec<u8>> {
    let bits = g.row.cell_bits;
    let count = g.per_block * g.row.format.k() * 256;
    let mut acc = vec![0u64; count];
    if !add_all_cells(&mut acc, padded, 0, bits) {
        return None;
    }
    let mut out = Vec::with_capacity(count * bits as usize / 8);
    pack_bits(&acc, bits, &mut out);
    Some(out)
}

/// Adds the values of a reply to the sums; false unless the reply holds as many values below P.
fn add_links(sum: &mut [Fp], reply: &[u8]) -> bool {
    let mut r = Reader::new(reply);
    let v = match r.fps(sum.len()) {
        Ok(v) => v,
        Err(_) => return false,
    };
    for x in 0..sum.len() {
        sum[x] += v[x];
    }
    r.done().is_ok()
}

fn add_all_links(sum: &mut [Fp], shares: &[&[u8]], from: usize) -> bool {
    if from >= shares.len() {
        return true;
    }
    add_links(sum, shares[from]) && add_all_links(sum, shares, from + 1)
}

/// The opened links: the sum of every signer's shares, four values for each attempt; None unless each reply has the
/// length of count attempts and holds values below P.
pub fn sum_links(count: usize, shares: &[&[u8]]) -> Option<Vec<u8>> {
    let mut sum = vec![Fp::new(0); 4 * count];
    if !add_all_links(&mut sum, shares, 0) {
        return None;
    }
    let mut out = Vec::with_capacity(4 * count * FP_BYTES);
    put_fps(&mut out, &sum);
    Some(out)
}

/// Whether the sum of the sent scores of an attempt lies in the window.
pub fn in_window(g: &Group, scores: &[Fp]) -> bool {
    let mut v = Fp::new(0);
    for i in 0..scores.len() {
        v += scores[i];
    }
    let x = v.to_u64() as i64;
    x >= g.derived.level && x < g.derived.level + g.derived.window
}

/// Adds a response to the sum mod q; false unless it holds as many values below q.
fn add_response(z: &mut [u32], response: &[u8]) -> bool {
    let v = match unpack_bits(response, 23, z.len()) {
        Some(v) => v,
        None => return false,
    };
    let mut below = true;
    for x in 0..z.len() {
        below &= v[x] < Q as u64;
        z[x] = modq::add(z[x], modq::reduce(v[x]));
    }
    below
}

fn add_all_responses(z: &mut [u32], responses: &[&[u8]], from: usize) -> bool {
    if from >= responses.len() {
        return true;
    }
    add_response(z, responses[from]) && add_all_responses(z, responses, from + 1)
}

/// c u_0 on polynomial j for a recentred key, else zero.
fn centre_times(g: &Group, c: &Int, j: usize) -> Int {
    match &g.centre {
        Some(u0) => ring::mul_sparse(c, &u0[j]),
        None => [0i64; N],
    }
}

/// u + sum - cu, centred mod q.
fn centred_sum(u: &Int, sum: &[u32], cu: &Int) -> Int {
    let mut z = [0i64; N];
    for i in 0..N {
        z[i] = modq::centre(modq::reduce_signed(u[i] + sum[i] as i64 - cu[i])) as i64;
    }
    z
}

/// The response of the signature: the offset plus the sum of the responses. A recentred key is s - u_0, and the
/// responses sum to y + c s, so c u_0 is taken off.
fn summed(g: &Group, pick: &Pick, sum: &[u32]) -> Vec<Int> {
    let u = steer::offset(g.row.format, pick);
    let mut z = Vec::with_capacity(u.len());
    for j in 0..u.len() {
        let cu = centre_times(g, &pick.c, j);
        z.push(centred_sum(&u[j], &sum[j * 256..(j + 1) * 256], &cu));
    }
    z
}

/// The signature of a passed attempt from the masked responses, or None if the format fails. For a recentred key the
/// coordinator takes c u_0 off the sum.
pub fn combine(g: &Group, pick: &Pick, responses: &[&[u8]]) -> Option<Vec<u8>> {
    let l = g.row.format.l();
    let mut sum = vec![0u32; l * 256];
    if !add_all_responses(&mut sum, responses, 0) {
        return None;
    }
    let z = summed(g, pick, &sum);
    g.public.finish(&pick.c_tilde, &z, &pick.w1)
}

impl Signer {
    /// Commit, one round for each block, before the message. Request: pool id (32), block (2). Reply: the
    /// commitment to the pad seed (64) and the padded cells of each attempt (Group::cells_bytes each).
    pub fn commit(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(SEED, {
            let seed = hedged(&self.key, step::COMMIT, msg, fresh);
            self.commit_on(msg, &seed)
        })
    }

    fn commit_on(&mut self, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) => p.commit(&self.group, &self.key, msg, seed),
                None => Err(Abort::Coordinator),
            }
        })
    }

    /// Reveal, on the approved message. Request: pool id (32), block (2), the message's length (4) and bytes, each
    /// signer's pad commitment (64 each) and the padded sums (Group::cells_bytes for each attempt). Reply: the pad seed
    /// (32).
    /// A block is bound once.
    pub fn reveal(&mut self, msg: &[u8], approved: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.pool {
            Some(p) => p.reveal(&self.group, msg, approved),
            None => Err(Abort::Coordinator),
        }
    }

    /// Score. Request: pool id (32), block (2), every signer's pad seed (32 each). Reply: the sent score of each attempt
    /// (6 bytes each; zero where the attempt has no admissible challenge).
    pub fn score(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(SEED, {
            let seed = hedged(&self.key, step::SCORE, msg, fresh);
            self.score_on(msg, &seed)
        })
    }

    fn score_on(&mut self, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let shift = self.shift();
            match &mut self.pool {
                Some(p) => p.score(&self.group, &self.key, shift, msg, seed),
                None => Err(Abort::Coordinator),
            }
        })
    }

    /// Prove, on the attempt that the coordinator names. Request: pool id (32), block (2), attempt (2), every
    /// signer's sent score for it (6 each). Reply: its view (head, attempt and its sent score, 72), the
    /// share of the link (24), the opened leaf, its salt and path, the block's commitment and its path, and the proof
    /// (length first). A block is proved once. The head (head_of) is the content except on a centred row.
    pub fn prove(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(SEED, {
            // Pool, block and attempt alone, so that a copy made after Score proves this attempt in the same bytes.
            let named = if msg.len() < 36 { msg } else { &msg[..36] };
            let seed = hedged(&self.key, step::PROVE, named, &[0; 32]);
            self.prove_on(msg, &seed)
        })
    }

    fn prove_on(&mut self, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let shift = self.shift();
            match &mut self.pool {
                Some(p) => p.prove(&self.group, &self.key, shift, msg, seed),
                None => Err(Abort::Coordinator),
            }
        })
    }

    /// Answer. Request: pool id (32), block (2), then every other signer's reply to Prove, in the order of the set,
    /// each with its length (4) first.
    /// It checks the others' leaves, paths and proofs and the sum of the links, and replies with its masked response
    /// (256 l values of 23 bits).
    pub fn answer(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) => p.answer(&self.group, &self.key, msg),
                None => Err(Abort::Coordinator),
            }
        })
    }
}

/// Appends the cells of a nonce under their pad.
fn put_cells(out: &mut Vec<u8>, cells: &[[u16; 256]], pad: &[u16], k_rows: usize, bits: u32) {
    let mut vals = Vec::with_capacity(k_rows * 256);
    let mask = (1u16 << bits) - 1;
    for x in 0..k_rows * 256 {
        vals.push(((cells[x / 256][x % 256] + pad[x]) & mask) as u64);
    }
    pack_bits(&vals, bits, out);
}

/// The latent and the nonce of attempt gk of the pool.
fn draw_attempt(g: &Group, key: &Key, toss: &Digest, fixed: &Fixed, gk: usize, d: &mut Draw) -> Drawn {
    let shifts = toss_of(toss, key.id, gk);
    let rot = Rotation::expand(toss, key.id, gk);
    let latent = latent::draw(d, fixed, &shifts, &rot);
    let nonce = nonce::build(d, &g.samplers, &g.public, &key.tested, &latent.g[..N]);
    Drawn { latent, nonce }
}

/// The sent score of an attempt with the challenge c: the share of E plus the dithered score.
fn sent_score(
    g: &Group,
    key: &Key,
    shift: i64,
    c: &Int,
    latent: &Latent,
    e: Fp,
    d: &mut Draw,
) -> Result<Fp, Abort> {
    let kc = match score::pad(&key.tested.kappa, c, g.derived.b) {
        Some((kc, _)) => kc,
        None => return Err(Abort::Nobody),
    };
    let theta = score::padded(&g.derived, &kc, g.derived.b, latent);
    let units = score::dithered(d, theta) + shift;
    Ok(ct::open(e + Fp::from_i64(units)))
}

/// Whether the key's list, or a key with no list, serves the row and the set.
fn listed(list: &Option<Box<List>>, row: &Row, set: &[usize]) -> bool {
    match list {
        Some(list) => list.serves(row, set),
        None => row.number == 0,
    }
}

/// The first field of a view: the content, or on a centred row a digest of the content and the kept challenge.
fn head_of(g: &Group, content: &Digest, pick: &Pick) -> Digest {
    if g.name.is_none() {
        return *content;
    }
    digest("glaze/pick-view", &[content, &pick.c_tilde[..g.row.format.set().params().hash]])
}

/// The first 72 bytes of a reply to Prove: the head, the attempt and the sent score.
fn view_of(content: &Digest, k: usize, sent: Fp) -> Vec<u8> {
    let mut out = content.to_vec();
    out.extend_from_slice(&(k as u16).to_le_bytes());
    put_fp(&mut out, sent);
    out
}

/// One party's reply to Prove, as the others read it.
struct Proved<'a> {
    links: [Fp; 4],
    opened: Vec<Fp>,
    salt: &'a [u8],
    path: Vec<Digest>,
    block: Digest,
    block_path: Vec<Digest>,
    proof: &'a [u8],
}

fn read_proved<'a>(g: &Group, depth: usize, b: &'a [u8]) -> Result<Proved<'a>, Abort> {
    let mut r = Reader::new(b);
    // The view (head, attempt, sent score), which Answer compares as bytes before it reads the rest.
    r.take(72)?;
    let four = r.fps(4)?;
    let opened = r.fps(glaze_proof::relation::LEAF)?;
    let salt = r.take(g.proof.salt_bytes)?;
    let path = r.arrays::<64>(depth)?;
    let block = r.array::<64>()?;
    let block_path = r.arrays::<64>(depth)?;
    let len = r.u32()? as usize;
    let proof = r.take(len)?;
    r.done()?;
    let links = [four[0], four[1], four[2], four[3]];
    Ok(Proved { links, opened, salt, path, block, block_path, proof })
}

/// The first place and the place past the end of a string that follows its length (4) at this place.
fn span(msg: &[u8], at: usize) -> Result<(usize, usize), Abort> {
    let mut r = Reader { b: msg, at };
    let len = r.u32()? as usize;
    r.take(len)?;
    Ok((at + 4, r.at))
}

/// Where the reply of each member lies in the request of Answer, which skips the own place and ends with the last reply.
fn spans(msg: &[u8], from: usize, t: usize, place: usize) -> Result<Vec<(usize, usize)>, Abort> {
    let mut out = Vec::with_capacity(t);
    let mut at = from;
    let mut ok = true;
    for l in 0..t {
        let mut next = (0, 0);
        if ok && l != place {
            match span(msg, at) {
                Ok(s) => {
                    next = s;
                    at = s.1;
                }
                Err(_) => ok = false,
            }
        }
        out.push(next);
    }
    if ok && at == msg.len() { Ok(out) } else { Err(Abort::Malformed) }
}

/// Adds a pair's mask toward a higher number, and takes it away toward a lower one.
fn add_mask(masks: &mut [i64], m: &[i64], up: bool) {
    if up {
        for x in 0..masks.len() {
            masks[x] += m[x];
        }
    } else {
        for x in 0..masks.len() {
            masks[x] += Q - m[x];
        }
    }
}

/// z = y + c share + masks, mod q, for attempt gk; the masks of a pair cancel in the sum.
fn respond(g: &Group, key: &Key, set: &[usize], content: &Digest, gk: usize, c: &Int, y: &[Int]) -> Vec<u8> {
    let l_polys = g.row.format.l();
    let mut vals = Vec::with_capacity(l_polys * 256);
    let mut masks = vec![0i64; l_polys * 256];
    for l in 0..set.len() {
        let other = set[l];
        if other != key.id {
            let mut m = pair_mask(&key.pairs[other], content, gk, l_polys);
            add_mask(&mut masks[..], &m, other > key.id);
            m.zeroize();
        }
    }
    let inv = inverse_mod_q(key.scale);
    for j in 0..l_polys {
        let cs = ring::mul_sparse(c, &key.share[j]);
        for i in 0..256 {
            let share = modq::mul(modq::reduce_signed(cs[i]), inv) as i64;
            let z = y[j][i] + share + masks[j * 256 + i];
            vals.push(modq::reduce_signed(z) as u64);
        }
    }
    masks.zeroize();
    let mut out = Vec::with_capacity(g.response_bytes());
    pack_bits(&vals, 23, &mut out);
    out
}

/// What Score gives for a block: the pick and the sent score of each attempt.
type Scored = (Vec<Option<Box<Pick>>>, Vec<Fp>);

/// The pick of each attempt of a block.
fn steer_all(g: &Group, mu: &[u8; 64], opened: &[Vec<[u16; 256]>], t: usize) -> Vec<Option<Box<Pick>>> {
    let mut out = Vec::with_capacity(g.per_block);
    for k in 0..g.per_block {
        out.push(steer::steer(&g.steering, mu, &opened[k], t));
    }
    out
}

impl Pool {
    fn commit(&mut self, g: &Group, key: &Key, msg: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        let me = key.id;
        let mut r = Reader::new(msg);
        let id = r.array::<32>()?;
        let b = r.u16()? as usize;
        r.done()?;
        if id != self.id || b >= self.blocks || !matches!(self.state[b], Block::Fresh) {
            return Err(Abort::Coordinator);
        }
        let toss = match &self.toss {
            Some(toss) => toss.seed,
            None => return Err(Abort::Coordinator),
        };
        // The draw names pool, party and block, so repeated fresh bytes at two commits give different nonces.
        let mut d =
            Draw::new("glaze/commit", &[seed, &id, &(me as u16).to_le_bytes(), &(b as u16).to_le_bytes()]);
        let pad_seed = Zeroizing::new(d.key());
        let cm = ct::open(pad_commit(&id, me, b, &pad_seed));
        let mut out = cm.to_vec();
        let mut drawn = Vec::with_capacity(g.per_block);
        let (k_rows, bits) = (g.row.format.k(), g.row.cell_bits);
        for k in 0..g.per_block {
            let gk = b * g.per_block + k;
            let one = draw_attempt(g, key, &toss, &self.fixed[gk], gk, &mut d);
            let mut pad = cell_pad(&id, me, b, &pad_seed, k, k_rows, bits);
            put_cells(&mut out, &one.nonce.cells, &pad, k_rows, bits);
            pad.zeroize();
            drawn.push(one);
        }
        self.state[b] = Block::Committed { drawn, pad_seed, cm };
        Ok(out)
    }

    fn reveal(&mut self, g: &Group, msg: &[u8], approved: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(msg);
        let id = r.array::<32>()?;
        let b = r.u16()? as usize;
        let len = r.u32()? as usize;
        let message = r.take(len)?;
        let cms = r.arrays::<64>(self.set.len())?;
        let sums = r.take(g.per_block * g.cells_bytes())?.to_vec();
        r.done()?;
        if id != self.id || b >= self.blocks || message != approved {
            return Err(Abort::Coordinator);
        }
        let toss = match &self.toss {
            Some(toss) => toss.seed,
            None => return Err(Abort::Coordinator),
        };
        // (V6) and (V7) before the state is taken, so that a refused Reveal changes nothing.
        let own = match &self.state[b] {
            Block::Committed { cm, .. } => *cm,
            _ => return Err(Abort::Coordinator),
        };
        if cms[self.place] != own {
            return Err(Abort::Coordinator);
        }
        let (drawn, pad_seed) = match core::mem::replace(&mut self.state[b], Block::Used) {
            Block::Committed { drawn, pad_seed, .. } => (drawn, pad_seed),
            _ => return Err(Abort::Coordinator),
        };
        let mu = fips::mu(&g.public, message);
        let content = content_of(&id, &toss, b, &self.set, &mu, &cms, &sums);
        let bound = Bound { content, mu, sums, cms, picks: Vec::new(), scores: Vec::new() };
        self.state[b] = Block::Bound { drawn, bound };
        Ok(pad_seed.to_vec())
    }

    /// The opened sums of block b, once each pad seed has opened its commitment.
    fn opened(
        &self,
        g: &Group,
        b: usize,
        bound: &Bound,
        seeds: &[[u8; 32]],
    ) -> Result<Vec<Vec<[u16; 256]>>, Abort> {
        let t = self.set.len();
        let mut made = Vec::with_capacity(t);
        for l in 0..t {
            made.push(pad_commit(&self.id, self.set[l], b, &seeds[l]));
        }
        let miss = first_miss(&made, &bound.cms, t);
        if miss < t {
            return Err(self.blame(miss));
        }
        open_sums(g, &self.id, &self.set, b, &bound.sums, seeds).ok_or(Abort::Malformed)
    }

    /// The picks and the sent scores of a block that is bound and not yet scored.
    #[allow(clippy::too_many_arguments)]
    fn scores(
        &self,
        g: &Group,
        key: &Key,
        shift: i64,
        b: usize,
        drawn: &[Drawn],
        bound: &Bound,
        seeds: &[[u8; 32]],
        seed: &[u8; 32],
    ) -> Result<Scored, Abort> {
        if !bound.picks.is_empty() {
            return Err(Abort::Coordinator);
        }
        let opened = self.opened(g, b, bound, seeds)?;
        let picks = steer_all(g, &bound.mu, &opened, self.set.len());
        let me = (key.id as u16).to_le_bytes();
        let mut d = Draw::new("glaze/score", &[seed, &self.id, &me, &(b as u16).to_le_bytes()]);
        let mut scores = Vec::with_capacity(g.per_block);
        let mut fit = true;
        for k in 0..g.per_block {
            if fit {
                let e = self.coins[b * g.per_block + k].e;
                let o = match &picks[k] {
                    Some(pk) => sent_score(g, key, shift, &pk.c, &drawn[k].latent, e, &mut d),
                    None => Ok(Fp::new(0)),
                };
                match o {
                    Ok(o) => scores.push(o),
                    Err(_) => fit = false,
                }
            }
        }
        if fit { Ok((picks, scores)) } else { Err(Abort::Nobody) }
    }

    fn score(
        &mut self,
        g: &Group,
        key: &Key,
        shift: i64,
        msg: &[u8],
        seed: &[u8; 32],
    ) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(msg);
        let id = r.array::<32>()?;
        let b = r.u16()? as usize;
        let seeds = r.arrays::<32>(self.set.len())?;
        r.done()?;
        if id != self.id || b >= self.blocks {
            return Err(Abort::Coordinator);
        }
        let made = match &self.state[b] {
            Block::Bound { drawn, bound } => self.scores(g, key, shift, b, drawn, bound, &seeds, seed),
            _ => Err(Abort::Coordinator),
        };
        // The lists are stored whole, so that a Score that stops midway leaves the block unscored.
        let (picks, scores) = made?;
        let mut out = Vec::with_capacity(g.per_block * FP_BYTES);
        put_fps(&mut out, &scores);
        if let Block::Bound { bound, .. } = &mut self.state[b] {
            (bound.picks, bound.scores) = (picks, scores);
        }
        Ok(out)
    }

    fn prove(
        &mut self,
        g: &Group,
        key: &Key,
        shift: i64,
        msg: &[u8],
        seed: &[u8; 32],
    ) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(msg);
        let id = r.array::<32>()?;
        let b = r.u16()? as usize;
        let k = r.u16()? as usize;
        let sent = r.fps(self.set.len())?;
        r.done()?;
        if id != self.id || b >= self.blocks || k >= g.per_block {
            return Err(Abort::Coordinator);
        }
        let scored = match &self.state[b] {
            Block::Bound { bound, .. } => !bound.picks.is_empty(),
            _ => false,
        };
        if !scored {
            return Err(Abort::Coordinator);
        }
        let (mut drawn, bound) = match core::mem::replace(&mut self.state[b], Block::Used) {
            Block::Bound { drawn, bound } => (drawn, bound),
            _ => return Err(Abort::Coordinator),
        };
        // From here the block is never bound again, and the values fixed before the toss serve this call alone.
        let made = self.open_leaf(g, key, shift, b, k, drawn[k].latent.rho, &bound, &sent, seed);
        self.wipe(b, g.per_block);
        let (out, links) = made?;
        let y = Zeroizing::new(core::mem::take(&mut drawn[k].nonce.y));
        self.state[b] = Block::Proved { y, links, bound, attempt: k, sent };
        Ok(out)
    }

    /// The reply to Prove for attempt k of block b, whose radius is rho, and the share of the link in it.
    #[allow(clippy::too_many_arguments)]
    fn open_leaf(
        &self,
        g: &Group,
        key: &Key,
        shift: i64,
        b: usize,
        k: usize,
        rho: i128,
        bound: &Bound,
        sent: &[Fp],
        seed: &[u8; 32],
    ) -> Result<(Vec<u8>, [Fp; 4]), Abort> {
        let me = key.id;
        let pick = bound.picks[k].as_ref().ok_or(Abort::Coordinator)?;
        if sent[self.place] != bound.scores[k] || !in_window(g, sent) {
            return Err(Abort::Coordinator);
        }
        let gk = b * g.per_block + k;
        let toss = self.toss.as_ref().ok_or(Abort::Coordinator)?;
        let coin = &self.coins[gk];
        let pre = pre_of(&self.fixed[gk], &key.tested, coin);
        let context = block_context(&self.id, me, b);
        let mut values = match glaze_proof::leaf(&g.proof, &context, &self.block_seeds[b], &pre) {
            Ok(values) => values,
            Err(_) => return Err(Abort::Nobody),
        };
        let links = link::share(coin, &toss.lambda);
        // The statement is public: Pool3 sent the link's share, and this reply opens the leaf and the block's commitment.
        ct::open_slice(&links);
        ct::open_slice(&values);
        ct::open_slice(&self.block_digests[b]);
        let public = Public::new(g, &self.id, toss, me, b, k, &pick.c);
        let claimed = Claimed {
            content: &bound.content,
            sent: bound.scores[k],
            links,
            block: &self.block_digests[b],
            opened: &values,
        };
        let half = 1i128 << (crate::fixed::FRAC - crate::params::RADIUS_BITS - 1);
        let radius = ((rho + half) >> (crate::fixed::FRAC - crate::params::RADIUS_BITS)) as u32;
        let st = statement!(g, public, claimed);
        let proof = match argue(g, shift, &st, &pre, radius, &self.block_seeds[b], seed) {
            Ok(proof) => proof,
            Err(_) => {
                values.zeroize();
                return Err(Abort::Nobody);
            }
        };
        // The reply begins with the prover's view, so that a verifier with another view names nobody.
        let mut out = view_of(&head_of(g, &bound.content, pick), k, bound.scores[k]);
        put_fps(&mut out, &links);
        put_fps(&mut out, &values);
        out.extend_from_slice(&self.salts[gk]);
        put_digests(&mut out, &self.tree.path(self.blocks + gk));
        out.extend_from_slice(&self.block_digests[b]);
        put_digests(&mut out, &self.tree.path(b));
        out.extend_from_slice(&(proof.len() as u32).to_le_bytes());
        out.extend_from_slice(&proof);
        Ok((out, links))
    }

    /// Checks the reply of the member at place l to Prove for attempt k of block b, and gives its share of the link.
    #[allow(clippy::too_many_arguments)]
    fn check_reply(
        &self,
        g: &Group,
        toss: &Checked,
        b: usize,
        k: usize,
        content: &Digest,
        pick: &Pick,
        l: usize,
        sent: Fp,
        reply: &[u8],
    ) -> Result<[Fp; 4], Abort> {
        let party = self.set[l];
        // The view first: a reply whose first 72 bytes differ from this party's view, or that is too short to hold
        // them, names nobody, since the coordinator may have split the views or replayed another pool's reply.
        let view = view_of(&head_of(g, content, pick), k, sent);
        if reply.len() < 72 || reply[..72] != view[..] {
            return Err(Abort::Nobody);
        }
        let depth = tree::depth(self.blocks + self.blocks * g.per_block);
        let pr = match read_proved(g, depth, reply) {
            Ok(pr) => pr,
            Err(_) => return Err(Abort::Party(party)),
        };
        let context = block_context(&self.id, party, b);
        let leaf = glaze_proof::leaf_digest(&g.proof, &context, k as u64, &pr.opened, pr.salt);
        if !tree::check(&self.roots[l], &leaf, self.blocks + b * g.per_block + k, &pr.path) {
            return Err(Abort::Party(party));
        }
        // The block's commitment is the leaf at place b of the same tree; the proof opens against it.
        if !tree::check(&self.roots[l], &pr.block, b, &pr.block_path) {
            return Err(Abort::Party(party));
        }
        let public = Public::new(g, &self.id, toss, party, b, k, &pick.c);
        let claimed = Claimed { content, sent, links: pr.links, block: &pr.block, opened: &pr.opened };
        match glaze_proof::verify(&g.proof, &statement!(g, public, claimed), pr.proof) {
            Ok(()) => Ok(pr.links),
            Err(_) => Err(Abort::Party(party)),
        }
    }

    fn answer(&mut self, g: &Group, key: &Key, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(msg);
        let id = r.array::<32>()?;
        let b = r.u16()? as usize;
        if id != self.id || b >= self.blocks || !matches!(self.state[b], Block::Proved { .. }) {
            return Err(Abort::Coordinator);
        }
        // From here the block is used, whatever follows.
        let (y, links, bound, k, sent) = match core::mem::replace(&mut self.state[b], Block::Used) {
            Block::Proved { y, links, bound, attempt, sent } => (y, links, bound, attempt, sent),
            _ => return Err(Abort::Coordinator),
        };
        let t = self.set.len();
        let replies = spans(msg, r.at, t, self.place)?;
        let gk = b * g.per_block + k;
        let toss = self.toss.as_ref().ok_or(Abort::Coordinator)?;
        let pick = bound.picks[k].as_ref().ok_or(Abort::Coordinator)?;
        let mut sum = Ok(links);
        for l in 0..t {
            if sum.is_ok() && l != self.place {
                let reply = &msg[replies[l].0..replies[l].1];
                let share = self.check_reply(g, toss, b, k, &bound.content, pick, l, sent[l], reply);
                sum = add_share(sum, share);
            }
        }
        if sum? != toss.links[gk] {
            return Err(Abort::Nobody);
        }
        Ok(respond(g, key, &self.set, &bound.content, gk, &pick.c, &y))
    }
}

/// The sum of two shares of a link, or the first refusal.
fn add_share(sum: Result<[Fp; 4], Abort>, share: Result<[Fp; 4], Abort>) -> Result<[Fp; 4], Abort> {
    let (a, b) = (sum?, share?);
    Ok([a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]])
}
