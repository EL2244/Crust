//! Presigning: *Pre* in the box, and the sharing of the ticket and the table.

use crate::forest::{self, Forest};
use crate::key::{SECRETS, tag_factors};
use crate::record::{A, MAC_KEY, Record, Seed, check_store, table_pads, ticket_pads};
use crate::session::compare;
use crate::sharing::Sharing;
use crate::{
    KeyShare, MALFORMED, PartySet, Request, Sid, Store, array, decode, encode, fresh, quadratic, sources,
    take_rows,
};
use mqom::field::Field;
use mqom::line::{self, Stream};
use mqom::{Hidden, Params, Public, PublicKey, VARIABLES, equations, hash};
use tf_core::guard::guarded_deep;
use tf_core::{BitMatrix, Gf128, ct};
use tf_mpc::{Abb, Input, Shared};
use tf_net::{Result, cheat, ensure};

/// The public part of a presignature, with which a coordinator combines the signers' answers.
///
/// The two rounds do not read it, so it can be kept on untrusted storage: a false one only makes
/// signing fail.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Presignature {
    pub(crate) sid: Sid,
    pub(crate) sharing: Sharing,
    pub(crate) public: Public,
    /// The padded shares of the ticket.
    pub(crate) shared_ticket: Vec<Gf128>,
    /// The padded shares of the table.
    pub(crate) shared_table: Vec<Gf128>,
}

tf_core::spare!(Presignature { sid, sharing, public, shared_ticket, shared_table });

/// Makes a batch of presignatures. All parties call this and get the public parts; a signer also puts
/// its secrets in `store`.
pub fn presign(
    abb: &mut dyn Abb,
    key: &KeyShare,
    store: &dyn Store,
    request: &Request,
) -> Result<Vec<Presignature>> {
    guarded_deep(|| presign_inner(abb, key, store, request))
}

fn presign_inner(
    abb: &mut dyn Abb,
    key: &KeyShare,
    store: &dyn Store,
    request: &Request,
) -> Result<Vec<Presignature>> {
    check_store(store, key)?;
    let sids = request.agree(abb, key)?;
    let (public_key, params, count) = (key.public_key(), &key.public_key().params, sids.len());
    let sharing = Sharing { holders: request.signers, threshold: key.threshold() };
    let (tau, trees) = (params.tau, params.tau * count);

    abb.net().meter().stage("inputs");
    let seeds: Vec<_> = sids.iter().map(|_| Seed(fresh())).collect();
    let (secrets, inputs) = take_inputs(abb, key, sharing, &sids, &seeds)?;
    // The salts do not depend on the key, so they may be opened before the key check.
    let salts = abb.random(count, 128)?;
    let salts = abb.open(&[&salts])?[0].to_elements();

    // The hidden value a will be opened as a + p. Multiplying the MAC keys by p now makes the MACs
    // linear, so that no product is left after the commitments have been opened.
    abb.net().meter().stage("key-check");
    let p = abb.random(A * count, 128)?;
    let width = A * sharing.holders.len();
    let multipliers: Vec<_> = inputs.iter().flatten().map(|input| input.select_rows(0..A)).collect();
    let [left, right] = tag_factors(&secrets);
    let products = abb.gf128_mul(
        &Shared::stack(&[&left].into_iter().chain(&multipliers).collect::<Vec<_>>()),
        &Shared::stack(&[&right, &p.select_rows((0..width * count).map(|row| row / width * A + row % A))]),
    )?;
    let tag_error = products.select_rows([0]) ^ &products.select_rows([1]) ^ &secrets.select_rows([3]);
    let omega = abb.random(1, 128)?;
    let masked_error = abb.gf128_mul(&omega, &tag_error)?;

    // Until the key check is opened the key may be wrong, so only masked values may be revealed.
    abb.net().meter().stage("tree");
    let roots = abb.random(trees, 128)?;
    let delta = secrets.select_rows([0]);
    let Forest { left_sums, commitments: leaves, streams } =
        forest::expand(abb, params, request.round_price, &salts, &roots, &delta)?;

    abb.net().meter().stage("equations");
    let [key_sums, x0, u] = lines(params, streams);
    let solution = secrets.select_rows(0..2).reshape(1, 256);
    let z =
        quadratic::coefficients(abb, params, &equations::expand(params, &public_key.seed), &solution, &x0)?;

    // The box verifies all products above before the next opening. The rest is linear. The key check
    // is opened on its own, before anything else that depends on the key.
    abb.net().meter().stage("open");
    ensure(abb.open(&[&masked_error])?[0].to_elements() == [Gf128::ZERO], "the tag of the key shares")?;
    let corrections = key_sums ^ &secrets.select_rows(vec![1; trees]);
    let opened = abb.open(&[&leaves, &corrections])?;
    let (leaves, corrections) = (opened[0].to_bytes(), opened[1].to_elements());
    let leaves: Vec<_> = leaves.chunks(32 * params.leaves() * tau).collect();
    let corrections: Vec<_> = corrections.chunks(tau).collect();

    abb.net().meter().stage("respond");
    let commitments: Vec<_> =
        (0..count).map(|i| hash::commitments(params, salts[i], leaves[i], corrections[i])).collect();
    compare(abb.net(), commitments.concat().as_flattened(), "agreement on the commitments")?;
    let matrices: Vec<_> = commitments.iter().flatten().map(|c| hash::batching_matrix(params, c)).collect();
    let answers = Shared::combine(&[&u, &z[0], &z[1]], |planes| {
        BitMatrix::from_elements(&batched(params, params.field, &matrices, planes[1], planes[2])) ^ planes[0]
    });
    let (hidden, shown): (Vec<_>, Vec<_>) = (0..2 * trees).partition(|row| row % (2 * tau) >= 2 * tau - A);
    let [a, shown] = [hidden, shown].map(|rows| answers.select_rows(rows));
    let opened = abb.open(&[&shown, &(a.clone() ^ &p)])?;
    let (shown, masked_a) = (opened[0].to_elements(), opened[1].to_elements());
    let public = |(i, shown): (usize, _)| {
        Public::new(public_key, salts[i], leaves[i], corrections[i].to_vec(), &commitments[i], shown)
    };
    let publics: Vec<_> = shown.chunks(2 * tau - A).enumerate().map(public).collect();
    let prefixes: Vec<_> = publics.iter().flat_map(|public| public.states().to_bytes()).collect();
    compare(abb.net(), &prefixes, "agreement on the stored hash states")?;

    abb.net().meter().stage("outputs");
    let sums = Shared::stack(&left_sums.iter().chain([&delta]).collect::<Vec<_>>());
    let mut outputs = Vec::new();
    for (i, inputs) in inputs.iter().enumerate() {
        let products = products.select_rows(2 + width * i..2 + width * (i + 1));
        let ticket =
            ticket(&a.select_rows(A * i..A * (i + 1)), &masked_a.as_chunks().0[i], &products, inputs);
        let entry = |row| row % params.depth * trees + tau * i + row / params.depth;
        let table = sums.select_rows((0..tau * params.depth).map(entry).chain([sums.rows() - 1]));
        for (secret, rows) in [(&ticket, ticket_pads(sharing)), (&table, table_pads(sharing, params))] {
            let pads: Vec<_> = inputs.iter().map(|input| input.select_rows(rows.clone())).collect();
            outputs.push(sharing.deal(secret, &pads));
        }
    }
    let opened = abb.open(&outputs.iter().collect::<Vec<_>>())?;

    if sharing.holders.contains(key.me()) {
        abb.net().meter().stage("store");
        let rule = request.rule;
        let record =
            |i: usize| Record { sharing, rule, seed: Seed(seeds[i].0), prefix: publics[i].states().clone() };
        store.insert(
            &(0..count).map(|i| (sids[i], record(i).to_bytes(&sources(), &sids[i]))).collect::<Vec<_>>(),
        )?;
    }
    let presignature = |(i, public): (usize, _)| Presignature {
        sid: sids[i],
        sharing,
        public,
        shared_ticket: opened[2 * i].to_elements(),
        shared_table: opened[2 * i + 1].to_elements(),
    };
    Ok(publics.into_iter().enumerate().map(presignature).collect())
}

/// Takes all inputs of the batch. Returns the key with `xi` and the tag, from the shares of the first
/// `t` signers, and the rows of every signer for every presignature.
fn take_inputs(
    abb: &mut dyn Abb,
    key: &KeyShare,
    sharing: Sharing,
    sids: &[Sid],
    seeds: &[Seed],
) -> Result<(Shared, Vec<Vec<Shared>>)> {
    let rows = table_pads(sharing, &key.public_key().params).end;
    let contributors = PartySet::new(sharing.holders.iter().take(sharing.threshold));
    let mut own = Vec::new();
    if sharing.holders.contains(key.me()) {
        for (seed, sid) in seeds.iter().zip(sids) {
            let mut elements = seed.expand(key, sid, 0..rows);
            own.push(BitMatrix::from_elements(&elements));
            ct::wipe(&mut elements);
        }
        own.iter_mut().for_each(|input| cheat::point_words("signer's masks", input.words_mut()));
    }
    if contributors.contains(key.me()) {
        let mut summands = key.summands(contributors);
        cheat::point_elements("key share", &mut summands);
        own.push(BitMatrix::from_elements(&summands));
    }
    let input = |owner, rows, i: usize| Input {
        owner: usize::from(owner),
        shape: (rows, 128),
        value: (owner == key.me()).then(|| &own[i]),
    };
    let masks = (0..sids.len()).flat_map(|i| sharing.holders.iter().map(move |owner| input(owner, rows, i)));
    let shares = contributors.iter().map(|owner| input(owner, SECRETS, sids.len()));
    let shared = abb.input(&masks.chain(shares).collect::<Vec<_>>());
    own.iter_mut().for_each(|input| ct::wipe(input.words_mut()));
    let mut shared = shared?.into_iter();
    let inputs = sids.iter().map(|_| shared.by_ref().take(sharing.holders.len()).collect()).collect();
    Ok((shared.reduce(|sum, term| sum ^ &term).expect("at least two shares"), inputs))
}

/// Applies the single signer's linear map from streams to lines, plane by plane. Returns the sum of
/// the shares of the second half of the key, the vectors `x0`, and the two coefficients of the mask.
pub(crate) fn lines(params: &Params, streams: [Shared; 3]) -> [Shared; 3] {
    let mut results = [Vec::new(), Vec::new(), Vec::new()];
    for plane in 0..streams[0].planes().len() {
        let [first, second, third] = streams.each_ref().map(|blocks| blocks.planes()[plane].to_elements());
        let streams: Vec<Stream> = (0..first.len()).map(|i| [first[i], second[i], third[i]]).collect();
        let (key_sums, x0, u) = line::of_trees(params, &streams);
        results[0].push(BitMatrix::from_elements(&key_sums));
        results[1].push(BitMatrix::from_bytes(VARIABLES * key_sums.len(), params.field.bits(), &x0));
        results[2].push(BitMatrix::from_elements(&u));
    }
    results.map(Shared::from_planes)
}

/// The hidden value, and then each signer's MAC as its coefficients of 1 and the two halves of the
/// digest. `masked_a` is `a + p`, and `products` holds each signer's multipliers times `p`.
fn ticket(a: &Shared, masked_a: &Hidden, products: &Shared, inputs: &[Shared]) -> Shared {
    Shared::combine(&[a, products].into_iter().chain(inputs).collect::<Vec<_>>(), |planes| {
        let key = |input: &&BitMatrix| take_rows(input.select_rows(0..MAC_KEY));
        let mut keys: Vec<_> = planes[2..].iter().map(key).collect();
        let (a, products) = (planes[0].to_elements(), planes[1].to_elements());
        let ticket = BitMatrix::from_elements(&coefficients(&a, masked_a, &products, &keys));
        ct::wipe(keys.as_flattened_mut());
        ticket
    })
}

/// [`ticket`] on one plane, with the MAC key of each signer.
fn coefficients(a: &[Gf128], masked_a: &Hidden, products: &[Gf128], keys: &[[Gf128; MAC_KEY]]) -> Vec<Gf128> {
    let mut coefficients = Vec::with_capacity(A + 3 * keys.len());
    coefficients.extend_from_slice(a);
    for i in 0..keys.len() {
        let (key, at) = (&keys[i], A * i);
        let constant = key[6] ^ Gf128::dot(&[key[0], key[1], key[2], key[3]], masked_a);
        let sum = products[at] ^ products[at + 1] ^ products[at + 2] ^ products[at + 3];
        coefficients.extend_from_slice(&[constant ^ sum, key[4], key[5]]);
    }
    coefficients
}

/// Each batching matrix times the row of `z0` with its number, and times that of `z1`.
fn batched(
    params: &Params,
    field: Field,
    matrices: &[Vec<u16>],
    z0: &BitMatrix,
    z1: &BitMatrix,
) -> Vec<Gf128> {
    let mut out = Vec::with_capacity(2 * matrices.len());
    for e in 0..matrices.len() {
        out.push(line::batch(params, &matrices[e], &field.parse(z0.row_bytes(e))));
        out.push(line::batch(params, &matrices[e], &field.parse(z1.row_bytes(e))));
    }
    out
}

impl Presignature {
    /// Its name in the signers' stores.
    pub fn sid(&self) -> Sid {
        self.sid
    }

    /// The only parties that can help to complete it.
    pub fn signers(&self) -> PartySet {
        self.sharing.holders
    }

    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = self.sid.to_vec();
        bytes.extend_from_slice(&self.sharing.holders.to_bytes());
        bytes.push(self.sharing.threshold as u8);
        bytes.extend_from_slice(&self.public.to_bytes());
        bytes.extend_from_slice(&encode(&self.shared_ticket));
        bytes.extend_from_slice(&encode(&self.shared_table));
        bytes
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(key: &PublicKey, bytes: &[u8]) -> Result<Self> {
        let (params, head) = (key.set(), 37 + Public::bytes(key.set()));
        if bytes.len() < head {
            return Err(MALFORMED);
        }
        let (sid, holders) = (array(bytes, 0), PartySet::from_bytes(array(bytes, 32)));
        let sharing = Sharing { holders, threshold: usize::from(bytes[36]) };
        if sharing.threshold < 2 || sharing.threshold > holders.len() {
            return Err(MALFORMED);
        }
        let rows = ticket_pads(sharing);
        let ticket = 16 * sharing.corrected() * (rows.end - rows.start);
        if bytes.len() - head != ticket + 16 * sharing.corrected() * params.table_rows() {
            return Err(MALFORMED);
        }
        let (shared_ticket, shared_table) =
            (decode(&bytes[head..head + ticket])?, decode(&bytes[head + ticket..])?);
        let public = Public::from_bytes(params, &bytes[37..head]).ok_or(MALFORMED)?;
        Ok(Self { sid, sharing, public, shared_ticket, shared_table })
    }
}
