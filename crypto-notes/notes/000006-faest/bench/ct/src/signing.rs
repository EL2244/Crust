//! The single signer, the dealer and the two signing rounds.

use crate::ops::{Bytes, Ops, Work, declassify, mark};
use crate::primitives::near_miss;
use crate::{replay, system};
use faest::challenge::{Chall3, LastHash};
use faest::params::DEGREE;
use faest::signature::Signature;
use faest::vole::{self, Commitment};
use faest::{EM_128F, Params, PublicKey, Scheme, SecretKey, Variant, hash, owf, quicksilver};
use std::array::from_fn;
use std::sync::atomic::Ordering::Relaxed;
use tf_core::shake::tagged_hash;
use tf_core::{Gf128, Prg};
use tf_mpc::clear::Clear;
use tf_threshold::potluck::{self, Order, Ticket};
use tf_threshold::{KeyShare, MemoryStore, NodeCode, PartySet, Request, SOURCE_CHECKSUM, Store, keygen};

pub const PRIME_EM_128F: Scheme = Scheme { params: EM_128F, variant: Variant::Prime };

/// The key `k`, with bit 0 cleared if bit 1 is set. Its public part is public.
pub fn secret_key(scheme: Scheme, mut k: [u8; 16], x: [u8; 16]) -> SecretKey {
    k[0] &= !(k[0] >> 1 & 1);
    let key = SecretKey::new(scheme, k, x).unwrap();
    declassify(&key.public_key().y);
    key
}

pub fn prover(ops: &mut Ops) {
    for params in Params::ALL {
        let scheme = Scheme { params: *params, variant: Variant::Prime };
        if params.name().ends_with('f') {
            ops.plain([params.name(), "keygen", "Key:16,x:16"], move |mut x, out| {
                let (k, x) = (x.array(), x.array());
                mark();
                out.put(&secret_key(scheme, k, x).public_key().y)
            });
        }
        // The public values are those of one honest signature. Key and root vary, so the proofs are not valid.
        let honest = secret_key(scheme, [4; 16], [5; 16]);
        let (key, mu) = (*honest.public_key(), honest.public_key().mu(b""));
        let Signature { chall3, iv_pre, .. } = Signature::parse(&key, &mu, &honest.sign_with(b"", &[0; 16])).unwrap();
        ops.plain([params.name(), "prove", "Key:16,Root:16"], move |mut x, out| {
            out.put(&prove(&key, &mu, x.array(), Gf128::from_bytes(x.array()), iv_pre, chall3))
        });
    }
}

/// Each input has a new public key and new randomness, such that grinding ends within `counters`.
pub fn signer(ops: &mut Ops, family: char, counters: u32) {
    // Only the timing test needs this, and the heap of scan is too small for the search.
    let counters = if system::FROM_MALLOC.load(Relaxed) { u32::MAX } else { counters };
    for scheme in Scheme::all().filter(|scheme| scheme.params.name().ends_with(family)) {
        let quick = move |mut x: Bytes| {
            let (k, mut prg) = (x.array(), Prg::new(x.array()));
            loop {
                let (x, rho) = (prg.bytes(), prg.bytes());
                let signature = secret_key(scheme, k, x).sign_with(b"", &rho);
                if u32::from_le_bytes(*signature.last_chunk().unwrap()) < counters {
                    return Work::default().secret(&k).public(&x).secret(&rho);
                }
            }
        };
        let name = format!("sign_{}", scheme.variant.name());
        ops.varying([scheme.params.name(), &name, "Key:16,seed:32"], quick, move |mut x, out| {
            let (key, rho) = (secret_key(scheme, x.array(), x.array()), x.array());
            mark();
            out.put(&key.sign_with(b"", &rho));
            true
        });
    }
}

/// The steps of `sign_with_coins` without the grinding.
fn prove(key: &PublicKey, mu: &hash::Digest, k: [u8; 16], root: Gf128, iv_pre: hash::Iv, chall3: Chall3) -> Vec<u8> {
    let (params, label) = (&key.scheme.params, key.label_for(mu));
    let iv = hash::iv(&iv_pre, &label);
    let u_hi = vole::derive_u_hi(params, root, &iv);
    let Commitment { tree, c, c_mult, correlation } = vole::commit(params, root, &u_hi, &iv);
    let com = hash::commitment(params, &tree.leaf_commitments);
    let chall1 = hash::chall1(&label, &com, &c, &c_mult, &iv_pre);
    let check = correlation.hash(&chall1);
    let witness = owf::extend_witness(params, &k, &key.x);
    let coefficients = quicksilver::coefficients(key, &witness, &correlation.v);
    let d = witness ^ &correlation.u;
    let [_, a @ ..] = quicksilver::respond(&hash::chall2(&chall1, &check, &d), &coefficients, &correlation);
    let opening = tree.open(chall3);
    Signature { c, c_mult, u_tilde: check.u, d, a, opening, chall3, iv_pre, ctr: 0 }.to_bytes(key, mu)
}

fn element(bytes: &[u8], i: usize) -> Gf128 {
    Gf128::from_bytes(bytes.as_chunks().0[i])
}

/// Appends an encoded share, of which the last three elements, the pairs' keys and the checksum are secret.
pub fn with_share(work: Work, share: &[u8], parties: usize) -> Work {
    let (public, secret) = share.split_at(share.len() - 80 - 32 * parties);
    work.public(&(share.len() as u64).to_le_bytes()).public(public).secret(secret)
}

/// An encoded share among three parties with other elements and pairs' keys.
fn with_secrets(share: &[u8], secrets: &[u8]) -> Vec<u8> {
    let body = [&share[..share.len() - 80 - 96], secrets].concat();
    [&body[..], &tagged_hash("threshold-faest key file", &[&body]).bytes::<32>()].concat()
}

/// Shares of one fixed key for one name of the group, dealt with the randomness `coins`.
pub fn split(scheme: Scheme, threshold: usize, parties: usize, coins: [u8; 32]) -> Vec<KeyShare> {
    let (secret, mut stream) = (secret_key(scheme, [4; 16], [5; 16]), Prg::new(coins));
    // The name is drawn after xi and the words of the coefficients.
    let mut source = |i, draw: &mut [u8]| if i == 1 + 6 * (threshold - 1) { draw.fill(1) } else { stream.fill(draw) };
    system::drawing(&mut source, || keygen::split(&secret, threshold, parties).unwrap())
}

pub fn rounds(ops: &mut Ops) {
    ops.plain(["potluck", "split", "Key:16,x:16,Coins:384"], |mut x, out| {
        let key = secret_key(PRIME_EM_128F, x.array(), x.array());
        mark();
        let shares = system::drawing(&mut system::from(x.0), || keygen::split(&key, 2, 3).unwrap());
        out.put(&shares[0].public_key().y);
    });
    let fixed = split(PRIME_EM_128F, 2, 3, [6; 32])[0].to_bytes().to_vec();
    for name in ["share_from_bytes", "share_to_bytes"] {
        let fixed = fixed.clone();
        let share = move |x: Bytes| with_share(Work::default(), &with_secrets(&fixed, x.0), 3);
        ops.prepared(["potluck", name, "Share:48,Pairs:96"], share, move |mut x, out| {
            let bytes = x.section();
            out.put(&bytes[bytes.len() - 32..]);
            if name == "share_from_bytes" {
                mark();
                return KeyShare::from_bytes(bytes).is_ok();
            }
            let Ok(key) = KeyShare::from_bytes(bytes) else { return false };
            mark();
            out.put(&key.to_bytes());
            true
        });
    }
    let quorum = PartySet::new([0, 1]);
    let cases = ",Case:forged|first|last";
    for (name, node_code, cases) in [
        ("round1", NodeCode::Table, ""),
        ("round2_table", NodeCode::Table, ""),
        ("round2_sketch", NodeCode::Sketch, ""),
        ("round2_reject", NodeCode::Table, cases),
    ] {
        // One presignature, message and challenge for all inputs.
        let keys = split(PRIME_EM_128F, 2, 3, [6; 32]);
        let made = replay::record(Work::default(), 3, [7; 32], |net| {
            let (key, everyone) = (&keys[net.me()], PartySet::all(3));
            let (store, request) = (MemoryStore::new(key), Request { node_code, ..Request::new(everyone, everyone, 1) });
            (potluck::presign(&mut Clear::new(net, [8; 32]), key, &store, &request).unwrap().remove(0), store)
        });
        let [(presignature, store), (_, second), _] = &made.1[..] else { unreachable!() };
        let (public, sid) = (*keys[0].public_key(), presignature.sid());
        let order = Order { sid, quorum, message: b"" };
        let shares = [(&keys[0], store), (&keys[1], second)].map(|(key, store)| potluck::round1(key, store, &order).unwrap());
        let ticket = presignature.tickets(&public, b"", &shares).unwrap()[0].to_bytes();
        let (share, record) = (keys[0].to_bytes().to_vec(), store.read(sid).unwrap().to_vec());
        // A message for which grinding ends within eight counters.
        let (chall2, a) = (record[record.len() - 72..].first_chunk().unwrap(), from_fn(|i| element(&ticket, i)));
        let counter = |message: &[u8]| LastHash::new(Variant::Prime, chall2, &a, &public.mu(message)).grind(&EM_128F);
        let message = (0u32..).map(u32::to_le_bytes).find(|message| counter(message).unwrap().0 < 8).unwrap();

        // The inputs replace the share, the pairs' keys and the seed. Checksums and MAC are made anew.
        let replace = move |mut x: Bytes| {
            let (secrets, seed, forged) = (x.slice(48 + 96), x.slice(32), x.array());
            let share = with_secrets(&share, secrets);
            let (terms, chall2) = (&record[..record.len() - 104], &record[record.len() - 72..][..56]);
            let fields = [SOURCE_CHECKSUM.as_bytes(), &sid, &[terms, seed, chall2].concat()];
            let checksum = tagged_hash("threshold-faest record", &fields).bytes::<16>();
            let (a, mu) = (&ticket[..16 * DEGREE], public.mu(&message));
            let block = |i: u32| [&i.to_le_bytes()[..], seed, &public.label(), &sid, &[0]].concat();
            let rows = [0, 1].map(|i| tagged_hash("tfaest seed PRF", &[&block(i)]).bytes::<128>()).concat();
            let elements = |bytes: &[u8]| from_fn::<_, 10, _>(|i| element(bytes, i));
            let mut mac = Gf128::dot(&elements(&rows), &elements(&[a, &mu, &1u128.to_le_bytes()].concat())).to_bytes();
            match x.0 {
                [] => {}
                [0] => mac = forged,
                &[case, ..] => near_miss(&mut mac, case),
            }
            let work = with_share(Work::default(), &share, 3).public(terms).secret(seed).public(chall2);
            work.secret(&checksum).public(a).secret(&mac)
        };
        // The rounds do not read the share, and round 2 does not read the pairs' keys. Both are marked all the same.
        let pairs = if name == "round1" { "Pairs" } else { "pairs" };
        let inputs = format!("share:48,{pairs}:96,Seed:32,forged:16{cases}");
        ops.prepared(["potluck", name, &inputs], replace, move |mut x, out| {
            let Ok(key) = KeyShare::from_bytes(x.section()) else { return false };
            let (record, ticket) = x.0.split_at(x.0.len() - Ticket::BYTES);
            let (store, mac, ticket) = (MemoryStore::new(&key), &ticket[16 * DEGREE..], Ticket::from_bytes(ticket).unwrap());
            store.insert(&[(sid, record.to_vec().into())]).unwrap();
            mark();
            let share = if name == "round1" {
                potluck::round1(&key, &store, &Order { sid, quorum, message: &message })
            } else {
                potluck::round2(&key, &store, sid, &message, &ticket)
            };
            out.put(mac);
            share.iter().for_each(|share| out.put(&share.to_bytes()));
            share.is_ok() == cases.is_empty()
        });
    }
}
