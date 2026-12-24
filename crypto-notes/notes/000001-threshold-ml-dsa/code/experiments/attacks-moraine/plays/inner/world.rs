//! The parties around the plays: honest signers with their log, a registered list, and the verifiers.
use super::eng::api::inner::{check_here, inner_bytes};
use super::eng::api::two_layer::aggregate_bytes;
use super::eng::forms::common::{InnerWitness, check_inner_each, inner_words, key_table, salt_of};
use super::eng::forms::inner::wirings::StackedInner;
use super::eng::forms::messages::{Words, slots};
use super::eng::forms::pinned::{pieces, point, prefix, shapes};
use super::eng::forms::systems::DATA_CODE;
use super::eng::forms::two_layer::*;
use super::eng::lattice::inner::key_table::KeyTable;
use super::eng::lattice::inner::system::{InnerSystem, Parts, prove_from};
use super::eng::outer::context::Shape;
use super::eng::outer::field::E;
use super::eng::outer::layout::{Layout, Stack};
use super::eng::outer::params::Params;
use super::eng::outer::place::{Goal, place_fit};
use super::eng::outer::system::System;
use super::eng::outer::terms::{Pack, extracted};
use super::{MODULE, NAME, eng, form, pins};
use aggregate_reference as reference;
use aggregate_verify::prover as read;
use aggregate_verify::prover::SystemPin;
use aggregate_verify::{Header, Message, Need, PublicKey, Salt};
use core::num::NonZeroU64;
use mldsa::Set::MlDsa65;
use mldsa::sign::SigningKey;
use std::sync::{Mutex, OnceLock};

pub type Pk = [u8; 1952];
pub type Sig = [u8; 3309];
pub const CTX: &[u8] = b"play";
/// The honest keys of a list.
pub const N: usize = 24;

pub fn keys(owner: u8, n: usize) -> Vec<(Pk, SigningKey)> {
    let pair = |i: usize| {
        let (mut seed, mut pk, mut sk) = ([owner; 32], [0; 1952], [0; 4032]);
        seed[0] = i as u8;
        assert!(mldsa::sign::keygen(MlDsa65, &seed, &mut pk, &mut sk));
        (pk, SigningKey::expand(MlDsa65, &sk).unwrap())
    };
    (0..n).map(pair).collect()
}
/// A signature on the message under the hash of this public key.
pub fn sign(key: &SigningKey, pk: &Pk, formatted: &[u8]) -> Sig {
    let mut sig = [0; 3309];
    assert!(key.sign_mu(&mldsa::hash::mu_internal(&mldsa::hash::tr(pk), formatted), &[0; 32], &mut sig));
    sig
}
/// A message of 120 bytes that begins with this text.
pub fn message(text: &str) -> Message {
    Message::new(CTX, format!("{text:<114}").as_bytes()).unwrap()
}
pub fn print(play: &str, outcome: &str) {
    println!("play: {NAME}: {play}: {outcome}")
}

/// The honest signers. They keep each pair that they sign.
pub struct Signers {
    keys: Vec<(Pk, SigningKey)>,
    log: Mutex<Vec<(u32, Message)>>,
}
impl Signers {
    pub fn new() -> Self {
        Self { keys: keys(1, N), log: Mutex::default() }
    }
    pub fn public(&self) -> Vec<Pk> {
        self.keys.iter().map(|k| k.0).collect()
    }
    pub fn sign_all(&self, m: &Message) -> Vec<Sig> {
        self.log.lock().unwrap().extend((0..N as u32).map(|i| (i, m.clone())));
        self.keys.iter().map(|k| sign(&k.1, &k.0, read::bytes_of(m))).collect()
    }
    /// What a check gave: its refusal, or its indices with the count of those that did not sign the message.
    pub fn read(&self, m: &Message, got: Result<Vec<u32>, String>) -> String {
        let log = self.log.lock().unwrap();
        let fresh =
            |at: &[u32]| at.iter().filter(|&&i| i < N as u32 && !log.contains(&(i, m.clone()))).count();
        got.map_or_else(
            |e| format!("refuses ({e})"),
            |at| format!("gives {} indices, {} unsigned", at.len(), fresh(&at)),
        )
    }
}

/// A layout for a circuit that does not fit the pinned one.
pub fn placed(
    sys: InnerSystem,
    st: Stack,
    r: &Params,
    k0: usize,
    record: impl Fn(&StackedInner) -> Shape,
) -> Layout {
    let goal = Goal { lu: (r.lay.lu, r.lay.lu), k0: Some(k0), ..Default::default() };
    place_fit(record(&StackedInner { sys, st, ty0: DATA_CODE }), &goal).lay
}
/// The pin and the three files of a system, as the verifier loads them.
pub fn repinned(s: &System, label: u64, mut pin: SystemPin) -> (SystemPin, [&'static [u8]; 3]) {
    let bytes = |w: Vec<u64>| w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    (pin.pin.key, pin.pin.nv) = (s.key, s.st.vars() as u32);
    pin.pin.value = point(s)[4 * s.st.vars()..].try_into().unwrap();
    pin.pin.max_words = eng::outer::most_words::most_words(&s.st, &s.kinds[0]) as u32;
    (pin, [bytes(prefix(s, label)), s.terms.encode(), bytes(pieces(s))].map(|f| &*f.leak()))
}

/// The system for one inner proof of 256 slots at the fast parameters, built from the circuits of this run.
pub struct Built {
    pub q: TwoLayerProver,
    loaded: form::Systems,
    tied: Option<reference::tables::Tied>,
    tables: Option<reference::inner::Tables>,
    pub pinned: bool,
}
pub fn built() -> &'static Built {
    static BUILT: OnceLock<Built> = OnceLock::new();
    BUILT.get_or_init(|| {
        let f = Form { class: Class { lc: 8, ln: 8 }, k: 1, param_set: ParamSet::Fast };
        let pin = *pins().iter().find(|p| p.class == f.byte()).unwrap();
        let (st, mut sets) = shapes(pin.pin.prefix()).unwrap();
        let r = sets.remove(0);
        let q = TwoLayerProver::build(f, st, r.clone(), &extracted).unwrap_or_else(|_| {
            let lay =
                placed(InnerSystem::registered(8), st, &r, FIRST_FOLDS, |base| record(f.class, 1, base));
            TwoLayerProver::build(f, st, Params { lay, ..r }, &extracted).unwrap()
        });
        let (s, list) = (&q.sys, read::plain_terms(&pin.pin).unwrap());
        let (pinned, (pin, files)) = (s.key == pin.pin.key, repinned(s, f.label(), pin));
        let loaded = read::given(eng::api::TWO_LAYER, pin, files);
        if !MODULE {
            return Built { q, loaded, tied: None, tables: None, pinned };
        }
        let part = |kind| aggregate_vectors::file("two-layer", kind, "8");
        let tables = reference::inner::Tables::load(&part("kw0"), &part("kw1"), &part("clear-at"), &list);
        let (mut own, l) = (reference::constants::system(f.byte()).unwrap(), s.kinds[0].params.lay);
        (own.big_mu, own.big_mr, own.mu, own.nb, own.na) = (s.st.mu, s.st.m, l.mu, l.nb, l.na);
        (own.m, own.sl, own.cut, own.key) = (l.m(), l.sl, l.cut as u64, s.key);
        *reference::constants::REBUILT.lock().unwrap() = Some(own);
        let tied = reference::tables::load(&eng::outer::plain_lists::write(&s.terms));
        assert!(tables.is_some() && tied.as_ref().is_some_and(|t| t.serves().contains(&f.byte())));
        Built { q, loaded, tied, tables, pinned }
    })
}

/// A registered list, with what anyone computes from its keys and its salt.
pub struct List {
    pub pks: Vec<Pk>,
    pub header: Header,
    pub table: KeyTable,
    pub base: InnerSystem,
}
impl List {
    pub fn register(pks: Vec<Pk>, salt: Salt) -> Self {
        let listed: Vec<_> = pks.iter().map(|pk| (PublicKey::new(pk), NonZeroU64::MIN)).collect();
        let header = form::register(&listed, salt, &attacks_moraine::Pool).unwrap().header().clone();
        let mut base = InnerSystem::registered(8);
        base.set_each();
        base.set_salt(&salt_of(&read::sigma(&header)));
        let table = key_table(&base, &pks.iter().collect::<Vec<_>>(), &read::sigma(&header)).unwrap();
        Self { pks, header, table, base }
    }
    pub fn digest(&self, m: &Message) -> [u64; 7] {
        read::message_digest(&self.header, &[m; N]).unwrap()
    }
    /// An inner proof for indices 0 to N - 1, whose transcript names one message and whose slots hold another.
    pub fn prove(
        &self,
        table: &KeyTable,
        named: &Message,
        held: &Message,
        sigs: &[Sig],
        parts: &Parts,
    ) -> Vec<u64> {
        let (at, sigs): (Vec<_>, Vec<_>) = sigs.iter().enumerate().unzip();
        let each = Some((&self.digest(named)[..], &rows(held)[..]));
        prove_from(&self.base, table, &at, &sigs, each, [0; 4], parts).unwrap()
    }
    pub fn honest(&self, m: &Message, sigs: &[Sig]) -> Vec<u64> {
        self.prove(&self.table, m, m, sigs, &plain(&self.table))
    }
    /// The witness of an outer proof, with this value for the message table.
    pub fn witness(&self, m: &Message, value: E, proof: &[u64]) -> InnerWitness {
        InnerWitness {
            lanes: [&self.digest(m)[..], &value.0].concat(),
            com: self.table.com_words(),
            bits: self.base.bitmap(&(0..N).collect::<Vec<_>>()),
            proof: proof.to_vec(),
            ..Default::default()
        }
    }
    /// An aggregate over this witness, whose fold runs on the table of this message. The prover tests nothing.
    pub fn aggregate(&self, m: &Message, inner: &InnerWitness) -> Vec<u8> {
        let (q, w) = (&built().q, Witness::filled(1, &self.base.salt, vec![inner.clone()]));
        let id = read::id_words(&self.header);
        let pf = (0..8).find_map(|retry| q.prove(ParamSet::Fast, &w, &[&rows(m)], id, retry).ok()).unwrap();
        aggregate_bytes(q, ParamSet::Fast, &self.header, &[(inner, 0)], &pf).unwrap()
    }
    fn opened(&self) -> reference::register::Header {
        reference::register::open(&self.header.to_bytes(), &self.header.id().to_bytes()).unwrap()
    }
    /// CheckInner. The reference verifier must agree.
    pub fn check_inner(&self, m: &Message, proof: &[u64]) -> Result<Vec<u32>, String> {
        let w = self.witness(m, E::ZERO, proof);
        let bytes = inner_bytes(&w);
        let got = check_here(&self.header, &self.base, inner_words(&self.base), m.into(), &bytes);
        let got = got.ok().map(|x| x.indices().collect::<Vec<_>>());
        if let Some(tables) = &built().tables {
            let pairs: Vec<_> = (0..N).map(|i| (i, read::bytes_of(m))).collect();
            let other = reference::inner::check_inner(&self.opened(), &pairs, &bytes, tables).ok();
            assert_eq!(got, other.map(|at| at.into_iter().map(|i| i as u32).collect()))
        }
        let test =
            || check_inner_each(&self.base, &self.base.salt, &w.lanes[..7], &w, |x, y| table_value(m, x, y));
        got.ok_or_else(|| test().unwrap_err().into())
    }
    /// Verify. The reference verifier must agree.
    pub fn verify(&self, m: &Message, bytes: &[u8]) -> Result<Vec<u32>, String> {
        let got = form::verify(&built().loaded, &self.header, m, bytes, Need::AtLeast(NonZeroU64::MIN));
        let got = got.map(|x| x.indices().collect::<Vec<_>>()).map_err(|e| format!("{e:?}"));
        if let Some(tied) = &built().tied {
            use reference::aggregate::{Need, verify};
            let tied = core::slice::from_ref(tied);
            let other = verify(&self.opened(), tied, read::bytes_of(m), bytes, Need::AtLeast(1)).ok();
            assert_eq!(got.clone().ok(), other.map(|at| at.into_iter().map(|i| i as u32).collect()))
        }
        got
    }
}
pub fn rows(m: &Message) -> Vec<Words> {
    slots([*read::words_of(m); N])
}
pub fn plain(table: &KeyTable) -> Parts<'_> {
    Parts { keys: &table.keys, sums: &|_| (), words: &|_| () }
}
/// The message table of N copies of the message, at a point.
pub fn table_value(m: &Message, slot: &[E], row: &[E]) -> E {
    let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
    E(read::message_table_value(eng::api::TWO_LAYER, &[m; N], &limbs(slot), &limbs(row)).unwrap())
}
