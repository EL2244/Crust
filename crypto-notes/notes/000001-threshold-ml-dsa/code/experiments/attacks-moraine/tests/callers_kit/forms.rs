//! One way to list keys, aggregate votes and check, over the public calls of four forms.
use crate::parties::{Key, Sig, Text};
use aggregate::two_layer as two;
use aggregate::{Id, KeyList, Need, PairList, PublicKey, Salt, Signers};
use attacks_moraine::Pool;
use core::cell::RefCell;
use core::num::{NonZeroU64, NonZeroUsize};
use flat_prove_registered::registered as proved;
use flat_verify::{Held, Kind, Messages};
use flat_verify_registered::registered as derived;

/// Two layers on the module digest, and three flat forms at category 1.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Form {
    TwoLayers,
    Flat,
    FlatDigest,
    FlatRegistered,
}
/// Those of these forms that this run plays. Forms that register take minutes without vector instructions, so such a
/// build plays them under tools/variants.py alone.
pub fn played(forms: &[Form]) -> Vec<Form> {
    let all = cfg!(target_feature = "avx512vbmi2") || std::env::var_os("PLAY_REPORT").is_some();
    let (now, left): (Vec<_>, _) =
        forms.iter().partition(|f| all || matches!(f, Form::Flat | Form::FlatDigest));
    if !left.is_empty() {
        println!("left out in this build: {left:?}")
    }
    now
}

pub fn threads() -> NonZeroUsize {
    std::thread::available_parallelism().unwrap()
}
pub fn weighted(keys: &[Key], weights: &[u64]) -> Vec<(PublicKey, NonZeroU64)> {
    keys.iter().zip(weights).map(|(k, &w)| (PublicKey::new(k), NonZeroU64::new(w).unwrap())).collect()
}
pub fn at_least(weight: u64) -> Need {
    Need::AtLeast(NonZeroU64::new(weight).unwrap())
}
/// The drawn salt with this number.
pub fn drawn(number: u8) -> Salt {
    let mut bytes = [0; 56];
    mldsa::keccak::Xof::shake256().with(b"a drawn salt").with(&[number]).finish().squeeze(&mut bytes);
    Salt::Drawn(bytes)
}
/// A refusal by its name. Of a refused proof the failed check is left out.
pub fn named<T, E: core::fmt::Debug>(r: Result<T, E>) -> Result<T, String> {
    r.map_err(|e| format!("{e:?}")).map_err(|e| if e.starts_with("Proof") { "Proof".into() } else { e })
}

/// What a verifier trusts for a list: an identifier, or the keys.
#[derive(Clone, PartialEq)]
pub enum Trusted {
    Id(Vec<u8>),
    Keys(Vec<Key>),
}
/// What travels to a verifier: the header, in the forms that register, and the aggregate.
#[derive(Clone)]
pub struct Sent {
    pub header: Vec<u8>,
    pub aggregate: Vec<u8>,
}

/// A list after Register, Hold or Derive.
pub struct Listed {
    form: Form,
    keys: Vec<Key>,
    held: Kept,
}
enum Kept {
    /// The list, and its prover and aggregator from their first use on.
    Two(KeyList, RefCell<Option<Box<(two::Prover, two::Aggregator)>>>),
    Keys(Held),
    Table(Box<derived::KeyTable>),
}
impl Listed {
    /// The flat forms read neither weights nor salt.
    pub fn new(form: Form, keys: &[Key], weights: &[u64], salt: Salt) -> Result<Self, String> {
        let held = match form {
            Form::TwoLayers => {
                Kept::Two(named(two::register(&weighted(keys, weights), salt, &Pool))?, RefCell::new(None))
            }
            Form::Flat | Form::FlatDigest => Kept::Keys(named(Held::hold(keys, &flat_prove::Pool))?),
            Form::FlatRegistered => {
                Kept::Table(Box::new(named(derived::KeyTable::derive(keys, &flat_prove_registered::Pool))?))
            }
        };
        Ok(Self { form, keys: keys.to_vec(), held })
    }
    pub fn trusted(&self) -> Trusted {
        match &self.held {
            Kept::Two(list, _) => Trusted::Id(list.header().id().to_bytes().to_vec()),
            Kept::Keys(_) => Trusted::Keys(self.keys.clone()),
            Kept::Table(table) => Trusted::Id(table.id().to_vec()),
        }
    }
    pub fn header(&self) -> Vec<u8> {
        match &self.held {
            Kept::Two(list, _) => list.header().to_bytes(),
            Kept::Keys(_) => Vec::new(),
            Kept::Table(table) => table.header().bytes(),
        }
    }
    /// The aggregate of votes on one text, by rising index.
    pub fn aggregate(&self, text: &Text, votes: &[(usize, Sig)]) -> Result<Sent, String> {
        let (indices, signatures): (Vec<_>, Vec<_>) = votes.iter().map(|v| (v.0, &v.1)).unzip();
        let (keys, indices, signatures, message) =
            (&self.keys[..], &indices[..], &signatures[..], &text.bytes());
        let aggregate = match &self.held {
            Kept::Two(..) => self.each(&[votes.iter().map(|v| (v.0, text.clone(), v.1)).collect()])?.1,
            Kept::Keys(held) => {
                let votes =
                    flat_prove::Votes { keys, held, indices, messages: Messages::One(message), signatures };
                named(flat_prove::Prover::default().aggregate(kind(self.form), votes))?
            }
            Kept::Table(key_table) => {
                let votes = proved::Votes { keys, key_table, indices, message, signatures };
                named(proved::Prover::default().aggregate(votes))?
            }
        };
        Ok(Sent { header: self.header(), aggregate })
    }
    /// Two layers: an aggregate over pair lists, with one inner proof for each.
    pub fn each(&self, lists: &[Vec<(usize, Text, Sig)>]) -> Result<(Vec<PairList>, Vec<u8>), String> {
        let Kept::Two(list, provers) = &self.held else { panic!("pair lists belong to two layers") };
        let check =
            |v: &(usize, Text, Sig)| named(two::check_signature(list, &v.1.message(), v.0 as u32, &v.2));
        let checked: Vec<Vec<_>> =
            lists.iter().map(|votes| votes.iter().map(check).collect()).collect::<Result<_, _>>()?;
        let mut provers = provers.borrow_mut();
        let set_up = || {
            let prover = two::Prover::new(list, threads()).unwrap();
            Box::new((prover, two::Aggregator::new(list.header(), threads()).unwrap()))
        };
        let (prover, aggregator) = &mut **provers.get_or_insert_with(set_up);
        let (mut pairs, mut inner) = (Vec::new(), Vec::new());
        for (votes, checked) in lists.iter().zip(&checked) {
            let proof = named(prover.prove_inner(checked))?;
            pairs.push(named(PairList::new(votes.iter().map(|v| (v.0 as u32, v.1.message()))))?);
            inner.push(named(aggregator.check_inner(&pairs[pairs.len() - 1], &proof))?)
        }
        let numbered: Vec<_> = inner.iter().zip(0..).collect();
        Ok((pairs, named(aggregator.aggregate(&numbered, two::ParameterSet::Fast))?))
    }
}
fn kind(form: Form) -> Kind {
    if form == Form::Flat { Kind::NoDigest } else { Kind::WithDigest }
}

/// The identifier of a header, which anyone can compute.
pub fn id_of(form: Form, header: &[u8]) -> Trusted {
    let words = aggregate_reference::words_of(header);
    let id = match form {
        Form::TwoLayers => aggregate_reference::oracle::identifier(header).to_vec(),
        _ => flat_verify_registered::oracle::flat_id(&words).map(u64::to_le_bytes).concat(),
    };
    Trusted::Id(id)
}

/// Verify of a flat form: the set indices.
pub fn flat(form: Form, trusted: &Trusted, text: &Text, sent: &Sent) -> Result<Vec<usize>, String> {
    let message = &text.bytes();
    match trusted {
        Trusted::Id(id) => {
            named(derived::verify(id, &sent.header, message, &sent.aggregate, &flat_prove_registered::Pool))
        }
        Trusted::Keys(keys) => {
            let (held, run) = (named(Held::hold(keys, &flat_prove::Pool))?, &flat_prove::Pool);
            named(flat_verify::verify(kind(form), &held, Messages::One(message), &sent.aggregate, run))
        }
    }
}
/// Verify: the indices, if they meet the need. Two layers read weights from the header. In the flat forms the caller
/// sums the weights that it gives, and a caller with the keys counts each key once.
pub fn verify(
    form: Form,
    trusted: &Trusted,
    text: &Text,
    sent: &Sent,
    need: u64,
    weights: &[u64],
) -> Result<Vec<usize>, String> {
    if form == Form::TwoLayers {
        return signers(trusted, text, sent, at_least(need)).map(|s| indices(&s));
    }
    let set = flat(form, trusted, text, sent)?;
    let first = |i: usize| match trusted {
        Trusted::Keys(keys) => set.iter().all(|&j| j >= i || keys[j] != keys[i]),
        Trusted::Id(_) => true,
    };
    let weight: u64 = set.iter().filter(|&&i| first(i)).map(|&i| weights[i]).sum();
    if weight >= need { Ok(set) } else { Err("BelowNeed".into()) }
}
pub fn opened(trusted: &Trusted, header: &[u8]) -> Result<aggregate::Header, String> {
    let Trusted::Id(id) = trusted else { panic!("two layers trust an identifier") };
    named(two::open(header, &Id::trusted(id).unwrap()))
}
/// Open and Verify of two layers.
pub fn signers(trusted: &Trusted, text: &Text, sent: &Sent, need: Need) -> Result<Signers, String> {
    let header = opened(trusted, &sent.header)?;
    named(two::verify(&two::load_for(&header), &header, &text.message(), &sent.aggregate, need))
}
pub fn indices(signers: &Signers) -> Vec<usize> {
    signers.indices().map(|i| i as usize).collect()
}
