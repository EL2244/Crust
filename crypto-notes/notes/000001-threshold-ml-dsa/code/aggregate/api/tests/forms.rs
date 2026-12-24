//! A whole run of each form gives known bytes, which its verifier takes on the signed message and on no other.
mod common;
use aggregate::*;
use common::*;
use harness::stock::{Set, Signer};
use harness::vectors::Vectors;

/// The path also holds from experiments/aggregate-without-vector, which runs this file.
const VECTORS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../aggregate/api/vectors");

/// Compares the digests of a run, and checks each aggregate under the signed message and under another.
fn known(form: &str, run: &Run, verdict: impl Fn(&Text, &[u8]) -> bool) {
    let path = format!("{VECTORS}/{form}.txt");
    let mut v = Vectors::open(path, "SHAKE256 digests of the objects of one run.");
    v.digest("header", &run.header);
    v.digest("inner", &run.inner.concat());
    for (set, bytes) in ["small", "fast"].iter().zip(&run.aggregates) {
        v.digest(set, bytes);
        assert!(verdict(&text(b"yes"), bytes) && !verdict(&text(b"no"), bytes))
    }
    v.finish()
}
fn id(run: &Run) -> Id {
    Id::trusted(&run.id).unwrap()
}
/// Three inner proofs, on 7, 7 and 6 signers, fill the four places: the aggregator repeats the last.
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn two_layer_on_four_proofs() {
    let run = run_two_layer(&signers(3, 30), &groups(&indices(20, 30), 30, 7), &|_| text(b"yes"));
    let h = two_layer::open(&run.header, &id(&run)).unwrap();
    let systems = two_layer::load_for(&h);
    known("two-layer", &run, |t, b| {
        two_layer::verify(&systems, &h, &message(t), b, Need::MoreThan(1, 2)).is_ok()
    });
    let more =
        two_layer::verify(&systems, &h, &message(&text(b"yes")), &run.aggregates[0], Need::MoreThan(2, 3));
    assert_eq!(more.unwrap_err(), Refusal::BelowNeed)
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn ring() {
    let run = run_ring(&signers(3, 30), &[indices(20, 30)], &|_| text(b"yes"));
    let h = ring::open(&run.header, &id(&run)).unwrap();
    let systems = ring::load_for(&h);
    known("ring", &run, |t, b| ring::verify(&systems, &h, &message(t), b, ANY).is_ok())
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn tree() {
    let run = run_tree(&signers(3, 30), &groups(&indices(20, 30), 30, 5), &text(b"yes"), 1);
    let h = tree::open(&run.header, &id(&run)).unwrap();
    let systems = tree::load_for(&h);
    known("tree", &run, |t, b| tree::verify(&systems, &h, &message(t), b, ANY, tree::DEFAULT_DEPTH).is_ok());
    let shallow = tree::verify(&systems, &h, &message(&text(b"yes")), &run.aggregates[0], ANY, 2);
    assert_eq!(shallow.unwrap_err(), Refusal::TooDeep)
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn level3() {
    let run = run_level3(&signers(3, 30), &indices(20, 30), &text(b"yes"));
    let h = level3::open(&run.header, &id(&run)).unwrap();
    let systems = level3::load_for(&h);
    known("level3", &run, |t, b| level3::verify(&systems, &h, &message(t), b, ANY).is_ok())
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn any_keys() {
    let keys = signers(3, 20);
    let (run, systems) = (run_any(&keys, 6, 1, |_| text(b"yes")), any_keys::load());
    known("any-keys", &run, |t, b| {
        let held = entries(&keys, |_| t.clone());
        any_keys::verify(&systems, &held.iter().map(|x| (&x.0, &x.1)).collect::<Vec<_>>(), b).is_ok()
    });
    let (pk, m) = (keys[0].public_key().try_into().unwrap(), any_keys::Message::new(b"", b"m").unwrap());
    let prover = any_keys::Prover::new(6, threads()).unwrap();
    let proved = |signer: usize| {
        let sig = keys[signer].sign(b"", b"m").try_into().unwrap();
        prover.prove_inner(&[any_keys::Signed { pk: &pk, message: &m, sig: &sig }]).err()
    };
    assert_eq!((proved(0), proved(1)), (None, Some(any_keys::NoProof::Entry(0))))
}

/// A middle proof is refused after any change, on another message and under another list, and depth is capped.
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn middle_proofs() {
    let (keys, t) = (signers(3, 6), text(b"yes"));
    let listed = tree::register(&list(&keys), drawn(), &Threads).unwrap();
    let (h, m) = (listed.header(), message(&t));
    let (aggregator, mut prover) =
        (tree::Aggregator::new(h, threads()).unwrap(), tree::Prover::new(&listed, threads()).unwrap());
    let mut wrap = |i: usize| {
        let checked = tree::check_signature(&listed, &m, i as u32, &keys[i].sign(&t.ctx, &t.body)).unwrap();
        let inner = aggregator.check_inner(&m, &prover.prove_inner(&[checked]).unwrap()).unwrap();
        aggregator.wrap(&inner).unwrap()
    };
    let (a, b) = (wrap(0), wrap(1));
    let refused = Some(Refusal::Proof(Failure::Check(Check::MiddleProof)));
    let (x, y) = (aggregator.check_middle(&m, &a).unwrap(), aggregator.check_middle(&m, &b).unwrap());
    for at in [1, 2, 3, 11, 40, a.len() / 2, a.len() - 1] {
        let mut changed = a.clone();
        changed[at] ^= 2;
        assert_eq!(aggregator.check_middle(&m, &changed).err(), refused, "byte {at}")
    }
    assert_eq!(aggregator.check_middle(&m, &a[1..]).err(), Some(Refusal::Length));
    assert_eq!(aggregator.check_middle(&message(&text(b"no")), &a).err(), refused);
    let other = tree::register(&list(&keys), Salt::Hashed, &Threads).unwrap();
    assert_eq!(tree::Aggregator::new(other.header(), threads()).unwrap().check_middle(&m, &a).err(), refused);

    assert_eq!(aggregator.join(&x, &x, tree::Order::Straight).err(), Some(tree::ProveError::Overlap));
    let joined = aggregator.join(&x, &y, tree::Order::Straight).unwrap();
    let mut shallow = joined.clone();
    shallow[1] = a[1];
    assert_eq!(
        aggregator.check_middle(&m, &shallow).err(),
        refused,
        "a join that claims the level of a wrap"
    );
    let z = aggregator.check_middle(&m, &joined).unwrap();
    let (bytes, systems) =
        (aggregator.aggregate(&[&z], tree::ParameterSet::Fast).unwrap(), tree::load_for(h));
    assert!(tree::verify(&systems, h, &m, &bytes, ANY, z.depth()).is_ok());
    assert_eq!(tree::verify(&systems, h, &m, &bytes, ANY, z.depth() - 1).err(), Some(Refusal::TooDeep));
    let lower = [&bytes[..1], &[z.depth() - 1], &bytes[2..]].concat();
    assert!(matches!(tree::verify(&systems, h, &m, &lower, ANY, z.depth()), Err(Refusal::Proof(_))))
}

/// The keys of the inner verifiers are those that the specifications print.
#[test]
fn inner_keys() {
    use aggregate_prove::lattice::inner::system::InnerSystem as Module;
    use aggregate_prove_ring::lattice::inner::system::InnerSystem as Ring;
    let path = format!("{VECTORS}/inner-keys.txt");
    let mut v = Vectors::open(path, "The key of the inner verifier, by version and size, as words.");
    let read =
        |name: &str| std::fs::read_to_string(format!("{}/../../../specs/{name}", env!("CARGO_MANIFEST_DIR")));
    let (others, main) =
        (read("aggregate-pinned-values.md").unwrap(), read("aggregate-inner-proof.md").unwrap());
    let mut put = |version: u64, nu: usize, key: &[u64]| {
        let words: Vec<_> = key.iter().map(|w| format!("{w:016x}")).collect();
        let section = |k: usize| others.split("\n## ").nth(k).unwrap();
        let (text, name) = match version {
            0x7d => (main.split_once(&format!("\nnu = {nu}\n")).unwrap().1, "  vk ".into()),
            0x77 => (section(1), format!("vk, nu = {nu} ")),
            0x6b => (section(2), format!("vk, nu = {nu} ")),
            0x6f => (section(3), format!("vk, ln = {nu} ")),
            _ => (section(4), format!("vk, nu = {nu} ")),
        };
        let line = text.lines().find(|l| l.starts_with(&name)).unwrap();
        assert!(line.ends_with(&words.join(" ")), "version {version:x} at 2^{nu} slots");
        v.text(&format!("{version:x}-{nu}"), &words.join(" "))
    };
    [8, 10, 12].into_iter().for_each(|nu| put(0x7d, nu, &Module::registered(nu).for_version(0x7d).setup.vk));
    for (version, nu) in [(0x77, 8), (0x77, 10), (0x77, 12), (0x6f, 8), (0x6f, 10), (0x6b, 8), (0x6b, 10)] {
        put(version, nu, &Ring::registered(nu).for_version(version).setup.vk)
    }
    [6, 8, 10].into_iter().for_each(|nu| put(0x79, nu, &Ring::any(nu).setup.vk));
    v.finish()
}

/// The builder refuses a parameter set with one query too few.
#[test]
fn a_weaker_set_is_refused() {
    use aggregate_prove::forms::{levels::outer_spec, pinned::pinned_two_layer, two_layer::*};
    use aggregate_prove::outer::terms::extracted;
    let pinned = pinned_two_layer(Class { lc: 8, ln: 8 }).unwrap().remove(0);
    let (form, kind, key) = pinned.at(ParamSet::Small).unwrap();
    let spec = |byte, text| outer_spec(kind.params.lay, byte, text).unwrap();
    let build = |text| TwoLayerProver::build(form, pinned.base.st, spec(16, text), &extracted);
    assert!(include_str!("../levels.txt").contains("7d-c16 framed 401:6,11,411,21:5,15,86,16\n"));
    let own = build("401:6,11,411,21:5,15,86,16").unwrap();
    assert_eq!(own.sys.key, *key);
    assert!(build("401:6,11,411,20:5,15,86,16").is_err());
    assert!(own.with_set(ParamSet::Fast, spec(18, "401:6,8,342,30:5,13,402,18")).is_err())
}

/// The list of three keys among the known answers of the specifications.
#[test]
fn the_list_of_three_keys() {
    let keys: Vec<_> = (0..3).map(|i| Signer::from_seed(Set::MlDsa65, &[i; 32])).collect();
    let begins = |k: KeyList| harness::hex(&k.header().id().to_bytes()[..8]);
    assert_eq!(begins(two_layer::register(&list(&keys), drawn(), &Threads).unwrap()), "2cedd44a14d29754");
    assert_eq!(begins(tree::register(&list(&keys), drawn(), &Threads).unwrap()), "4dd1b89118cb641d")
}
