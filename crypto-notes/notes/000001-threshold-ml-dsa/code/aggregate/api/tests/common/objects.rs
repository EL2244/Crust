//! The files of the shared vectors, made by the provers. Aggregates with a false step or with nonces at the edge of
//! their test, and the values in the cases that are fitted to a proof, need the feature cheat.
#![cfg_attr(not(feature = "cheat"), allow(unused_variables))]
use super::*;
use aggregate_vectors::{MESSAGE_FORMS, cases, folder};
use core::cell::LazyCell;
use sha2::Digest;

/// The files of one form that a caller wants, by name.
pub struct Files<'a> {
    form: &'a str,
    wanted: &'a dyn Fn(&str) -> bool,
    put: &'a mut dyn FnMut(&str, Vec<u8>),
}
impl Files<'_> {
    fn add(&mut self, name: &str, make: impl FnOnce() -> Vec<u8>) {
        let name = format!("{name}.dat");
        if (self.wanted)(&name) {
            (self.put)(&name, make())
        }
    }
    fn header(&mut self, name: &str, h: impl Fn() -> Vec<u8>) {
        self.add(&format!("header-{name}"), &h);
        self.add(&format!("id-{name}"), || id_of(&h()))
    }
    fn list(&mut self, name: &str, pairs: &Pairs) {
        let pair = |(i, x): &(usize, Text)| [head(*i, x), vec![x.body.len() as u8], x.body.clone()].concat();
        self.add(&format!("list-{name}"), || pairs.iter().flat_map(pair).collect())
    }
    /// The stored cases with new values. fitted gives the start of a case's name, and the text between two marks.
    #[cfg(feature = "cheat")]
    fn cases(&mut self, fitted: impl FnOnce() -> Vec<(&'static str, &'static str, String, &'static str)>) {
        if !(self.wanted)("cases.json") {
            return;
        }
        let mut all = std::fs::read_to_string(folder().join(self.form).join("cases.json")).unwrap();
        for (name, from, new, to) in fitted() {
            let case = all.find(&format!("{{\"case\": \"{name}")).unwrap();
            let start = case + all[case..].lines().next().unwrap().find(from).unwrap() + from.len();
            let end = start + all[start..].find(to).unwrap();
            all.replace_range(start..end, &new)
        }
        (self.put)("cases.json", all.into())
    }
}
/// Makes the wanted files of a form, and hands each to put.
pub fn make(form: &str, wanted: &dyn Fn(&str) -> bool, put: &mut dyn FnMut(&str, Vec<u8>)) {
    let files = &mut Files { form, wanted, put };
    match form {
        "two-layer" => two_layer_files(files),
        "ring" => ring_files(files),
        "tree" => tree_files(files),
        "level3" => level3_files(files),
        _ => any_keys_files(files),
    }
}
/// Makes the wanted files of a form, panics if one differs from the stored file, and gives their names.
pub fn made_again(form: &str, wanted: &dyn Fn(&str) -> bool) -> Vec<String> {
    let mut names = Vec::new();
    make(form, wanted, &mut |name, bytes| {
        assert!(std::fs::read(folder().join(form).join(name)).unwrap() == bytes, "{form}/{name}");
        names.push(name.to_string())
    });
    names
}

/// Indices with their messages, by rising index.
type Pairs = Vec<(usize, Text)>;
/// The body of the message that most cases take, and of another one.
const BODY: [u8; 32] = [0x5e; 32];
const OTHER: [u8; 32] = [0x5f; 32];

fn on(body: &[u8], indices: impl IntoIterator<Item = usize>) -> Pairs {
    indices.into_iter().map(|i| (i, text(body))).collect()
}
/// A pure message under the empty context whose M' has this many bytes. The body begins with i.
fn sized(i: usize, len: usize) -> Text {
    let rest = (0..).map(|j: u32| (i as u32 ^ j << 16).wrapping_mul(0x9e37_79b1).to_be_bytes()[0]);
    let body = (i as u32).to_le_bytes().into_iter().chain(rest).take(len - 2).collect();
    Text { form: "pure".into(), ctx: vec![], body }
}
/// A message for each index. Most are short, and each sixteenth takes one of this many lengths from 7 on.
fn apart(indices: impl IntoIterator<Item = usize>, lengths: usize) -> Pairs {
    let len = |i: usize| if i % 16 == 5 { 7 + i / 16 * 37 % lengths } else { [12, 20, 34, 48][i % 4] };
    indices.into_iter().map(|i| (i, sized(i, len(i)))).collect()
}
/// More than two thirds of n indices.
fn most_of(n: usize) -> Vec<usize> {
    indices(n - (n - 1) / 3, n)
}
/// The same on the usual message, in parts of this many indices.
fn most_in_parts(n: usize, part: usize) -> Vec<Pairs> {
    most_of(n).chunk_by(|x, y| x / part == y / part).map(|x| on(&BODY, x.iter().copied())).collect()
}
fn head(i: usize, x: &Text) -> Vec<u8> {
    let form = MESSAGE_FORMS.iter().position(|f| *f == x.form).unwrap() as u8;
    [&(i as u32).to_le_bytes()[..], &[form, x.ctx.len() as u8], &x.ctx].concat()
}
/// The identifier of these bytes, which need not form a header.
fn id_of(bytes: &[u8]) -> Vec<u8> {
    let mut first = b"aggregate/id".to_vec();
    first.resize(128, 0);
    sha2::Sha512::digest([&first, &(bytes.len() as u64 / 8).to_le_bytes()[..], bytes].concat()).to_vec()
}
/// The bytes of a header with another count of indices.
fn recounted(h: &Header, n: u32) -> Vec<u8> {
    let mut b = h.to_bytes();
    b[4..8].copy_from_slice(&n.to_le_bytes());
    b
}
/// The first set among 257 changes whose values add up to zero. Each value has 256 bits, so there is one.
#[cfg(feature = "cheat")]
fn unseen(value: impl Fn(usize) -> [u64; 4]) -> Vec<usize> {
    let bit = |x: &[u64; 4], j: usize| x[j / 64] >> (j % 64) & 1 == 1;
    let mut rows: Vec<(usize, [u64; 4], [bool; 257])> = Vec::new();
    for i in 0..257 {
        let (mut x, mut set) = (value(i), core::array::from_fn(|j| i == j));
        for (lead, y, more) in &rows {
            if bit(&x, *lead) {
                (x, set) = (core::array::from_fn(|j| x[j] ^ y[j]), core::array::from_fn(|j| set[j] ^ more[j]))
            }
        }
        match (0..256).find(|&j| bit(&x, j)) {
            Some(lead) => rows.push((lead, x, set)),
            None => return (0..257).filter(|&j| set[j]).collect(),
        }
    }
    unreachable!()
}
#[cfg(feature = "cheat")]
fn flipped(bytes: &[u8], bits: &[usize]) -> Vec<u8> {
    let mut b = bytes.to_vec();
    bits.iter().for_each(|i| b[i / 8] ^= 1 << (i % 8));
    b
}

/// The signers and the registered list of a header that the cases describe.
struct Listed {
    signers: Vec<Signer>,
    keys: KeyList,
}
/// The calls of a form with registered keys.
macro_rules! registered {
    ($name:ident, $form:ident) => {
        mod $name {
            use super::*;
            /// The list of the header with this name in the cases of a form.
            pub fn listed(form: &str, name: &str) -> Listed {
                let all = cases(form);
                let h = all.get("headers").list().iter().find(|h| h.get("name").text() == name).unwrap();
                let signers = signers(all.get("key_seed").number().unwrap(), h.get("n").index());
                let weights = h.get("weights").list().iter().map(|w| w.number().unwrap().try_into().unwrap());
                let list: Vec<_> =
                    list(&signers).into_iter().zip(weights.cycle()).map(|(x, w)| (x.0, w)).collect();
                let salt = Salt::Drawn(h.get("salt_bytes").bytes().try_into().unwrap());
                Listed { keys: $form::register(&list, salt, &Threads).unwrap(), signers }
            }
            pub fn checked(l: &Listed, pairs: &Pairs) -> Vec<Checked> {
                spread(pairs.len(), |j| {
                    let (i, x) = &pairs[j];
                    let sig = l.signers[*i].sign(&x.ctx, &x.body);
                    $form::check_signature(&l.keys, &message(x), *i as u32, &sig).unwrap()
                })
            }
            /// An inner proof for each set. A set lies in one shard, and sets of one shard are neighbours.
            pub fn inner(l: &Listed, sets: &[Pairs]) -> Vec<Vec<u8>> {
                let shard =
                    |x: &Pairs| x[0].0 / aggregate_verify::prover::keys_a_shard(l.keys.header()) as usize;
                let of_shard = |sets: &[Pairs]| {
                    let mut prover =
                        $form::Prover::of_shard(&l.keys, shard(&sets[0]) as u8, threads()).unwrap();
                    sets.iter().map(|x| prover.prove_inner(&checked(l, x)).unwrap()).collect::<Vec<_>>()
                };
                sets.chunk_by(|a, b| shard(a) == shard(b)).flat_map(of_shard).collect()
            }
        }
    };
}
registered!(in_two_layer, two_layer);
registered!(in_ring, ring);
registered!(in_tree, tree);
registered!(in_level3, level3);

/// A header's list and aggregator in a two-layer form.
macro_rules! layers {
    ($name:ident, $calls:ident, $form:ident) => {
        struct $name {
            listed: Listed,
            aggregator: LazyCell<$form::Aggregator, Box<dyn FnOnce() -> $form::Aggregator>>,
        }
        impl $name {
            fn new(form: &str, name: &str) -> Self {
                let listed = $calls::listed(form, name);
                let h = listed.keys.header().clone();
                let build = move || $form::Aggregator::new(&h, threads()).unwrap();
                Self { listed, aggregator: LazyCell::new(Box::new(build)) }
            }
            fn header(&self) -> &Header {
                self.listed.keys.header()
            }
            fn proofs(&self, sets: &[Pairs]) -> Vec<$form::InnerProof> {
                let check = |(x, bytes): (&Pairs, Vec<u8>)| {
                    let list = PairList::new(x.iter().map(|p| (p.0 as u32, message(&p.1)))).unwrap();
                    self.aggregator.check_inner(&list, &bytes).unwrap()
                };
                sets.iter().zip($calls::inner(&self.listed, sets)).map(check).collect()
            }
            /// The aggregate over these proofs, all on the first pair list.
            fn aggregate(&self, proofs: &[&$form::InnerProof], set: $form::ParameterSet) -> Vec<u8> {
                self.aggregator.aggregate(&proofs.iter().map(|&x| (x, 0)).collect::<Vec<_>>(), set).unwrap()
            }
            #[cfg(feature = "cheat")]
            fn forge(
                &self,
                proofs: &[&$form::InnerProof],
                set: $form::ParameterSet,
                lie: $form::Lie,
            ) -> Vec<u8> {
                self.aggregator.forge(&proofs.iter().map(|&x| (x, 0)).collect::<Vec<_>>(), set, lie)
            }
        }
    };
}
layers!(Module, in_two_layer, two_layer);
layers!(Ring, in_ring, ring);

fn two_layer_files(f: &mut Files) {
    #[cfg(feature = "cheat")]
    use two_layer::Lie;
    use two_layer::ParameterSet::{Fast, Small};
    let form = f.form;
    let at = |name| LazyCell::new(move || Module::new(form, name));

    let (l, same, each) = (at("256"), [on(&BODY, most_of(256))], [apart(most_of(256), 201)]);
    f.header("256", || l.header().to_bytes());
    f.header("256-as-0", || recounted(l.header(), 0));
    f.list("256", &each[0]);
    f.list("256-same", &same[0]);
    f.add("aggregate-16-each", || l.aggregate(&[&l.proofs(&each)[0]], Small));
    #[cfg(feature = "cheat")]
    {
        let p = LazyCell::new(|| l.proofs(&same));
        for (name, lie) in
            [("16", Lie::Edge), ("short-16-point", Lie::ShortPoint), ("short-16-gq0", Lie::ShortQueries)]
        {
            f.add(&format!("aggregate-{name}"), || l.forge(&[&p[0]], Small, lie))
        }
    }

    let (l, same) = (at("1024"), [on(&BODY, most_of(1024))]);
    f.header("1024", || l.header().to_bytes());
    f.list("1024-same", &same[0]);
    #[cfg(feature = "cheat")]
    f.add("aggregate-24", || l.forge(&[&l.proofs(&same)[0]], Small, Lie::Edge));

    let l = at("16128");
    f.header("16128", || l.header().to_bytes());
    f.add("aggregate-last-16128", || l.aggregate(&[&l.proofs(&[on(&BODY, [16119, 16127])])[0]], Fast));
    #[cfg(feature = "cheat")]
    {
        let p = LazyCell::new(|| l.proofs(&most_in_parts(16128, 4032)));
        f.add("aggregate-48", || l.forge(&[&p[0]], Small, Lie::Edge));
        f.add("aggregate-52", || l.forge(&p.iter().collect::<Vec<_>>(), Small, Lie::Edge))
    }

    // The first indices of two shards, whose entries have equal bitmaps.
    let (l, sets) = (at("4052"), [on(&BODY, [0]), on(&OTHER, [4032])]);
    f.header("4052", || l.header().to_bytes());
    f.list("firsts", &sets.concat());
    f.add("aggregate-firsts", || l.aggregate(&l.proofs(&sets).iter().collect::<Vec<_>>(), Fast));

    for name in ["253-weights", "253-salt"] {
        let l = at(name);
        f.header(name, || l.header().to_bytes())
    }
    let l = at("253");
    f.header("253", || l.header().to_bytes());
    f.header("253-as-254", || recounted(l.header(), 254));

    // No set holds index 0, and the last overlaps the others.
    let sets = [on(&BODY, 1..40), on(&BODY, 21..45), on(&BODY, (15..60).chain([252]))];
    let p = LazyCell::new(|| l.proofs(&sets));
    f.list("253-one", &sets[0]);
    f.list("253-same", &sets[2]);
    f.add("inner-253", || in_two_layer::inner(&l.listed, &sets[2..]).remove(0));
    f.add("aggregate-one", || l.aggregate(&[&p[0]], Fast));
    f.add("aggregate-four", || l.aggregate(&[&p[0], &p[1], &p[2]], Fast));
    f.add("aggregate-same", || l.aggregate(&[&p[0]; 4], Fast));
    #[cfg(feature = "cheat")]
    for (name, lie) in [
        ("front", Lie::Layer),
        ("row-round", Lie::RowRound),
        ("last-round", Lie::OpeningRound),
        ("bitmap-first", Lie::Bitmap(3)),
        ("acc-one", Lie::Accumulator),
        ("class", Lie::Class),
    ] {
        f.add(&format!("aggregate-cheat-{name}"), || l.forge(&[&p[0]], Fast, lie))
    }

    // Neighbours whose messages differ in a last zero byte alone.
    let zeros = [(80..).zip([&b"a"[..], b"a\0", b"b\0", b"b"].map(text)).collect::<Pairs>()];
    f.list("zeros", &zeros[0]);
    f.add("aggregate-zeros", || l.aggregate(&[&l.proofs(&zeros)[0]], Fast));

    // The first set holds lengths at the edges of both paddings of words(M'), and runs of equal messages. The others
    // give some of its indices other messages.
    let lengths = [207, 2, 71, 72, 8, 9, 63, 64, 65, 70, 73, 136, 200, 206];
    let first = (1..30).map(|i| (i, sized(i, lengths[(i - 1) % 14])));
    let a: Pairs = first.chain((30..40).map(|i| (i, text(&[i as u8 / 4; 20])))).collect();
    let sets = [
        a,
        [5, 35, 100, 252].map(|i| (i, sized(i, 150))).into(),
        [5, 6, 200].map(|i| (i, sized(i, 33))).into(),
    ];
    let p = LazyCell::new(|| l.proofs(&sets));
    f.list("a", &sets[0].iter().cloned().chain((40..48).map(|i| (i, sized(i, 120)))).collect());
    f.list("b", &sets[1]);
    f.list("c", &sets[2]);
    f.add("aggregate-mixed", || l.aggregate(&[&p[0]], Fast));
    let four = || [(&p[1], 1), (&p[0], 0), (&p[2], 2), (&p[2], 2)];
    let pair = LazyCell::new(|| l.aggregator.aggregate(&four(), Fast).unwrap());
    f.add("aggregate-pair", || pair.clone());
    #[cfg(feature = "cheat")]
    {
        use aggregate_verify::prover::{message_digest, message_table_value, version};
        // A first message that is changed after the proof, so that the table keeps its value at the accumulator's point.
        let fitted = |x: &Text| {
            let [slot, row] = l.aggregator.message_point(&pair);
            let with = |bits: &[usize]| Text { body: flipped(&x.body, bits), ..x.clone() };
            let value =
                |x: Text| message_table_value(version(l.header()), &[message(&x)], &slot, &row).unwrap();
            let own = value(x.clone());
            with(&unseen(|bit| {
                let other = value(with(&[bit]));
                core::array::from_fn(|j| own[j] ^ other[j])
            }))
        };
        let listed = |x: &Pairs, at: usize, other: &Text| -> Vec<Message> {
            x.iter().enumerate().map(|(j, p)| message(if j == at { other } else { &p.1 })).collect()
        };
        let b = &sets[1];
        f.add("aggregate-cheat-digest-first", || {
            l.aggregator.forge(&four(), Fast, Lie::Digest(&listed(b, 0, &fitted(&b[0].1))))
        });
        f.cases(|| {
            let [first, later] = [b, &sets[0]].map(|x| harness::hex(&fitted(&x[0].1).body));
            let put = ["[\"put\", 5, \"pure\", \"\", \"", "[\"put\", 1, \"pure\", \"\", \""];
            vec![
                ("a message fitted to the point, in the first", put[0], first.clone(), "\""),
                ("cheat-digest-first", put[0], first, "\""),
                ("a message fitted to the point, in the later", put[1], later, "\""),
            ]
        });
        // Inner proofs under the digest of another last message, and under the digest with no salt.
        let under = |h: &Header, named: Vec<Message>| {
            let mut prover = two_layer::Prover::new(&l.listed.keys, threads()).unwrap();
            let inner =
                prover.forge(&in_two_layer::checked(&l.listed, b), &message_digest(h, &named).unwrap());
            l.forge(&[&inner], Fast, Lie::None)
        };
        f.add("aggregate-cheat-named-first", || under(l.header(), listed(b, 3, &text(&OTHER))));
        f.add("aggregate-cheat-unsalted-first", || {
            let bare = two_layer::register(&list(&l.listed.signers[..1]), Salt::Drawn([0; 56]), &Threads);
            under(bare.unwrap().header(), listed(b, 0, &b[0].1))
        })
    }
}

fn ring_files(f: &mut Files) {
    #[cfg(feature = "cheat")]
    use ring::Lie;
    use ring::ParameterSet::{Fast, Small};
    let form = f.form;
    let at = |name| LazyCell::new(move || Ring::new(form, name));

    let (l, same, each) = (at("256"), [on(&BODY, most_of(256))], [apart(most_of(256), 201)]);
    f.header("256", || l.header().to_bytes());
    f.list("256", &each[0]);
    f.list("256-same", &same[0]);
    f.add("aggregate-17-each", || l.aggregate(&[&l.proofs(&each)[0]], Small));
    #[cfg(feature = "cheat")]
    {
        f.add("aggregate-17", || l.forge(&[&l.proofs(&same)[0]], Small, Lie::Edge));
        let four = || l.proofs(&most_in_parts(256, 64));
        f.add("aggregate-21", || l.forge(&four().iter().collect::<Vec<_>>(), Small, Lie::Edge))
    }

    let l = at("16320");
    f.header("16320", || l.header().to_bytes());
    f.add("aggregate-last-16320", || l.aggregate(&[&l.proofs(&[on(&BODY, [16311, 16319])])[0]], Fast));

    let l = at("253");
    f.header("253", || l.header().to_bytes());
    #[cfg(feature = "cheat")]
    f.add("aggregate-cheat-acc-one", || l.forge(&[&l.proofs(&[on(&BODY, 1..40)])[0]], Fast, Lie::Accumulator))
}

fn tree_files(f: &mut Files) {
    #[cfg(feature = "cheat")]
    use tree::Lie;
    use tree::ParameterSet::*;
    use tree::{Aggregator, InnerProof, MiddleProof, Order};
    let (form, m) = (f.form, &message(&text(&BODY)));
    let at = |name| LazyCell::new(move || in_tree::listed(form, name));
    let aggregator = |l: &Listed| Aggregator::new(l.keys.header(), threads()).unwrap();
    let proofs = |l: &Listed, g: &Aggregator, sets: &[Pairs]| -> Vec<InnerProof> {
        in_tree::inner(l, sets).iter().map(|b| g.check_inner(m, b).unwrap()).collect()
    };
    let wrap = |g: &Aggregator, x: &InnerProof| g.check_middle(m, &g.wrap(x).unwrap()).unwrap();
    let join = |g: &Aggregator, [x, y]: &[MiddleProof; 2], order| {
        g.check_middle(m, &g.join(x, y, order).unwrap()).unwrap()
    };
    // Four wraps, and the two joins above them.
    let levels = |l: &Listed, g: &Aggregator, n: usize| {
        let wraps: Vec<_> = proofs(l, g, &most_in_parts(n, n / 4)).iter().map(|x| wrap(g, x)).collect();
        let joins = [0, 1].map(|i| join(g, &wraps.as_chunks().0[i], Order::Straight));
        (wraps, joins)
    };

    let l = at("256");
    let g = LazyCell::new(|| aggregator(&l));
    let made = LazyCell::new(|| levels(&l, &g, 256));
    f.header("256", || l.keys.header().to_bytes());
    f.header("256-at6b", || in_level3::listed(form, "256").keys.header().to_bytes());
    f.add("aggregate-tuples-256", || g.aggregate(&[&join(&g, &made.1, Order::Crossed)], Small).unwrap());
    #[cfg(feature = "cheat")]
    {
        f.add("aggregate-157", || g.forge(&[&join(&g, &made.1, Order::Straight)], Small, Lie::Edge));
        f.add("aggregate-165", || g.forge(&made.0.iter().collect::<Vec<_>>(), Small, Lie::Edge))
    }

    let l = at("1024");
    f.header("1024", || l.keys.header().to_bytes());
    #[cfg(feature = "cheat")]
    f.add("aggregate-173", || {
        let g = aggregator(&l);
        g.forge(&[&join(&g, &levels(&l, &g, 1024).1, Order::Straight)], Small, Lie::Edge)
    });

    let l = at("253");
    f.header("253", || l.keys.header().to_bytes());
    #[cfg(feature = "cheat")]
    {
        let g = LazyCell::new(|| aggregator(&l));
        let sets = [on(&BODY, 1..21), on(&BODY, 21..40), on(&BODY, (15..60).chain([252]))];
        let p = LazyCell::new(|| proofs(&l, &g, &sets));
        f.add("aggregate-cheat-acc", || {
            let joined = join(&g, &[wrap(&g, &p[0]), wrap(&g, &p[1])], Order::Straight);
            g.forge(&[&joined], Fast, Lie::Accumulator)
        });
        f.add("aggregate-cheat-below-claimed", || g.forge_overlap([&p[0], &p[2]], Fast))
    }
}

fn level3_files(f: &mut Files) {
    let form = f.form;
    let [all, some] = ["256", "253"].map(|name| LazyCell::new(move || in_level3::listed(form, name)));
    f.header("256", || all.keys.header().to_bytes());
    f.header("256-at6f", || in_tree::listed(form, "256").keys.header().to_bytes());
    f.header("253", || some.keys.header().to_bytes());
    #[cfg(feature = "cheat")]
    {
        use level3::Lie;
        use level3::ParameterSet::{Fast, Small};
        let proof = |l: &Listed, set: Pairs| {
            let g = level3::Aggregator::new(l.keys.header(), threads()).unwrap();
            let inner = g.check_inner(&message(&text(&BODY)), &in_level3::inner(l, &[set])[0]).unwrap();
            (g, inner)
        };
        let p = LazyCell::new(|| proof(&all, on(&BODY, most_of(256))));
        f.add("aggregate-61", || p.0.forge(&p.1, Small, Lie::Edge));
        f.add("aggregate-short-61-level-0", || p.0.forge(&p.1, Small, Lie::ShortQueries));
        let p = LazyCell::new(|| proof(&some, on(&BODY, 1..40)));
        for (name, lie) in [
            ("front", Lie::Layer),
            ("row-round", Lie::RowRound),
            ("opening-round", Lie::OpeningRound),
            ("acc", Lie::Accumulator),
            ("table", Lie::Table),
        ] {
            f.add(&format!("aggregate-cheat-{name}"), || p.0.forge(&p.1, Fast, lie))
        }
    }
}

/// An entry for unregistered keys, with its signature.
#[derive(Clone)]
struct Entry {
    pk: [u8; 1952],
    key: any_keys::Key,
    message: any_keys::Message,
    sig: [u8; 3309],
}
fn entry(seed: u64, (i, x): &(usize, Text)) -> Entry {
    use mldsa::{Set::MlDsa65, sign};
    let xi = [&seed.to_le_bytes()[..], &(*i as u64).to_le_bytes(), &[0; 16]].concat();
    let (mut pk, mut sk, mut sig) = ([0; 1952], vec![0; MlDsa65.sk_len()], [0; 3309]);
    assert!(sign::keygen(MlDsa65, &xi.try_into().unwrap(), &mut pk, &mut sk));
    let signer = sign::SigningKey::expand(MlDsa65, &sk).unwrap();
    let message = match MESSAGE_FORMS.iter().position(|f| *f == x.form).unwrap() {
        0 => {
            assert!(signer.sign(&x.ctx, &x.body, &[0; 32], &mut sig));
            any_keys::Message::new(&x.ctx, &x.body)
        }
        form => {
            let oid = x.formatted()[2 + x.ctx.len()..][..11].try_into().unwrap();
            assert!(signer.sign_hashed(&x.ctx, &oid, &x.body, &[0; 32], &mut sig));
            let function = [PreHash::Sha512, PreHash::Sha3_512, PreHash::Shake256][form - 1];
            any_keys::Message::prehashed(&x.ctx, function, x.body[..].try_into().unwrap())
        }
    };
    Entry { key: any_keys::Key::new(&pk).unwrap(), pk, message: message.unwrap(), sig }
}
fn signed(x: &[Entry]) -> Vec<any_keys::Signed<'_>> {
    x.iter().map(|e| any_keys::Signed { pk: &e.pk, message: &e.message, sig: &e.sig }).collect()
}
fn named(x: &[Entry]) -> Vec<(&any_keys::Key, &any_keys::Message)> {
    x.iter().map(|e| (&e.key, &e.message)).collect()
}

fn any_keys_files(f: &mut Files) {
    #[cfg(feature = "cheat")]
    use any_keys::Lie;
    use any_keys::ParameterSet::*;
    use any_keys::{Aggregator, Prover};
    let seed = cases(f.form).get("key_seed").number().unwrap();
    let entries = |pairs: &Pairs| spread(pairs.len(), |j| entry(seed, &pairs[j]));
    // A file holds 300 bytes of a body at most. The others are zero.
    let list = |f: &mut Files, name: &str, pairs: &Pairs| {
        let pair = |(i, x): &(usize, Text)| {
            let (held, zeros) = x.body.split_at(x.body.len().min(300));
            [&head(*i, x), &(held.len() as u16).to_le_bytes()[..], held, &(zeros.len() as u32).to_le_bytes()]
                .concat()
        };
        f.add(&format!("list-{name}"), || pairs.iter().flat_map(pair).collect())
    };
    let g = LazyCell::new(|| Aggregator::new(threads()).unwrap());
    let proof = |prover: &Prover, x: &[Entry]| {
        g.check_inner(&named(x), &prover.prove_inner(&signed(x)).unwrap()).unwrap()
    };
    let prover = |nu| LazyCell::new(move || Prover::new(nu, threads()).unwrap());

    for (nu, n, system) in [(6, 48, 109), (10, 1008, 141)] {
        let pairs = apart(0..n, 294);
        list(f, &n.to_string(), &pairs);
        #[cfg(feature = "cheat")]
        f.add(&format!("aggregate-{system}"), || {
            g.forge(&[&proof(&prover(nu), &entries(&pairs))], Small, Lie::Edge)
        })
    }

    // The lengths lie at the ends of blocks, each form of a message occurs, key 0 signs two messages, keys 3 and 4 sign
    // the same one, and the last entry repeats the one before.
    let long = |(i, len): (usize, usize)| {
        let mut x = sized(i, len.min(302));
        x.body.resize(len - 2, 0);
        (i, x)
    };
    let hashed = |form: u8, ctx: &[u8]| Text {
        form: MESSAGE_FORMS[usize::from(form)].into(),
        ctx: ctx.into(),
        body: (0..64).map(|i| i * 3 + form).collect(),
    };
    let same = Text { ctx: vec![7; 255], ..text(b"a") };
    let mut pairs: Pairs =
        [(0, 2), (0, 71), (1, 72), (2, 73), (5, 207), (6, 208), (7, 70_000)].map(long).into();
    pairs.extend([(3, same.clone()), (4, same), (8, hashed(1, b"cases")), (9, hashed(2, b""))]);
    pairs.extend([(10, hashed(3, &[9; 255])), (11, text(b"twice")), (11, text(b"twice"))]);
    list(f, "mixed", &pairs);
    let (all, narrow, wide) = (LazyCell::new(|| entries(&pairs)), prover(6), prover(8));
    let whole = LazyCell::new(|| proof(&narrow, &all));
    let one = LazyCell::new(|| g.aggregate(&[&whole], Fast).unwrap());
    f.add("aggregate-one", || one.clone());
    // Three inner proofs that overlap. The first holds the repeated entry twice.
    let part = |at: &[usize]| at.iter().map(|&i| all[i].clone()).collect::<Vec<_>>();
    let places: [&[usize]; 3] = [&[0, 1, 2, 3, 4, 12, 13], &[4, 5, 6, 7, 8, 12], &[0, 8, 9, 10, 11, 12]];
    let p = LazyCell::new(|| places.map(|at| proof(&wide, &part(at))));
    f.add("aggregate-four", || g.aggregate(&[&p[0], &p[1], &p[2]], Fast).unwrap());
    #[cfg(feature = "cheat")]
    {
        use aggregate_prove_ring::{api::any_keys::value_at, boolean::wide::row};
        f.add("aggregate-cheat-acc-one", || g.forge(&[&whole], Fast, Lie::Accumulator));
        f.add("aggregate-cheat-value-first", || g.forge(&[&whole], Fast, Lie::Value));
        // The last inner proof names a message that its key did not sign.
        f.add("aggregate-cheat-stated-value-later", || {
            let (own, mut other) = (part(places[2]), part(places[2]));
            other[2].message = entry(seed, &(8, text(&OTHER))).message;
            let last = wide.forge(&signed(&own), &named(&other));
            g.forge(&[&p[0], &p[1], &p[1], &last], Fast, Lie::StatedValue)
        });
        // A key that is changed after the proof, so that the table of records keeps its value at the proof's point.
        f.cases(|| {
            use aggregate_verify::prover::any::{order, rows};
            let (mut listed, pk) = (rows(&named(&all)), &all[8].pk);
            let own = listed[8];
            listed.sort_by(order);
            let bytes = |w: &[u64]| w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
            let u = one[3..35].as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect::<Vec<_>>();
            let with = |bits: &[usize]| [&pk[..100], &flipped(&pk[100..], bits)].concat();
            let value = |bits: &[usize]| {
                let new =
                    row(&with(bits).try_into().unwrap(), &bytes(&own[own.len() - 8..]).try_into().unwrap());
                let rows: Vec<_> = listed.iter().map(|r| if *r == own { new } else { *r }).collect();
                value_at(&rows, 6, u[..].try_into().unwrap())
            };
            let before = value(&[]);
            let other = with(&unseen(|bit| {
                let after = value(&[bit]);
                core::array::from_fn(|j| before[j] ^ after[j])
            }));
            let changes = pk.iter().zip(other).enumerate().filter(|(_, (a, b))| *a != b);
            let changes: Vec<_> =
                changes.map(|(at, (a, b))| format!("[\"key\", 8, \"xor\", {at}, {}]", a ^ b)).collect();
            vec![("aggregate one, a key fitted to the point", "\"changes\": [", changes.join(", "), "]}")]
        })
    }
}

/// The forged term list among the verifier's vectors. It lacks the circuit of the systems 28 and 30, and the
/// coefficients in two unused tables give it the pinned values at the points of both keys.
pub fn forged_list() -> Vec<u8> {
    use aggregate_prove::outer::field::E;
    use aggregate_prove::outer::terms::{Pack, Term, Terms};
    let pin = |class| &aggregate_verify::prover::pins_module().iter().find(|p| p.class == class).unwrap().pin;
    let mut list = Terms::decode(pin(28).terms()).unwrap();
    list.terms.retain(|t| t.ty != 0);
    let used: std::collections::BTreeSet<u32> = list.terms.iter().map(|t| t.tpl).collect();
    list.tpls = used.iter().map(|&k| list.tpls[k as usize].clone()).collect();
    list.terms.iter_mut().for_each(|t| t.tpl = used.range(..t.tpl).count() as u32);
    let part = |keep: &dyn Fn(&Term) -> bool| Terms {
        terms: list.terms.iter().filter(|t| keep(t)).cloned().collect(),
        ..list.clone()
    };
    let parts = [part(&|t| t.ty == 1), part(&|t| t.ty == 2), part(&|t| t.ty > 2)];
    let [[a, b, x], [c, d, y]] = [28, 30].map(|class| {
        let key: Vec<u8> = pin(class).key.iter().flat_map(|w| w.to_le_bytes()).collect();
        let drawn = aggregate_prove::lattice::set::shake256::<2048>(&[b"aggregate/table-point", &key]);
        let element = |x: &[u8; 32]| E(core::array::from_fn(|i| u64::from_le_bytes(x.as_chunks().0[i])));
        let point: Vec<E> = drawn.as_chunks().0.iter().take(list.st.vars()).map(element).collect();
        let [first, second, rest] = parts.each_ref().map(|p| p.eval(&point));
        [first, second, rest + E(pin(class).value[..].try_into().unwrap())]
    });
    let over = (a * d + b * c).inv();
    for (ty, coef) in [(1, (x * d + b * y) * over), (2, (a * y + x * c) * over)] {
        list.terms.iter_mut().find(|t| t.ty == ty).unwrap().coef = coef.0
    }
    list.encode()
}
