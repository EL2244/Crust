//! Trees, the code of rows, columns and the store, each against a plain form and with a refusal beside a passing twin.
use glaze_lasting::code::{self, Columns};
use glaze_lasting::columns::{self, Prover, Verifier};
use glaze_lasting::error::Abort;
use glaze_lasting::lanes::{Prefix, Sponges, prefix_bytes};
use glaze_lasting::member::Member;
use glaze_lasting::params::{COLUMNS, FREE, Form, OPENED, WIDTH};
use glaze_lasting::store::{Loaded, MARKS_BYTES, Store};
use glaze_lasting::trees::{self, Names, Node, Punctured};
use glaze_lasting::zq::{self, Zq};
use glaze_lasting::{deal, trees::message_bytes};
use harness::seed::fixed;
use mldsa::keccak::Xof;

fn turbo(label: &str, fields: &[&[u8]], word: u64, seed: &[u8], len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    let x = Xof::turbo_shake256(0x1f).with(&prefix_bytes(label, fields)).with(&word.to_le_bytes()).with(seed);
    x.finish().squeeze(&mut out);
    out
}

fn residues(label: &str, count: usize) -> Vec<Zq> {
    let mut s = Xof::shake256().with(label.as_bytes()).finish();
    (0..count).map(|_| Zq::draw(&mut s)).collect()
}

#[test]
fn lanes_give_turboshake() {
    let fields: [&[u8]; 2] = [&[3; 64], &[4; 70]];
    let (prefix, mut four, mut one) = (Prefix::new("a label", &fields), Sponges::<4>::empty(), [0u8; 300]);
    let seeds: [Node; 4] = core::array::from_fn(|l| fixed("seed", l as u64));
    let words = core::array::from_fn(|w| core::array::from_fn(|l| glaze_lasting::lanes::word(&seeds[l], w)));
    four.start(&prefix, &[5, 6, 7, 8], &words);
    for block in 0..2 {
        for l in 0..4 {
            let due = turbo("a label", &fields, 5 + l as u64, &seeds[l], 300);
            let made: Vec<u8> = (0..17).flat_map(|w| four.state[w][l].to_le_bytes()).collect();
            assert_eq!(made, due[136 * block..136 * (block + 1)]);
            prefix.squeeze(5 + l as u64, &seeds[l], &mut one);
            assert_eq!(one[..], due);
        }
        four.next();
    }
    assert_eq!(prefix_bytes("ab", &fields).len(), 272);
}

const SID: [u8; 64] = [9; 64];

/// The leaves of a tree by the words of the specification.
fn plain_leaves(tree: usize, depth: usize, root: &Node) -> Vec<Vec<u8>> {
    let mut level = vec![root.to_vec()];
    for l in 0..depth {
        let word = |i: usize| (tree + (l << 8) + (i << 16)) as u64;
        let both =
            |(i, x): (usize, &Vec<u8>)| turbo("glaze-lasting/node", &[&SID, &[1, 2, 0]], word(i), x, 64);
        level =
            level.iter().enumerate().map(both).flat_map(|b| [b[..32].to_vec(), b[32..].to_vec()]).collect();
    }
    level
}

/// The residues of a stream by the words of the specification.
fn plain_words(stream: &[u8], count: usize) -> Vec<Zq> {
    let word = |i: usize| {
        let block = &stream[136 * (i / 8)..];
        let low = u128::from_le_bytes(block[16 * (i % 8)..][..16].try_into().unwrap());
        (low, u64::from_le_bytes(block[128..136].try_into().unwrap()) >> (4 * (i % 8)) & 15)
    };
    let over = |(low, top): (u128, u64)| top == 15 && low >= 0u128.wrapping_sub(zq::FOLD as u128);
    (1..=count)
        .map(|i| if over(word(i)) { word(0) } else { word(i) })
        .map(|w| Zq::from_words(w.0, w.1))
        .collect()
}

struct Grown {
    names: Names,
    roots: Vec<Node>,
    strings: Vec<[Node; 2]>,
    choices: Vec<u8>,
    message: Vec<u8>,
}

fn grown(depth: usize, count: usize, seed: u64) -> Grown {
    let names = Names::new(&SID, 1, 2, 0);
    let roots: Vec<Node> = (0..count).map(|t| fixed("root", seed << 16 | t as u64)).collect();
    let both = |k| [fixed("string 0", seed << 16 | k as u64), fixed("string 1", seed << 16 | k as u64)];
    let strings: Vec<[Node; 2]> = (0..depth * count).map(both).collect();
    let choices = (0..depth * count).map(|k| fixed::<1>("choice", seed << 16 | k as u64)[0] & 1).collect();
    let message = trees::grow(&names, depth, &roots, &strings).to_vec();
    Grown { names, roots, strings, choices, message }
}

impl Grown {
    fn puncture(&self, depth: usize, message: &[u8]) -> (Punctured, u64) {
        let chosen: Vec<Node> = self.strings.iter().zip(&self.choices).map(|(s, &c)| s[c as usize]).collect();
        trees::puncture(&self.names, depth, message, &self.choices, &chosen)
    }
}

#[test]
fn a_holder_gets_all_leaves_but_one() {
    for depth in [1, 2, 3, 5, 8, 11] {
        let g = grown(depth, 3, depth as u64);
        assert_eq!(g.message.len(), 3 * message_bytes(depth));
        let (held, off) = g.puncture(depth, &g.message);
        assert_eq!(off, 0);
        for t in 0..3 {
            let (plain, digit) = (plain_leaves(t, depth, &g.roots[t]), held.digits[t] as usize);
            let named = (0..depth).fold(0, |x, l| x << 1 | (1 - g.choices[depth * t + l]) as usize);
            assert_eq!(digit, named);
            assert_eq!(trees::leaves(&g.names, depth, t, &g.roots[t])[..], plain.concat());
            let turned = trees::turned_leaves(&g.names, depth, t, &held);
            assert_eq!(turned[..32], [0; 32]);
            assert!((1..1 << depth).all(|y| turned[32 * y..32 * (y + 1)] == plain[y ^ digit]));
            let path = trees::path(&g.names, depth, t, &g.roots[t], digit as u16);
            assert_eq!(held.paths[32 * depth * t..32 * depth * (t + 1)], path);
        }
    }
}

#[test]
fn a_false_tree_fails_its_check_where_the_holder_reads_it() {
    let (depth, g) = (4, grown(4, 2, 1));
    for at in 0..g.message.len() {
        let mut changed = g.message.clone();
        changed[at] ^= 4;
        let (t, inner) = (at / message_bytes(depth), at % message_bytes(depth));
        let unread = inner < 64 * depth && (inner % 64 / 32) as u8 != g.choices[depth * t + inner / 64];
        assert_eq!(g.puncture(depth, &changed).1 == 0, unread, "byte {at}");
    }
    for names in [Names::new(&SID, 2, 1, 0), Names::new(&SID, 1, 2, 1), Names::new(&[8; 64], 1, 2, 0)] {
        let other = Grown { names, ..grown(4, 2, 1) };
        assert_ne!(other.puncture(depth, &g.message).1, 0);
    }
}

#[test]
fn the_message_of_a_tree_is_that_of_the_specification() {
    let (depth, g, fields): (_, _, [&[u8]; 2]) = (3, grown(3, 2, 5), [&SID, &[1, 2, 0]]);
    let xor = |list: &[Vec<u8>]| {
        list.iter().fold(vec![0; list[0].len()], |a, b| a.iter().zip(b).map(|x| x.0 ^ x.1).collect())
    };
    let mut due = Vec::new();
    for t in 0..2 {
        for l in 1..=depth {
            for side in 0..2 {
                let mut all: Vec<_> =
                    plain_leaves(t, l, &g.roots[t]).into_iter().skip(side).step_by(2).collect();
                let (word, string) =
                    ((t + (l << 8) + (side << 16)) as u64, g.strings[depth * t + l - 1][side]);
                all.push(turbo("glaze-lasting/level-pad", &fields, word, &string, 32));
                due.extend(xor(&all));
            }
        }
        let mark = |(x, leaf): (usize, &Vec<u8>)| {
            turbo("glaze-lasting/mark", &fields, (t + (depth << 8) + (x << 16)) as u64, leaf, 64)
        };
        let marks: Vec<_> = plain_leaves(t, depth, &g.roots[t]).iter().enumerate().map(mark).collect();
        due.extend(xor(&marks));
        due.extend(turbo(
            "glaze-lasting/tree-check",
            &fields,
            (t + (depth << 8)) as u64,
            &marks.concat(),
            64,
        ));
    }
    assert_eq!(g.message, due);
}

#[test]
fn the_sums_are_those_of_the_leaves() {
    for (depth, count) in [(1, 1), (2, 7), (3, 8), (6, 12), (4, 40)] {
        let (g, label) = (grown(depth, 3, 7), columns::session_label(&[1; 64], &[2; 64], 1, 2));
        let (held, fields): (_, [&[u8]; 3]) =
            (g.puncture(depth, &g.message).0, [&[1; 64], &[2; 64], &[1, 2]]);
        let [u, tags] = trees::grower_sums_on::<4>(&g.names, &label, depth, &g.roots, count);
        let keys = trees::holder_sums_on::<4>(&g.names, &label, depth, &held, count);
        let [wide, wide_tags] = trees::grower_sums_on::<8>(&g.names, &label, depth, &g.roots, count);
        assert!(u[..] == wide[..] && tags[..] == wide_tags[..]);
        assert!(keys[..] == trees::holder_sums_on::<8>(&g.names, &label, depth, &held, count)[..]);
        for t in 0..3 {
            let (mut plain, mut weighted) = (vec![Zq::ZERO; count], vec![Zq::ZERO; count]);
            for (x, leaf) in plain_leaves(t, depth, &g.roots[t]).iter().enumerate() {
                let word = (t + (depth << 8) + (x << 16)) as u64;
                let stream = turbo("glaze-lasting/session-leaf", &fields, word, leaf, 136 * (count / 8 + 1));
                for (p, r) in plain_words(&stream, count).into_iter().enumerate() {
                    plain[p] += r;
                    weighted[p] += Zq::from_u64(x as u64) * r;
                }
            }
            assert!(u[t * count..(t + 1) * count] == plain && tags[t * count..(t + 1) * count] == weighted);
            let digit = Zq::from_u64(held.digits[t] as u64);
            assert!((0..count).all(|p| keys[t * count + p] == digit * plain[p] - weighted[p]));
        }
    }
}

/// The value at x of the polynomial with these values at the points from first on.
fn at(values: &[Zq], first: usize, x: usize) -> Zq {
    let set: Vec<usize> = (first - 1..first - 1 + values.len()).collect();
    (0..values.len()).fold(Zq::ZERO, |s, i| s + values[i] * zq::lagrange(&set, i, x as i64))
}

#[test]
fn the_code_is_interpolation() {
    let values = residues("values", 29);
    let table = code::encode(&values);
    assert_eq!(table.rows, 3);
    for r in 0..3 {
        let mut row = values[WIDTH * r..].to_vec();
        row.resize(WIDTH, Zq::ZERO);
        assert!((0..COLUMNS).all(|c| table.row(r)[c] == at(&row, 1, 13 + c)));
        assert_eq!(code::extend_row(&table.row(r)[..WIDTH]), table.row(r));
    }
    let first = residues("first", OPENED);
    assert!((0..COLUMNS).all(|c| code::extend(&first)[c] == at(&first, 13, 13 + c)));
    let sum = (1..=WIDTH).fold(Zq::ZERO, |s, x| s + at(&first, 13, x));
    assert_eq!(code::total(&first), sum);
    assert_eq!(code::complete(&first[..FREE], sum), code::extend(&first));
    let most = vec![-Zq::ONE; OPENED];
    assert_eq!(code::total(&most), -Zq::from_u64(12));
    let weights = code::encode(&residues("weights", 24));
    let product = code::dot(&weights, &table, 1);
    assert_eq!(code::extend(&product[..OPENED]), product);
    assert_eq!(code::total(&product), zq::dot(&residues("weights", 17), &values[WIDTH..]));
}

fn plus(a: &Columns, b: &Columns) -> Columns {
    core::array::from_fn(|c| a[c] + b[c])
}

/// An opening on lasting rows, two fresh rows and a cover, with a change to differences and to the polynomial. It gives
/// whether the column test passes, and the sum that the verifier reads.
fn opened(p: &Prover, v: &Verifier, rows: &code::Table, lie: &dyn Fn(&mut [Zq], &mut [Zq])) -> (bool, Zq) {
    let label = columns::session_label(&[1; 64], &[2; 64], 0, 1);
    let (mut fresh, mut keys, mut sent) = (p.draw(&label, 4), v.draw(&label, 4), Vec::new());
    fresh.put_rows(1, &code::encode(&residues("fresh", 20)), &mut sent);
    fresh.put_cover(3, Zq::from_u64(77), &mut sent);
    assert_eq!(sent.len(), 2 * 31 + 9);
    let (lasting, new) = (code::encode(&residues("w", 512)), code::encode(&residues("w'", 20)));
    let both = |a: &code::Table, b: &code::Table| {
        plus(&plus(&code::dot(&lasting, a, 0), &code::dot(&new, b, 1)), &b.row(3))
    };
    let (mut r, hash) =
        (both(rows, &fresh.values), columns::hash(b"context", 0, 1, &[both(&p.tags, &fresh.tags)]));
    lie(&mut sent, &mut r);
    v.take_rows(&mut keys, 1, &sent[..62]);
    v.take_cover(&mut keys, 3, &sent[62..]);
    let due = v.expected(&code::extend(&r[..OPENED]), &both(&v.keys, &keys.keys));
    (columns::differ(&columns::hash(b"context", 0, 1, &[due]), &hash) == 0, code::total(&r))
}

#[test]
fn a_true_opening_passes_and_a_false_one_needs_the_digits() {
    let (form, members) = (Form::small(2, 5), deal::members(3, 4, &[1; 32]));
    let mut stores = deal::stores(form, &members, &[2; 32]).0;
    let share = stores[0].share()[..512].to_vec();
    let (rows, (low, high)) = (code::encode(&share), stores.split_at_mut(1));
    let (p, v) = (low[0].parts(1).0, high[0].parts(0).1);
    let sum = zq::dot(&residues("w", 512), &share) + zq::dot(&residues("w'", 20), &residues("fresh", 20));
    assert_eq!(opened(p, v, &rows, &|_, _| ()), (true, sum + Zq::from_u64(77)));
    for i in 0..OPENED {
        assert!(!opened(p, v, &rows, &|_, r| r[i] += Zq::ONE).0);
    }
    for i in 0..71 {
        let column = if i < 62 { i % 31 } else { FREE + i - 62 };
        assert_eq!(opened(p, v, &rows, &|d, _| d[i] += Zq::ONE).0, v.held.digits[column] == 0);
    }
    let sums = [[Zq::ONE; COLUMNS]];
    let hash = columns::hash(b"a", 0, 1, &sums);
    let others = [
        columns::hash(b"b", 0, 1, &sums),
        columns::hash(b"a", 1, 0, &sums),
        columns::hash(b"a", 0, 2, &sums),
    ];
    assert!(others.iter().all(|h| columns::differ(h, &hash) != 0));
    assert!(columns::differ(&hash, &hash[..63]) != 0 && columns::differ(&hash, &hash) == 0);
    let mut last = hash;
    last[63] ^= 1;
    assert_ne!(columns::differ(&hash, &last), 0);
}

#[test]
fn labels_keep_streams_apart() {
    let g = grown(2, 1, 3);
    let first = |label: Prefix| trees::grower_sums(&g.names, &label, 2, &g.roots, 1)[0][0].bytes();
    let mut all = vec![
        first(columns::session_label(&[1; 64], &[2; 64], 0, 1)),
        first(columns::session_label(&[3; 64], &[2; 64], 0, 1)),
        first(columns::session_label(&[1; 64], &[3; 64], 0, 1)),
        first(columns::session_label(&[1; 64], &[2; 64], 1, 0)),
        first(columns::session_label(&[1; 64], &[2; 64], 0, 2)),
        first(columns::setup_label(&[2; 64], 0, 1)),
        first(columns::setup_label(&[3; 64], 0, 1)),
        first(columns::setup_label(&[2; 64], 1, 0)),
        first(columns::setup_label(&[2; 64], 0, 2)),
    ];
    all.sort();
    all.dedup();
    assert_eq!(all.len(), 9);
}

#[test]
fn dealt_shares_give_the_key_and_its_products() {
    let (form, members) = (Form::small(2, 2), deal::members(3, 5, &[1; 32]));
    let (mut stores, sk) = deal::stores(form, &members, &[2; 32]);
    let shares: Vec<Vec<Zq>> = stores.iter_mut().map(|s| s.share().to_vec()).collect();
    let open = |set: &[usize], x: usize| {
        (0..set.len()).fold(Zq::ZERO, |s, i| s + zq::lagrange(set, i, 0) * shares[set[i]][x])
    };
    assert!(
        (0..512)
            .all(|x| open(&[0, 2, 4], x) == Zq::from_i64(sk[x])
                && open(&[0, 1, 2, 3], x) == Zq::from_i64(sk[x]))
    );
    assert!((0..512).any(|x| open(&[1, 3], x) != Zq::from_i64(sk[x])));
    let product: i64 = sk[0] * sk[256] - (1..256).map(|i| sk[i] * sk[512 - i]).sum::<i64>();
    assert_eq!(open(&[1, 2, 3], 768), Zq::from_i64(product));
}

type Written = (Vec<u8>, Vec<u8>);

fn written(seed: u8, change: &dyn Fn(&mut Store)) -> (Vec<Member>, Vec<Written>) {
    let members = deal::members(3, 4, &[1; 32]);
    let mut stores = deal::stores(Form::small(1, 3), &members, &[seed; 32]).0;
    stores.iter_mut().for_each(change);
    let write = |(s, _): (Store, &Member)| s.write();
    let bytes = stores.into_iter().zip(&members).map(write).map(|(a, b)| (a.to_vec(), b)).collect();
    (members, bytes)
}

#[test]
fn a_store_loads_only_whole_and_with_its_marks() {
    let (members, disk) = written(2, &|_| ());
    let load = |i: usize, store: &[u8], marks: &[u8]| Loaded::settled(&members[i], store, marks).err();
    let (store, marks) = &disk[1];
    assert_eq!((store.len(), marks.len()), (Store::size(&Form::small(1, 3), 4), MARKS_BYTES));
    assert_eq!(Store::size(&Form::LATE, 25), 19_421_894);
    assert_eq!(load(1, store, marks), None);
    for at in (0..store.len()).step_by(97).chain([3, 66, 67, 68, 69, 70, 197, store.len() - 1]) {
        let mut changed = store.clone();
        changed[at] ^= 1;
        assert_eq!(
            load(1, &changed, marks),
            Some(if at < 70 { Abort::Task } else { Abort::Faulty }),
            "byte {at}"
        );
    }
    for at in 0..marks.len() {
        let mut changed = marks.clone();
        changed[at] ^= 1;
        assert_eq!(load(1, store, &changed), Some(Abort::Faulty));
    }
    for cut in [0, 3, 198, store.len() - 1] {
        assert_eq!(load(1, &store[..cut], marks), Some(Abort::Faulty));
    }
    assert_eq!(load(1, &[store, &[0][..]].concat(), marks), Some(Abort::Faulty));
    assert_eq!(load(1, store, &[]), Some(Abort::Faulty));
    assert_eq!(load(1, store, &[marks, &[0][..]].concat()), Some(Abort::Faulty));
    assert_eq!(load(1, store, &disk[2].1), Some(Abort::Faulty));
    assert_eq!(load(1, store, &written(3, &|_| ()).1[1].1), Some(Abort::Faulty));
    assert_eq!(load(2, store, marks), Some(Abort::Task));
    let other = deal::members(3, 4, &[5; 32]);
    assert_eq!(Loaded::settled(&other[1], store, marks).err(), Some(Abort::Faulty));
    assert_eq!(Loaded::settled(&deal::members(2, 4, &[1; 32])[1], store, marks).err(), Some(Abort::Task));
    let long = written(2, &|s| s.parts(2).1.held.digits[30] = 8).1;
    assert_eq!(load(1, &long[1].0, &long[1].1), Some(Abort::Faulty));
}

#[test]
fn a_write_serves_its_own_load_alone() {
    let members = deal::members(3, 4, &[1; 32]);
    let (store, marks) = deal::stores(Form::small(1, 2), &members, &[2; 32]).0.remove(1).write();
    let load = || Loaded::settled(&members[1], &store, &marks).expect("a store");
    let (mut a, mut b) = (load(), load());
    let (of_a, of_b) = (a.tested(&[0], &[0]), b.tested(&[0], &[0]));
    assert_eq!((b.written(of_a), b.written(of_b)), (Err(Abort::State), Ok(())));
    // An older list does not serve, and a list serves only while a write is owed.
    let (old, new, again) = (a.tested(&[0], &[0]), a.tested(&[2], &[1]), a.tested(&[0], &[0]));
    assert_eq!(
        [a.written(old), a.written(new), a.written(again)],
        [Err(Abort::State), Ok(()), Err(Abort::State)]
    );
}

#[test]
fn values_out_of_range_are_refused_under_a_true_tag() {
    let (members, disk) = written(2, &|_| ());
    let load = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = disk[1].0.clone();
        change(&mut bytes);
        glaze_lasting::store::lab::retag(&members[1], &mut bytes);
        Loaded::settled(&members[1], &bytes, &disk[1].1).err()
    };
    let (share, table) = (zq::bytes(512), zq::bytes(31 * 22));
    let (tags, keys) = (198 + share + 992, 198 + share + 992 + table + 62 + 992 * 3);
    for at in [198, tags, keys, disk[1].0.len() - 32 - table] {
        assert_eq!(load(&|b| b[at..at + 16].fill(254)), None);
        assert_eq!(load(&|b| b[at..at + 17].fill(255)), Some(Abort::Faulty));
    }
    assert_eq!(load(&|b| b.push(0)), Some(Abort::Faulty));
    assert_eq!(load(&|b| b.truncate(b.len() - 3)), Some(Abort::Faulty));
}

#[test]
fn a_loaded_store_holds_what_was_written() {
    let (members, disk) = written(2, &|_| ());
    let mut dealt = deal::stores(Form::small(1, 3), &members, &[2; 32]).0;
    let mut loaded = Loaded::settled(&members[1], &disk[1].0, &disk[1].1).expect("a store");
    assert!(loaded.name() == dealt[1].name() && loaded.form() == Form::small(1, 3));
    assert!(loaded.rows().data[..] == code::encode(&dealt[1].share()[..256]).data[..]);
    assert!(loaded.store().share() == dealt[1].share());
    let label = columns::session_label(&[1; 64], &[2; 64], 0, 1);
    for j in [0, 2, 3] {
        assert!(loaded.facing(j).0.roots[..] == dealt[1].parts(j).0.roots[..]);
        assert!(loaded.facing(j).1.held.paths[..] == dealt[1].parts(j).1.held.paths[..]);
        let ((p, v), (q, w)) = (loaded.store().parts(j), dealt[1].parts(j));
        assert!(p.tags.data[..] == q.tags.data[..] && v.keys.data[..] == w.keys.data[..]);
        assert!(p.draw(&label, 2).tags.data[..] == q.draw(&label, 2).tags.data[..]);
        assert!(v.draw(&label, 2).keys.data[..] == w.draw(&label, 2).keys.data[..]);
    }
}

#[test]
fn a_load_owes_the_write_of_its_list() {
    let (members, disk) = written(2, &|_| ());
    let mut first = Loaded::settled(&members[1], &disk[1].0, &disk[1].1).expect("a store");
    let marks = first.tested(&[3], &[1]).bytes().to_vec();
    let load = || glaze_lasting::store::load(&members[1], &disk[1].0, &marks).expect("a store");
    let ((mut loaded, write), (_, other)) = (load(), load());
    let name = *loaded.name();
    assert_eq!(write.bytes(), marks);
    let owed = (Err(Abort::Unwritten), Err(Abort::Unwritten));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.marked()), owed);
    assert_eq!(loaded.written(other), Err(Abort::State));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.marked()), owed);
    assert_eq!(loaded.written(write), Ok(()));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.marked()), (Ok(()), Ok(vec![3])));
}

#[test]
fn marks_stop_each_step_until_they_are_written_and_last() {
    let (members, disk) = written(2, &|_| ());
    let load = |marks: &[u8]| Loaded::settled(&members[1], &disk[1].0, marks).expect("a store");
    let (mut loaded, mut twin) = (load(&disk[1].1), load(&disk[1].1));
    let name = *loaded.name();
    assert_eq!(loaded.lets(&name, &[0, 1, 3]), Ok(()));
    assert_eq!(loaded.lets(&[0; 64], &[0, 1, 3]), Err(Abort::Task));
    assert_eq!(loaded.lets(&name, &[0, 1, 4]), Err(Abort::Task));
    let clean = loaded.tested(&[0, 3], &[0, 0]);
    assert_eq!(clean.bytes(), disk[1].1);
    assert_eq!(
        (loaded.lets(&name, &[0, 1, 2]), loaded.marked()),
        (Err(Abort::Unwritten), Err(Abort::Unwritten))
    );
    assert_eq!(loaded.written(clean), Ok(()));
    assert_eq!(loaded.written(twin.tested(&[0], &[0])), Err(Abort::State));
    let write = loaded.tested(&[0, 3], &[0, 1 << 63]);
    assert_eq!(loaded.written(twin.tested(&[0], &[0])), Err(Abort::State));
    assert_eq!(loaded.lets(&name, &[0, 1, 2]), Err(Abort::Unwritten));
    let kept = write.bytes().to_vec();
    assert_eq!((loaded.written(write), loaded.marked()), (Ok(()), Ok(vec![3])));
    for held in [&loaded, &load(&kept)] {
        assert_eq!(
            (held.lets(&name, &[0, 1, 2]), held.lets(&name, &[1, 2, 3])),
            (Ok(()), Err(Abort::Marked))
        );
    }
    let again = loaded.tested(&[0, 2], &[2, 0]);
    assert_eq!((loaded.written(again), loaded.marked()), (Ok(()), Ok(vec![0, 3])));
    assert_eq!((loaded.lets(&name, &[0, 1, 2]), loaded.lets(&name, &[1, 2])), (Err(Abort::Marked), Ok(())));
}
