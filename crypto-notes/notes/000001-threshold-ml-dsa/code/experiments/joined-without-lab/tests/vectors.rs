//! Lines of the vectors of glaze-joined and glaze-groups, formed on the build with no feature for tests.
extern crate joined_without_lab as glaze_joined;

#[allow(dead_code)]
mod common;

use common::keys::{Listed, REDUCED, quick_in};
use glaze::centred::{File, digest};
use glaze::draw::Draw;
use glaze::key::Rest;
use glaze_groups::class::Class;
use glaze_groups::copies::{Seeds, Source};
use glaze_groups::deal::Deal;
use glaze_groups::rests::Table;
use glaze_groups::sets;
use glaze_groups::store::Store;
use glaze_joined::bound::coordinator::Trunk;
use glaze_joined::bound::pool::Party;
use glaze_joined::form::{BOUND, Form, LATE, PLAIN};
use glaze_joined::keys::{self, List};
use glaze_joined::pool::{Family, Pool, Request};
use glaze_joined::{grid, install, rotation, rows, steer, toss, tossed, wire};
use harness::seed::fixed;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;

/// The lines of a file, and the names of those that a test has met.
struct Lines(Vec<(String, String)>, Vec<String>);

impl Lines {
    fn of(file: &str) -> Lines {
        common::alone();
        Lines(
            harness::vectors::read(format!("{}/../../glaze/{file}", env!("CARGO_MANIFEST_DIR"))),
            Vec::new(),
        )
    }

    #[track_caller]
    fn text(&mut self, name: &str, value: &str) {
        assert!(self.0.iter().any(|x| x.0 == name && x.1 == value), "{name}");
        self.1.push(name.into());
    }

    #[track_caller]
    fn bytes(&mut self, name: &str, value: &[u8]) {
        self.text(name, &harness::hex(value));
    }

    #[track_caller]
    fn digest(&mut self, name: &str, value: &[u8]) {
        self.bytes(name, &harness::vectors::digest(value));
    }

    /// The count of lines that were met, and that of the file.
    fn count(mut self) -> (usize, usize) {
        self.1.sort();
        self.1.dedup();
        (self.1.len(), self.0.len())
    }
}

fn task(request: &Request) -> Vec<u8> {
    Pool::<Lattice>::coordinator(request).expect("a task").1
}

fn wide(x: &[[i64; 256]]) -> Vec<u8> {
    x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect()
}

#[test]
fn rows_keys_and_picks_of_the_plain_form() {
    let mut v = Lines::of("joined/vectors/glaze-joined.txt");
    for row in rows::ROWS.iter() {
        let (f, n) = (rows::follows(row), row.core.number);
        let x = f.numbers;
        let text = format!(
            "m0 {} m1 {} b {} constant {} slack {} n1 {} level {} far {} half_t {} lift {} root {}",
            x.m0, x.m1, x.b, x.constant, x.slack, x.n1, f.score.level, f.far, f.half_t, f.lift, f.root
        );
        v.text(&format!("row {n}"), &text);
        v.digest(&format!("record {n}"), &rows::record(row));
    }
    let seed = [3u8; 64];
    v.digest("lambda", &wire::put_fps(&toss::lambda(&seed).concat()));
    v.digest("upsilon of party 2", &wire::put_fps(&toss::upsilon(&seed, 2).concat()));
    let shifts = Vec::from_iter((0..8).flat_map(|k| toss::shifts(&seed, 2, k)));
    v.bytes("shifts of party 2, attempts 0 to 7", &shifts);
    let turn = rotation::matrix(&seed, 2, 5);
    v.digest("rotation of party 2, block 5", &Vec::from_iter(turn.iter().flat_map(|x| x.to_le_bytes())));
    for n in [207, 211] {
        let (group, keys) = quick_in(Form::PLAIN, n, 0, 4);
        v.digest(&format!("public key at row {n}"), &group.public.pk);
        v.bytes(&format!("steering name at row {n}"), &group.name);
        v.digest(&format!("kappa of party 0 at row {n}"), &keys[0].kappa().map(i32::to_le_bytes).concat());
        let mut d = Draw::new("glaze-joined/test", &[&[n]]);
        for i in 0..3 {
            let cell = |_| core::array::from_fn(|_| d.below(2048) as u16);
            let cells = Vec::from_iter((0..group.row.core.format.k()).map(cell));
            let pick = steer::steer(&group.steering, &[i; 64], &cells).expect("a pick");
            v.bytes(&format!("pick {i} at row {n}"), &pick.c_tilde[..wire::hash_bytes(&group)]);
            v.text(&format!("score of pick {i} at row {n}"), &pick.score.to_string());
        }
        if n == 211 {
            let (t0, mut packed) = (group.public.t0.concat(), Vec::new());
            wire::pack_bits(&Vec::from_iter(t0.iter().map(|&x| (4096 - x) as u32)), 13, &mut packed);
            v.bytes("4096 less t0 at row 211", &packed);
        }
    }
    let (list, mut seed) =
        (List::new(&[202, 204], &[(1 << 13) - 1, (1 << 19) - 1]).expect("a list"), [0; 64]);
    list.seed(&[7; 32], &mut seed);
    v.bytes("seed of a deal for rows 202 and 204", &seed);
    let entries = Listed::passing(&[207], 0, 1).under_reduced().entries(207).expect("entries");
    v.digest("entry of party 3 at row 207", &entries[3].digest[..]);
    let ((group, keys), mut unit) = (quick_in(Form::PLAIN, 207, 0, 1), vec![0; REDUCED.len()]);
    let (sid, secrets) = common::tossed(&group, &keys);
    v.bytes("pool: sid", &sid);
    v.bytes("pool: secrets", &secrets);
    let mut d = Draw::new("glaze-joined/test-first", &[]);
    let mut cells = Vec::from_iter((0..8).map(|_| core::array::from_fn(|_| d.below(2048) as u16)));
    cells[0][0] = 768;
    let pick = steer::steer(&group.steering, &[9; 64], &cells).expect("a pick");
    v.bytes("pick with the first cell 768 at row 207", &pick.c_tilde);
    v.text("score of this pick", &pick.score.to_string());
    let task = |blocks, family| task(&Request::of(&group, &[0, 1, 2, 3, 4], blocks, family));
    v.bytes("pool: task", &task(1, Family::Kinds));
    let mut squares = Lines::of("joined/vectors/glaze-squares.txt");
    for family in [Family::Kinds, Family::Squares, Family::Tree] {
        squares.bytes(&format!("task of one block at row 207, {family:?}"), &task(1, family));
    }
    squares.bytes("task of 8192 blocks, Kinds", &task(8_192, Family::Kinds));
    squares.digest("task of 8192 blocks, Squares", &task(8_192, Family::Squares));
    unit[618_304] = 1;
    for (name, bytes) in [("reduced", REDUCED), ("unit", &unit[..])] {
        let file = File::read(bytes).expect("a file");
        let (mut table, bd) = (steer::Table::new(&group.public, &group.row, file), digest(&[1; 32], bytes));
        let trials = Vec::from_iter((0..6).map(|r| install::trial(&mut table, &group.row, &bd, r)));
        let verdicts = Vec::from_iter(trials.iter().map(|t| t.0 as u8));
        v.bytes(&format!("verdicts of trials 0 to 5 of Rate at row 207, file {name}"), &verdicts);
        let picks = Vec::from_iter(trials.iter().flat_map(|t| t.1));
        v.digest(&format!("picks of these trials, file {name}"), &picks);
    }
    v.digest("root from sum 2 and the path 04, 05", &wire::sum_root(&[3; 64], 2, &[[4; 64], [5; 64]]));
    v.digest("root of three sums", &wire::sum_tree(&[[1; 64], [2; 64], [3; 64]])[2][0]);
    assert_eq!((v.count().0, squares.count().0), (66, 5));
}

#[test]
fn records_keys_and_strings_of_the_other_forms() {
    let mut v = Lines::of("joined/vectors/glaze-joined-wide.txt");
    for (kind, level) in [(1, 228), (2, 192), (2, 228), (3, 192), (3, 228)] {
        let row = rows::formed(207, Form { kind, level }).expect("a row");
        v.digest(&format!("record 207 of kind {kind} at level {level}"), &rows::record(&row));
    }
    let group = quick_in(Form { kind: PLAIN, level: 228 }, 207, 0, 1).0;
    v.digest("public key at row 207", &group.public.pk);
    v.bytes("steering name at row 207", &group.name);
    let wide = v.count();
    let mut v = Lines::of("joined/vectors/glaze-joined-bound.txt");
    for level in [192, 228] {
        let (group, keys) = quick_in(Form { kind: BOUND, level }, 207, 0, 1);
        v.bytes(&format!("{level}: g"), &group.digest);
        v.bytes(&format!("{level}: keys"), &Vec::from_iter(keys.iter().flat_map(|k| k.pairs.concat())));
        let request = Request::new(&group, &keys[0].set, 1);
        let (mut trunk, task) = Trunk::<Lattice>::new(&request).expect("a task");
        let open =
            |i: usize| Party::<Lattice>::open(&keys[i], &request, &task, &[5; 32], 3, &[16 + i as u8; 64]);
        let (mut parties, strings): (Vec<_>, Vec<_>) = (0..5).map(|i| open(i).expect("a start")).unzip();
        let list = trunk.strings(&strings).expect("a list");
        let gates = Vec::from_iter(parties.iter_mut().map(|p| p.take(&list).expect("gates")));
        let (sums, mut crs) = (trunk.gates(&gates).expect("sums"), Crs::new());
        request.expand(&mut crs).expect("a layout");
        for i in 0..5 {
            trunk.take(i, &parties[i].start(&crs, &keys[i], &sums[i]).expect("a nonce")).expect("a message");
        }
        let next = trunk.close(&crs).expect("a turn").to(2);
        v.bytes(&format!("{level}: task"), &task);
        v.bytes(&format!("{level}: strings"), &list);
        v.digest(&format!("{level}: gates on the first node"), &gates.concat());
        v.bytes(&format!("{level}: request 1 to party 2"), &next);
        v.bytes(&format!("{level}: gates of party 2 on node 1"), &parties[2].take(&next).expect("gates"));
        v.bytes(&format!("{level}: bytes of the dealer"), &fixed::<32>("glaze-joined/vectors", 0));
        v.bytes(&format!("{level}: mu"), &glaze::fips::mu(&group.public, b"m"));
    }
    let bound = v.count();
    let (mut v, form) = (Lines::of("joined/vectors/glaze-joined-late.txt"), Form { kind: LATE, level: 192 });
    let (group, keys) = quick_in(form, 207, 0, 1);
    v.bytes("keys of party 2", &keys[2].pairs.concat());
    v.digest("public key", &group.public.pk);
    let (row, mut d) = (rows::formed(223, form).expect("a row"), Draw::new("glaze-joined/test-rest", &[]));
    let mut sum = |most: u64| (0..4).map(|_| d.below(2 * most + 1) as i64 - most as i64).sum::<i64>();
    let x = Vec::from_iter((0..15).map(|j| core::array::from_fn(|_| sum(if j < 7 { 630 } else { 400 }))));
    let kappa = keys::design(&row, &Rest { x: x.clone(), scale: 768 }).expect("the rest passes");
    let tested = keys::tested(&row, Rest { x, scale: 768 }).expect("the rest passes");
    let (g, n0) = (Vec::from_iter((0..256).map(|i| (i - 128) << 73)), vec![[1000; 256]; 15]);
    let centres = grid::centres(&tested, &g, &n0).concat();
    v.digest("centres on it", &Vec::from_iter(centres.iter().flat_map(|x| x.to_le_bytes())));
    v.digest("kappa of the rest on the grid at row 223", &kappa.map(i32::to_le_bytes).concat());
    let late = v.count();
    let mut v = Lines::of("joined/vectors/glaze-tossed.txt");
    v.bytes("record 203", &rows::record(&rows::formed(203, Form::TOSSED).expect("a row")));
    v.digest("coefficients", &wire::put_fps(&tossed::coefficients(&[1; 64], &[2; 70]).concat()));
    let places = tossed::positions(&[1; 64], 2, &[3; 64], &[4; 96], 5).expect("positions");
    v.text("positions", &format!("{places:?}"));
    v.bytes("call secret", &tossed::call_secret(&[2; 70], &[5; 32])[..]);
    let group = quick_in(Form::TOSSED, 207, 0, 1).0;
    v.digest("call: public key", &group.public.pk);
    v.bytes("call: sn", &group.name);
    assert_eq!([wide.0, bound.0, late.0, v.count().0], [7, 18, 4, 6]);
}

#[test]
fn classes_draws_and_deals_on_groups() {
    let mut v = Lines::of("groups/vectors/glaze-groups.txt");
    let class = |form, rows: &[u8], sets: &[u32]| {
        Class::of(&List::formed(form, rows, sets).expect("a list")).expect("a class")
    };
    for row in rows::GROUPED {
        let (n, x) = (row.core.number, rows::follows(&row).numbers);
        let class = class(Form::PLAIN, &[n], &[]);
        v.text(&format!("row {n}"), &format!("m0 {} b {} n1 {} constant {}", x.m0, x.b, x.n1, x.constant));
        v.digest(&format!("record {n}"), &rows::record(&row));
        let steps = Vec::from_iter((1..=class.m()).map(|z| class.steps(z)));
        v.text(&format!("steps {n}"), &format!("{steps:?}"));
        let weights = class.weights(row.core.signers).expect("weights");
        v.text(&format!("weights {n}"), &format!("{:?}", &weights[..class.m()]));
        v.bytes(&format!("class {n}"), &class.digest());
        let shared = (0..class.seeds()).map(|x| [(x % 251) as u8; 32]).collect();
        let (seeds, source) =
            (Seeds { own: Box::new([255; 32]), shared }, Source::new(&class, &[1; 64], &[2; 64]));
        let (mut root, mut drawn) = ([0; 64], [0; 64]);
        let table = |i: usize| Table::new(&source, i, &seeds).expect("a table");
        source.root(1, &seeds, 0b110, &mut root);
        table(1).drawn(&mut drawn).expect("draws");
        v.bytes(&format!("root of 1 and 2 at {n}"), &root);
        v.bytes(&format!("drawn at {n}"), &drawn);
        v.digest(&format!("part at {n}"), &wide(&source.part(1, &seeds, &[3; 64]).expect("a part")));
        let set = sets::all(class.n()) ^ sets::all(class.n() + 2 - row.core.signers) | 0b11;
        v.digest(&format!("rest at {n}"), &wide(&table(1).rest(set).expect("a rest").x));
        let idle = class.n() - row.core.signers;
        let set = sets::all(class.n() - idle / 2) ^ sets::all(idle - idle / 2);
        v.digest(&format!("middle rest at {n}"), &wide(&table(class.n() / 2).rest(set).expect("a rest").x));
    }
    for (list, sets) in [(&[148u8][..], &[][..]), (&[142, 145], &[(1 << 17) - 1, (1 << 25) - 1])] {
        let class = class(Form::PLAIN, list, sets);
        let deal = Deal::new(&class, &[4; 64], &[5; 64]).expect("a deal");
        let passes = common::passes(&class, &deal).expect("the key passes its check");
        let (stores, n) = (deal.finish(&passes).expect("stores"), list[0]);
        let read = Store::read(stores[1].record(), 1, &stores[1].write()).expect("a store");
        let key = read.drawn().expect("a table").key(n, &Vec::from_iter(0..class.t())).expect("a key");
        v.bytes(&format!("kid of a deal at {n}"), &stores[1].record().kid());
        v.digest(&format!("store of party 1 at {n}"), &stores[1].write());
        v.bytes(&format!("own key of party 1 at {n}"), &key.pairs[1]);
        v.digest(&format!("share of party 1 at {n}"), &wide(&key.share));
        v.digest(&format!("kappa of party 1 at {n}"), &key.kappa().map(i32::to_le_bytes).concat());
    }
    v.bytes("class of 142 and 145 in the tossed form", &class(Form::TOSSED, &[142, 145], &[]).digest());
    let (met, lines) = v.count();
    assert_eq!(met, lines);
}
