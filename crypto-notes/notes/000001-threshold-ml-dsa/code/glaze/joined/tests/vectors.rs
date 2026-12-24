//! Test vectors, pinned in vectors/glaze-joined.txt: the numbers of each row, what a toss seed gives, picks, layouts,
//! and whole runs. Those of level 228 stand in vectors/glaze-joined-wide.txt. WRITE_VECTORS=1 writes the files anew.
#[allow(dead_code)]
mod common;
#[path = "common/squares.rs"]
mod dealt;
#[path = "cases/tossed_vectors.rs"]
mod tossed;
use common::keys::{Listed, REDUCED};
use common::run;
use glaze::centred::{File, digest};
use glaze::draw::Draw;
use glaze::params::P;
use glaze_joined::form::{Form, PLAIN};
use glaze_joined::keys::List;
use glaze_joined::listing::{FOUR, Lister, Shares, pad};
use glaze_joined::place::{Placement, Sign};
use glaze_joined::{blocks, coordinator, gates, install, pool, rotation, rows, steer, toss, wire};
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-joined.txt");
    let mut v =
        Vectors::open(path, "glaze-joined: rows, the toss, picks, one block step by step, and whole runs.");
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
    v.bytes(
        "shifts of party 2, attempts 0 to 7",
        &(0..8).flat_map(|k| toss::shifts(&seed, 2, k)).collect::<Vec<_>>(),
    );
    let turn = rotation::matrix(&seed, 2, 5);
    v.digest("rotation of party 2, block 5", &turn.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
    let fixed = blocks::fixed(&toss::context(&seed, 2, 5), &[4; 32], 9);
    v.digest("direction of attempt 9", &fixed.a.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
    v.text("indices of attempt 9", &format!("{} {}", fixed.j, fixed.j2));
    for number in [run::SMALL, 211] {
        let (group, keys) = common::keys::quick(number, 0, 4);
        v.digest(&format!("public key at row {number}"), &group.public.pk);
        v.bytes(&format!("steering name at row {number}"), &group.name);
        v.digest(
            &format!("kappa of party 0 at row {number}"),
            &keys[0].kappa().map(i32::to_le_bytes).concat(),
        );
        let mut d = Draw::new("glaze-joined/test", &[&[number]]);
        for i in 0..3 {
            let cell = |_| core::array::from_fn(|_| d.below(2048) as u16);
            let cells: Vec<[u16; 256]> = (0..group.row.core.format.k()).map(cell).collect();
            let pick = steer::steer(&group.steering, &[i; 64], &cells).expect("a pick");
            v.bytes(&format!("pick {i} at row {number}"), &pick.c_tilde[..wire::hash_bytes(&group)]);
            v.text(&format!("score of pick {i} at row {number}"), &pick.score.to_string());
        }
    }
    // One block on dealt coins: requests for Reveal, Score and Prove, and all replies but those to Reveal.
    let mut d = run::Desk::new(5, 2, 1, "glaze-joined/vectors");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    v.bytes("sid", &pool.sid);
    v.digest("replies to Commit", &committed.concat());
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    v.bytes("request for Reveal", &block.reveal_request());
    let request = d.reveal(&mut block, b"m");
    v.bytes("request for Score", &request);
    v.bytes("replies to Score", &d.score(&mut block, &request).concat());
    let k = block.call().expect("a call");
    v.digest("request for Prove", &block.prove_request(k));
    let proofs = d.prove(&block.prove_request(k)).expect("proofs");
    v.digest("replies to Prove", &proofs.concat());
    let each = block.answer_requests(&proofs).expect("requests");
    let responses: Vec<Vec<u8>> = (0..5).map(|i| d.signers[i].answer(&each[i]).expect("an answer")).collect();
    v.digest("replies to Answer", &responses.concat());
    v.digest("signature of the block", &block.combine(k, &responses).expect("a signature"));
    for number in [run::SMALL, 211] {
        let (group, keys) = common::keys::quick(number, 0, 4);
        let mut meter = Meter::new(keys.len()).with_transcript();
        let sig = run::whole::<Plain>(&mut meter, &group, keys, 2, Seeds::Fixed("glaze-joined/vectors"));
        v.digest(&format!("signature of a run at row {number}"), &sig.expect("signed"));
        v.bytes(&format!("transcript of a run at row {number}"), &meter.transcript());
    }
    let t0 = common::keys::quick(211, 0, 4).0.public.t0.concat();
    let mut packed = Vec::new();
    wire::pack_bits(&t0.iter().map(|&x| (4096 - x) as u32).collect::<Vec<_>>(), 13, &mut packed);
    v.bytes("4096 less t0 at row 211", &packed);
    parts(&mut v);
    call(&mut v, Form::PLAIN);
    v.finish();
}

#[test]
fn vectors_at_228_bits() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-joined-wide.txt");
    let mut v =
        Vectors::open(path, "glaze-joined at level 228: records, one call in bytes, and a whole run.");
    for (kind, level) in [(1, 228), (2, 192), (2, 228), (3, 192), (3, 228)] {
        let row = rows::formed(run::SMALL, Form { kind, level }).expect("a row");
        v.digest(&format!("record 207 of kind {kind} at level {level}"), &rows::record(&row));
    }
    let wide = Form { kind: PLAIN, level: 228 };
    let (group, keys) = common::keys::quick_in(wide, run::SMALL, 0, 1);
    v.digest("public key at row 207", &group.public.pk);
    v.bytes("steering name at row 207", &group.name);
    let mut meter = Meter::new(keys.len()).with_transcript();
    let sig = run::whole::<Plain>(&mut meter, &group, keys, 2, Seeds::Fixed("glaze-joined/vectors"));
    v.digest("signature of a run at row 207", &sig.expect("signed"));
    v.bytes("transcript of a run at row 207", &meter.transcript());
    call(&mut v, wide);
    v.finish();
}

/// Values that no run above shows on their own.
fn parts(v: &mut Vectors) {
    let (list, mut seed) =
        (List::new(&[202, 204], &[(1 << 13) - 1, (1 << 19) - 1]).expect("a list"), [0; 64]);
    list.seed(&[7; 32], &mut seed);
    v.bytes("seed of a deal for rows 202 and 204", &seed);
    let entries = Listed::passing(&[run::SMALL], 0, 1).under_reduced().entries(run::SMALL).expect("entries");
    v.digest("entry of party 3 at row 207", &entries[3].digest[..]);
    let (group, keys) = common::keys::quick(run::SMALL, 0, 1);
    let mut d = Draw::new("glaze-joined/test-first", &[]);
    let mut cells: Vec<[u16; 256]> = (0..8).map(|_| core::array::from_fn(|_| d.below(2048) as u16)).collect();
    cells[0][0] = 768;
    let pick = steer::steer(&group.steering, &[9; 64], &cells).expect("a pick");
    v.bytes("pick with the first cell 768 at row 207", &pick.c_tilde);
    v.text("score of this pick", &pick.score.to_string());
    let mut unit = vec![0; REDUCED.len()];
    unit[618_304] = 1;
    for (name, bytes) in [("reduced", REDUCED), ("unit", &unit[..])] {
        let file = File::read(bytes).expect("a file");
        let (mut table, bd) = (steer::Table::new(&group.public, &group.row, file), digest(&[1; 32], bytes));
        let trials = Vec::from_iter((0..6).map(|r| install::trial(&mut table, &group.row, &bd, r)));
        let verdicts = Vec::from_iter(trials.iter().map(|t| t.0 as u8));
        v.bytes(&format!("verdicts of trials 0 to 5 of Rate at row 207, file {name}"), &verdicts);
        v.digest(
            &format!("picks of these trials, file {name}"),
            &Vec::from_iter(trials.iter().flat_map(|t| t.1)),
        );
    }
    let leaves = blocks::shorts(48, &[[1; 48], [2; 48], [3; 48]].concat());
    let (root, path) = blocks::root_and_path(48, &toss::context(&[3; 64], 2, 5), &leaves, 2);
    v.digest(
        "root of three leaves and the path of leaf 2",
        &blocks::packed(48, &[vec![root], path.to_vec()].concat()),
    );
    v.digest("root from sum 2 and the path 04, 05", &wire::sum_root(&[3; 64], 2, &[[4; 64], [5; 64]]));
    v.digest("root of three sums", &wire::sum_tree(&[[1; 64], [2; 64], [3; 64]])[2][0]);
    for (chain, index) in [(8, 7), (18, 6)] {
        let points = 1 << index;
        let comb = Vec::from_iter(gates::comb(index).iter().flat_map(|x| x.to_le_bytes()));
        v.digest(&format!("comb of {points} points"), &comb);
        let place = Placement::new(5000, chain, points).expect("a layout");
        let (layout, mut places) = (place.layout(), vec![place.mask(4999, 3)]);
        for s in (0..chain).map(Sign::Chain).chain((0..index).map(Sign::Index)) {
            places.push(place.sign(s, 19_999));
            places.extend((0..place.twins(s)).map(|j| place.twin(s, j, 19_999)));
        }
        let pairs = Vec::from_iter((0..layout.pairs()).flat_map(|p| layout.pair(p).map(|c| c as u8)));
        let name = format!("5000 quartets, chain {chain}, {points} points");
        v.text(&format!("layout of {name}"), &format!("{} {}", layout.ciphertexts(), layout.pairs()));
        v.digest(&format!("pairs of {name}"), &pairs);
        let bytes = Vec::from_iter(places.iter().flat_map(|&p| (p as u32).to_le_bytes()));
        v.digest(&format!("places of the last coin of {name}"), &bytes);
    }
    let (request, mut crs, mut secrets) =
        (pool::Request::new(&group, &keys[0].set, 1), Crs::new(), Vec::new());
    request.expand(&mut crs).expect("a layout");
    let mut keep = |round: usize, sent: &[Vec<u8>], _: &mut [Vec<u8>]| {
        secrets.extend(sent.iter().filter(|_| round == 11).flatten());
    };
    let (mut meter, seeds) = (Meter::new(5), Seeds::Fixed("glaze-joined/vectors"));
    meter.begin(Phase::Offline);
    let made = common::pool::changed::<Plain>(&mut meter, &crs, &keys, &request, seeds, 3, &mut keep);
    v.bytes("pool: sid", &made.expect("a pool").1.sid);
    v.bytes("pool: task", &pool::Pool::<Plain>::coordinator(&request).expect("a task").1);
    v.bytes("pool: secrets", &secrets);
}

/// Base 64 of RFC 4648, with no padding.
fn base64(bytes: &[u8]) -> String {
    let letters = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let byte = |i: usize| bytes.get(i).map_or(0, |&b| b as usize);
    let six = |i: usize| (byte(6 * i / 8) << 8 | byte(6 * i / 8 + 1)) >> (10 - 6 * i % 8) & 63;
    (0..(8 * bytes.len()).div_ceil(6)).map(|i| letters[six(i)] as char).collect()
}

/// One call at row 207 in bytes that a second program can verify: List, Toss and Link on named coins for four
/// blocks, and then attempt 1 of block 3. Party 1 proves and party 2 answers.
fn call(v: &mut Vectors, form: Form) {
    let (group, keys) = common::keys::quick_in(form, run::SMALL, 0, 1);
    let (set, sid, listed, last) = (keys[0].set.clone(), [0x11; 64], [0x12; 64], [0x13; 64]);
    let request = pool::Request::new(&group, &set, 4);
    let mut d = Draw::new("glaze-joined/test-coins", &[]);
    let mut four = || core::array::from_fn(|_| Fp::new(d.below(P)));
    let mut shares =
        Vec::from_iter((0..5).map(|_| Shares { e: [four(), four()].concat(), mu: vec![four(), four()] }));
    let middle = Fp::from_i64(group.follows.score.level + group.follows.score.window / 2);
    for a in 0..8 {
        shares[0].e[a] = (1..5).fold(middle, |x, p| x - shares[p].e[a]);
    }
    let new = |p: usize| Lister::new(request.setting(), p, &keys[p].kappa(), &[0x20 + p as u8; 64]);
    let (mut listers, mut list) = (Vec::from_iter((0..5).map(new)), Vec::new());
    for (p, mut s) in shares.into_iter().enumerate() {
        pad(&mut s, &keys[p].pairs.concat(), p, &set, &sid);
        list.extend(listers[p].list(&sid, s).expect("an entry"));
    }
    let secrets = Vec::from_iter(listers.iter_mut().flat_map(|l| l.toss(&list, &listed).expect("a secret")));
    let linked = Vec::from_iter(listers.iter_mut().map(|l| l.link(&secrets).expect("shares")));
    let links = Vec::from_iter((0..8).map(|j| linked.iter().fold(Fp::ZERO, |x, l| x + l.1[j])));
    let entries = Vec::from_iter(linked.iter().flat_map(|l| l.2.clone()));
    let ready = Vec::from_iter(listers.iter_mut().map(|l| {
        l.settle(&links, &entries).expect("the proofs hold");
        l.ready(&last).expect("a pool")
    }));
    // At level 228 the long values stand in base 64 or by their digests, so that the file stays short.
    let plain = form == Form::PLAIN;
    if plain {
        v.bytes("call: list", &list);
    } else {
        v.bytes("call: entry of party 1", &list[list.len() / 5..2 * list.len() / 5]);
    }
    v.bytes("call: secrets", &secrets);
    v.bytes("call: toss", &linked[0].0);
    v.bytes("call: links", &wire::put_fps(&links));
    v.bytes("call: ties", &Vec::from_iter(linked.iter().flat_map(|l| l.2[..FOUR].to_vec())));
    if plain {
        v.bytes("call: proof on the key block of party 1", &linked[1].2[FOUR..]);
    } else {
        v.digest("call: digest of the proof on the key block of party 1", &linked[1].2[FOUR..]);
    }
    let public = ready[0].public();
    let mut d =
        run::Desk { signers: run::signers(&group, keys, ready), group: group.clone(), pool: public.clone() };
    let committed = d.commit(3);
    let mut block = coordinator::Block::new(&group, &public, 3, &committed).expect("sums");
    v.bytes("call: request for Reveal", &block.reveal_request());
    let request = d.reveal(&mut block, b"m");
    v.bytes("call: request for Score", &request);
    v.bytes("call: replies to Score", &d.score(&mut block, &request).concat());
    let k = 1;
    let proofs = d.prove(&block.prove_request(k)).expect("proofs");
    for (name, bytes) in
        [("request for Prove", &block.prove_request(k)), ("reply to Prove of party 1", &proofs[1])]
    {
        if plain {
            v.bytes(&format!("call: {name}"), bytes);
        } else {
            v.text(&format!("call: {name}"), &base64(bytes));
        }
    }
    let each = block.answer_requests(&proofs).expect("requests");
    let (from, to) = (wire::HEAD + 5 * FOUR, wire::HEAD + 4 * FOUR + 2 + proofs[1].len());
    v.bytes("call: request for Answer, head and links", &each[2][..from]);
    v.digest("call: request for Answer to party 2, first proof", &each[2][from..to]);
    if !plain {
        return;
    }
    let responses: Vec<Vec<u8>> = (0..5).map(|i| d.signers[i].answer(&each[i]).expect("an answer")).collect();
    v.bytes("call: reply to Answer of party 2", &responses[2]);
    let values = Vec::from_iter(responses.iter().map(|r| wire::unpack_bits(r, 20, 1792).expect("values")));
    let sum = Vec::from_iter((0..1792).map(|i| values.iter().map(|x| x[i]).sum::<u32>() % ((1 << 20) - 3)));
    let mut packed = Vec::new();
    wire::pack_bits(&sum, 20, &mut packed);
    v.bytes("call: sum of the replies to Answer", &packed);
    v.digest("call: signature", &block.combine(k, &responses).expect("a signature"));
}

/// Vectors, pinned in vectors/glaze-squares.txt. The slot at place x holds (x + 2^20)^5 + 3, far and the factors of
/// the links are those of common/squares.rs, and numbers enter digests in 8 bytes. WRITE_VECTORS=1 writes the file anew.
#[test]
fn squares() {
    use dealt::{run as play, shape};
    use glaze_joined::pool::{Family, Pool, Request};
    use glaze_joined::slots::{Slots, choose};
    use moulin_core::field::Fp;
    use moulin_mpc::testing::World;
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-squares.txt");
    let mut v =
        Vectors::open(path, "glaze-squares: shapes, runs (quartets, chain, points, shape) and tasks.");
    let bytes = |x: &mut dyn Iterator<Item = u64>| Vec::from_iter(x.flat_map(u64::to_le_bytes));
    let chosen = [(23, 14, 128, 17, 0), (23, 14, 128, 17, 1), (1_148, 14, 128, 17, 0), (612, 22, 64, 17, 1)];
    let chosen = chosen.map(|(q, n, points, t, tree)| {
        let s = choose(q, n, points, t, tree == 1).expect("a shape");
        v.bytes(
            &format!("shape for {q} quartets, chain {n}, {points} points, {t} signers, tree {tree}"),
            &s.bytes(),
        );
        (q, n, points, s)
    });
    for (q, n, points, t) in
        [(2_295, 14, 128, 17), (4_096, 9, 128, 7), (12_285, 14, 128, 25), (12_000, 18, 64, 13)]
            .into_iter()
            .chain([(709, 14, 128, 7), (709, 14, 128, 17), (13_653, 14, 128, 17), (14_664, 16, 64, 25)])
            .chain([(16_500, 8, 128, 5), (14_500, 16, 64, 25), (383, 22, 64, 3)])
    {
        let s = choose(q, n, points, t, false).expect("a shape");
        v.bytes(
            &format!("shape for {q} quartets, chain {n}, {points} points, {t} signers, tree 0"),
            &s.bytes(),
        );
    }
    let named = (0..8).map(|f| (2, 9 + f % 2, 64 << (f / 2 % 2), shape(f, 0, [1, f % 2, f / 4])));
    let wide = [
        (4_200, 5, 128, shape(7, 0, [3, 1, 1])),
        (2_100, 4, 64, shape(7, 0, [1, 1, 0])),
        (2_295, 14, 128, shape(7, 0, [1, 1, 0])),
    ];
    for (q, n, points, s) in chosen.into_iter().chain(named).chain(wide) {
        let make = || Slots::new(q, n, points, s).expect("within the caps");
        let (slots, name) = (make(), format!("{q} {n} {points} {:?}", s.bytes()));
        let layout = slots.layout();
        v.text(
            &format!("sizes of {name}"),
            &format!("{} {} {}", layout.ciphertexts(), layout.pairs(), slots.masks()),
        );
        let mut pairs = (0..layout.pairs()).flat_map(|p| layout.pair(p)).map(|c| c as u64);
        v.digest(&format!("pairs of {name}"), &bytes(&mut pairs));
        let coin = |k: usize| {
            let sources = Vec::from_iter((0..n + slots.index).map(|i| slots.source(k, i)));
            [sources, Vec::from_iter((0..slots.masks()).map(|m| slots.mask(k, m))), vec![slots.plain(k)]]
                .concat()
        };
        v.digest(&format!("places of {name}"), &bytes(&mut (0..4 * q).flat_map(coin).map(|x| x as u64)));
        let world = World::with(layout, 1, "vectors", |x| {
            (0..x.len()).for_each(|i| x[i] = Fp::from_i64(i as i64 + (1 << 20)).pow(5) + Fp::from_i64(3))
        });
        let (run, all) = play(&make, world, &|_, _| ());
        let opened = moulin_mpc::program::audit::public(&run.world.programs[0])[0];
        v.digest(
            &format!("squares, openings and links of {name}"),
            &bytes(&mut opened.iter().map(|x| x.value())),
        );
        let e = run.world.values(all[0].view().1);
        v.digest(&format!("coins of {name}"), &bytes(&mut e.iter().map(|x| x.value())));
    }
    let (group, keys) = common::keys::quick(run::SMALL, 0, 4);
    for family in [Family::Kinds, Family::Squares, Family::Tree] {
        let task =
            Pool::<Plain>::coordinator(&Request::of(&group, &keys[0].set, 1, family)).expect("a task").1;
        v.bytes(&format!("task of one block at row 207, {family:?}"), &task);
    }
    let task = |family| Pool::<Plain>::coordinator(&Request::of(&group, &keys[0].set, 8_192, family));
    v.bytes("task of 8192 blocks, Kinds", &task(Family::Kinds).expect("a task").1);
    v.digest("task of 8192 blocks, Squares", &task(Family::Squares).expect("a task").1);
    v.finish();
}
