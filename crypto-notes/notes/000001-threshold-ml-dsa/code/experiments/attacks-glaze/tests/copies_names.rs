//! False names, approvals and commits with no approval, at 8 of 8 with a dealt key, on blocks of two attempts and
//! dealt coins that are moved into the window. No process is copied.
use attacks_glaze::copies::{APPROVED, Ready, sent};
use attacks_glaze::plain::{World, answer, combine, each, head, load, prove, release, start, sum_links};
use attacks_glaze::{honest, report};
use glaze::fips::Public;
use glaze::params::{Row, row};
use glaze::session::{Abort, Group, Signer, sum_cells};
use glaze_proof::Params;
use harness::seed::Seeds;
use std::collections::HashMap;

type List = Vec<Vec<u8>>;
type Record = HashMap<&'static str, List>;

fn world(name: &'static str) -> World {
    World::on_row(Row { per_block: 2, ..row(8, 8).unwrap() }, Seeds::Fixed(name))
}

fn coins(w: &World, pool: u64, blocks: usize) -> ([u8; 32], honest::Dealt) {
    let (id, mut coins) = w.coins(pool, blocks);
    honest::into_window(&mut coins);
    (id, coins)
}

/// A pool and two blocks up to Score. Each list of replies may change on its way to the first places, up to this
/// count. It gives the lists by the step that takes them, and the refusal at the first place that refuses.
fn run(w: &World, pool: u64, to: usize, change: impl Fn(&str, &mut List, &Record)) -> (Record, String) {
    let ((id, coins), mut record) = (coins(w, pool, 2), Record::new());
    let mut s = w.processes(&id, &coins);
    type Call<'a> = &'a (dyn Fn(usize, &mut Signer, &[u8]) -> Result<Vec<u8>, Abort> + Sync);
    let mut step = |s: &mut [Signer], name, list: List, call: Call| {
        let mut shown = list.clone();
        change(name, &mut shown, &record);
        let replies = each(s, |i, x| call(i, x, &if i < to { &shown } else { &list }.concat()));
        record.insert(name, list);
        replies.map_err(|why| format!("{name} {why:?}"))
    };
    let mut all = || -> Result<(), String> {
        let s = &mut s[..];
        let first = each(s, |i, x| x.pool_start(&start(&id, &w.set, 2), &w.bytes("pool", i, 0))).unwrap();
        let secrets = step(s, "Pool2", first, &|_, x, m| x.pool_echo(m))?;
        let links = sum_links(&step(s, "Pool3", secrets, &|_, x, m| x.pool_toss(m))?);
        let checks = each(s, |_, x| x.pool_link(&links)).unwrap();
        let commits = step(s, "Pool5", checks, &|i, x, m| x.pool_check(m, &w.bytes("check", i, 0)))?;
        let openings = step(s, "Pool6", commits, &|_, x, m| x.pool_settle(m))?;
        step(s, "Pool7", openings, &|_, x, m| x.pool_ready(m).map(|()| vec![]))?;
        for (b, names) in [["Reveal 0", "Score 0"], ["Reveal", "Score"]].into_iter().enumerate() {
            let head = head(&id, b);
            let commits = each(s, |i, x| x.commit(&head, &w.bytes("commit", i, 0))).unwrap();
            let sums = sum_cells(&w.group, &commits.iter().map(|r| &r[64..]).collect::<Vec<_>>()).unwrap();
            let cms = commits.iter().map(|r| r[..64].to_vec()).collect();
            let request = |m: &[u8]| [&head, &8u32.to_le_bytes()[..], APPROVED, m, &sums].concat();
            let pads = step(s, names[0], cms, &|_, x, m| x.reveal(&request(m), APPROVED))?;
            let score = |i, x: &mut Signer, m: &[u8]| x.score(&[&head, m].concat(), &w.bytes("score", i, 0));
            step(s, names[1], pads, &score)?;
        }
        Ok(())
    };
    let end = all().err().unwrap_or("no refusal".into());
    (record, end)
}

fn at_steps(w: &World, steps: &[&str], to: usize, change: impl Fn(&str, &mut List, &Record)) -> String {
    let one = |at: &&str| {
        run(w, 1, to, |step, list, record| {
            if step == *at {
                change(step, list, record)
            }
        })
        .1
    };
    steps.iter().map(one).collect::<Vec<_>>().join(", ")
}

/// All eight are honest in the first two moves, where the coordinator lies to place 0. In the third it joins the
/// replies with no test of their lengths and sends them to all, and places 2 and 6 cheat.
#[test]
fn honest_parties_are_named() {
    let w = world("attacks-glaze/copies-names");
    let (old, end) = run(&w, 0, 0, |_, _, _| {});
    report("control, no change", &end, "no refusal");
    let replayed = at_steps(&w, &["Pool3", "Pool5", "Pool7", "Score"], 1, |step, list, _| {
        list[5] = old[step][5].clone()
    });
    let expected = "Pool3 Party(5), Pool5 Party(5), Pool7 Party(5), Score Party(5)";
    report("the reply of place 5 from another pool", &replayed, expected);
    let replayed = at_steps(&w, &["Score"], 1, |_, list, record| list[5] = record["Score 0"][5].clone());
    report("the reply of place 5 from another block", &replayed, "Score Party(5)");
    let changed = [("Pool2", 64), ("Pool2", 128), ("Pool6", 0), ("Reveal", 0)]
        .map(|(step, at)| at_steps(&w, &[step], 1, |_, list, _| list[5][at] ^= 1));
    report("a changed commitment at place 5", &changed.join(", "), expected);
    let doubled =
        at_steps(&w, &["Pool2", "Pool3", "Pool5", "Pool6", "Pool7", "Reveal", "Score"], 8, |_, list, _| {
            (list[2], list[6]) = (list[2].repeat(2), vec![]);
        });
    let expected = "Pool2 Coordinator, Pool3 Party(3), Pool5 Party(3), Pool6 Coordinator, Pool7 Party(3), \
        Reveal Coordinator, Score Party(3)";
    report("a double value at place 2 and none at place 6", &doubled, expected);
}

/// The group as place 5 holds it.
fn other(w: &World, proof: Params, t0: impl Fn(i64) -> i64, per_block: usize) -> std::sync::Arc<Group> {
    let p = &w.group.public();
    let t1: Vec<_> = p.t1.iter().map(|x| x.map(i64::from)).collect();
    let public =
        Public::from_parts(p.format, p.rho, &t1, &p.t0.iter().map(|x| x.map(&t0)).collect::<Vec<_>>());
    let group = glaze::dealer::group_plain(row(8, 8).unwrap(), proof, public, None).unwrap();
    let mut group = std::sync::Arc::into_inner(group).unwrap();
    *group.parts().per_block = per_block;
    group.into()
}

fn with(w: &World, group: std::sync::Arc<Group>, id: &[u8; 32], coins: &honest::Dealt) -> Vec<Signer> {
    let mut s = w.processes(id, coins);
    s[5] = Signer::new(group.clone(), load(&group, &w.stores[5]));
    s[5].take_coins(coins.coins(*id, &w.set, 5));
    s
}

/// What places 0 and 5 say at Answer.
fn answers(s: &mut [Signer], head: &[u8], proofs: &List) -> String {
    let said = [0, 5].map(|i| s[i].answer(&answer(head, proofs, i)).map(|_| "a response"));
    format!("place 0 {:?}, place 5 {:?}", said[0], said[1])
}

/// All eight and the coordinator are honest, and place 5 holds another description of the group.
#[test]
fn unlike_descriptions_name_honest_parties() {
    let w = world("attacks-glaze/copies-unlike");
    let named = "place 0 Err(Party(5)), place 5 Err(Party(0))";
    let cases = [
        (
            "control, the same",
            other(&w, Params::level192(), |x| x, 2),
            r#"place 0 Ok("a response"), place 5 Ok("a response")"#,
        ),
        ("another t0", other(&w, Params::level192(), |x| -x, 2), named),
        ("the other set of the argument", other(&w, Params::level228(), |x| x, 2), named),
    ];
    for (case, group, expected) in cases {
        let (id, coins) = coins(&w, 0, 1);
        let mut s = with(&w, group, &id, &coins);
        w.pool(&mut s, &id, 1, |_| 0).unwrap();
        let block = w.scored(&mut s, &id, 0, APPROVED, |_| 0, |_| 0).unwrap();
        let proofs = each(&mut s, |_, x| x.prove(&w.call(&block, 0).unwrap().1)).unwrap();
        report(case, &answers(&mut s, &head(&id, 0), &proofs), expected);
    }
}

/// Place 5 holds blocks of four attempts, which only the feature testing of glaze can give it. A coordinator that asks it for one block, and the others for two, reaches
/// Answer. The contents then differ, since the padded sums differ in length.
#[test]
fn unlike_sizes_of_a_block() {
    let w = world("attacks-glaze/copies-sizes");
    let (id, coins) = coins(&w, 0, 2);
    let mut s = with(&w, other(&w, Params::level192(), |x| x, 4), &id, &coins);
    let refusal = s[5].pool_start(&start(&id, &w.set, 2), &w.bytes("pool", 5, 0)).err();
    report("one request of Pool1 for all", &format!("place 5 {refusal:?}"), "place 5 Some(Coordinator)");
    let start = |i| start(&id, &w.set, if i == 5 { 1 } else { 2 });
    let first = each(&mut s, |i, x| x.pool_start(&start(i), &w.bytes("pool", i, 0))).unwrap();
    let secrets = each(&mut s, |_, x| x.pool_echo(&first.concat())).unwrap();
    let links = sum_links(&each(&mut s, |_, x| x.pool_toss(&secrets.concat())).unwrap());
    let checks = each(&mut s, |_, x| x.pool_link(&links)).unwrap().concat();
    let commits = each(&mut s, |i, x| x.pool_check(&checks, &w.bytes("check", i, 0))).unwrap();
    let openings = each(&mut s, |_, x| x.pool_settle(&commits.concat())).unwrap();
    each(&mut s, |_, x| x.pool_ready(&openings.concat())).unwrap();
    let (head, two) = (head(&id, 0), 64 + 2 * w.group.cells_bytes());
    let commits = each(&mut s, |i, x| x.commit(&head, &w.bytes("commit", i, 0))).unwrap();
    let cut: List = commits.iter().map(|r| r[..two].to_vec()).collect();
    let (reveal, _) = attacks_glaze::plain::reveal(&w.group, &id, 0, APPROVED, &cut);
    let longer = |i: usize| [&reveal[..], &commits[i][two..]].concat();
    let pads = each(&mut s, |i, x| x.reveal(&longer(i), APPROVED)).unwrap();
    let request = [head.clone(), pads.concat()].concat();
    let scores = each(&mut s, |i, x| x.score(&request, &w.bytes("score", i, 0))).unwrap();
    let listed: Vec<_> = scores.iter().map(|x| attacks_glaze::plain::fp(x)).collect();
    let proofs = each(&mut s, |_, x| x.prove(&prove(&id, 0, 0, &listed))).unwrap();
    let expected = "place 0 Err(Nobody), place 5 Err(Nobody)";
    report("a request for each size", &answers(&mut s, &head, &proofs), expected);
}

/// The count of valid signatures on a message from a pool of three blocks, where each host passes these bytes.
fn signatures(w: &World, message: &[u8], passed: &[u8]) -> String {
    let (id, coins) = coins(w, 0, 3);
    let (mut s, mut made) = (Ready::new(w, id, coins).1, std::collections::HashSet::new());
    for b in 0..3 {
        let commits = each(&mut s, |i, x| x.commit(&head(&id, b), &w.bytes("commit", i, 0))).unwrap();
        let (reveal, sums) = attacks_glaze::plain::reveal(&w.group, &id, b, message, &commits);
        let pads = match each(&mut s, |_, x| x.reveal(&reveal, passed)) {
            Ok(pads) => pads,
            Err(why) => return format!("Reveal {why:?}"),
        };
        let request = [head(&id, b), pads.concat()].concat();
        let scores = each(&mut s, |i, x| x.score(&request, &w.bytes("score", i, 0))).unwrap();
        let message = message.to_vec();
        let block =
            attacks_glaze::plain::Scored { id, b, message, commits, reveal, sums, pads, request, scores };
        let pick = w.pick(&block, 0).unwrap();
        let responses = release(&mut s, &prove(&id, b, 0, &sent(&block, 0))).unwrap().1;
        let valid = |sig: &Vec<u8>| harness::stock::verifies(&w.group.public().pk, b"", &block.message, sig);
        made.extend(combine(&w.group, &pick, &responses).filter(valid));
    }
    format!("{} signatures", made.len())
}

/// Reveal takes the approved bytes and nothing that names a key, so no call can refuse an approval for another key.
#[test]
fn approvals() {
    let (w, second) = (world("attacks-glaze/copies-approvals"), world("attacks-glaze/copies-second"));
    report("one approval, three blocks", &signatures(&w, APPROVED, APPROVED), "3 signatures");
    report("the same bytes under a second key", &signatures(&second, APPROVED, APPROVED), "3 signatures");
    report("empty bytes, the empty message", &signatures(&w, b"", b""), "3 signatures");
    report("control, empty bytes, another message", &signatures(&w, b"m", b""), "Reveal Coordinator");
}

#[test]
fn a_whole_pool_commits_with_no_approval() {
    let w = world("attacks-glaze/copies-commits");
    let (id, coins) = coins(&w, 0, 16);
    let mut s = Ready::new(&w, id, coins).1;
    let commit = |b| each(&mut s, |i, x| x.commit(&head(&id, b), &w.bytes("commit", i, 0))).ok();
    let done: Vec<List> = (0..16).filter_map(commit).collect();
    report("Commit", &format!("{} of 16 blocks", done.len()), "16 of 16 blocks");
    let request = attacks_glaze::plain::reveal(&w.group, &id, 0, b"m", &done[0]).0;
    let refusal = s[0].reveal(&request, APPROVED).err();
    report("control, Reveal on a message with no approval", &format!("{refusal:?}"), "Some(Coordinator)");
}
