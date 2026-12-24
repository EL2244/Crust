//! A giver of key tags that lies (proofs/stateless-keygen.md, section 6). Party 0 is corrupt. It is the lower giver for
//! each pair of honest parties.
use attacks_stateless::committee::{Committee, reply};
use attacks_stateless::steps::*;
use attacks_stateless::{report, roomy};
use mldsa::ring::add;
use nunatak_stateless::keygen::ending;
use nunatak_stateless::keygen::key::{self, VALUES};
use nunatak_stateless::keygen::seeds::{self, Part};
use nunatak_stateless::keygen::wire::{Given, Reply, Request};

/// The set or hash that party 0 sends in the place of a true one: its first n tags have one false value each, and the
/// MAC and the hash are those of the false set.
fn false_set(c: &mut Committee, a: &PartA, true_one: &Given, n: usize) -> Given {
    let me = c.insider();
    let Ok(Reply::Marks { last: Some((list, replies, _)), .. }) = c.ask(0, &Request::Marks) else {
        panic!("no end")
    };
    let (first, (p, w)) = (kd0(c, &list), (true_one.to, true_one.about));
    let kd = ending(&c.pi, &seeds::list_digest(&c.pi, &list), &replies).expect("four replies").0;
    let held = seeds::set_seeds(&first, &list, 0, &me.bytes(&list, &a.items(0), &[]));
    let f = key::factors(&replies[2][..VALUES]).expect("factors");
    let pieces = key::pieces(&held, 0, &key::first_view(&first, 0), &replies[0], &f);
    let mut tags = key::make_key_tags(&key::signing_key(&held[p], &kd, b"signing-seed"), &kd, w, &pieces[w]);
    tags[..n].iter_mut().for_each(|tag| tag[0] = add(tag[0], 1));
    let (header, item) = a.item(p, 0);
    let mut parts = [None; 4];
    parts[p] = Some(Part {
        draw: 0,
        p: me.open(&header, &item).expect("its item")[64..].try_into().expect("a part"),
    });
    let pair = seeds::pair_keys(&first, 0, &me.sigma, &parts)[p].expect("a pair key");
    key::give_one(&key::signing_key(&pair, &kd, b"signing-pair"), &kd, 0, p, w, true_one.full, &tags)
}

/// Key generation under an honest coordinator, beside n false tags in each set of party 0. Parties 1, 2 and 3 then
/// sign messages. One false tag counts only if the challenge of an attempt that shows its polynomial covers it.
fn signing_after(n: usize, messages: u8) -> String {
    let mut c = Committee::new("a giver that lies", Some(0), false);
    let a = PartA::of(&mut c);
    let me = c.insider();
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| {
        let answer = c.carry(p, m);
        match reply(&answer).filter(|_| p == 0) {
            Some(Reply::Final { sig, given }) => me
                .says(m, Reply::Final { sig, given: given.iter().map(|g| false_set(c, &a, g, n)).collect() }),
            Some(Reply::Given(g)) => me.says(m, Reply::Given(false_set(c, &a, &g, n))),
            _ => answer,
        }
    };
    c.first(0).settle(&mut c, &mut net, 0);
    let pairs = [(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)];
    let differ = |&&(p, w): &&(usize, usize)| {
        let keys = c.judge_keys(p).expect("keys");
        keys.key_tags[w][0] != keys.key_tags[w][6 - p - w]
    };
    let fails = |m: &u8| c.sign([1, 2, 3], &[b'm', *m]).is_none();
    let failed: usize = std::thread::scope(|scope| {
        let share = |k| scope.spawn(move || roomy(|| (k..messages).step_by(4).filter(fails).count()));
        [0, 1, 2, 3].map(share).map(|thread| thread.join().expect("a count")).iter().sum()
    });
    let stored = pairs.iter().filter(differ).count();
    format!("false sets stored {stored} of 6, messages that fail {failed} of {messages}")
}

#[test]
fn false_key_tags() {
    roomy(|| {
        let none =
            |sets, messages| format!("false sets stored {sets} of 6, messages that fail 0 of {messages}");
        report("no lie", &signing_after(0, 8), &none(0, 8));
        report("one false value in each set", &signing_after(1, 40), &none(6, 40));
        report("one false value in each tag", &signing_after(2816, 8), &none(6, 8));
    })
}
