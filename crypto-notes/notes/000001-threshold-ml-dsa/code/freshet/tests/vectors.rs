//! Values that an independent implementation can form from a table and the holdings.
mod common;
mod support;
use common::lie::*;
use common::*;
use freshet::notarization::statement;
use freshet::{card, label};
use harness::Vectors;
use harness::seed::Seeds;

const HEAD: &str = "Freshet, one view over the ideal dealer. At four parties the table, the holdings and the votes are written out.
Then parties 1 to f send false rows and shares, and the same certificates form.
A name that ends in digest holds the first 32 bytes of SHAKE256 on the value.";

#[test]
fn vectors() {
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/views.txt"), HEAD);
    let m = message(FIRST + 1, b"a block");
    v.bytes("message", &m);
    for n in [4, 10, 25, 100] {
        let c = committee(n, Seeds::Fixed("vectors"));
        let (mut s, all, f) = (session(&c, 2, 1), c.all(), c.setting.f);
        v.text("parties", &n.to_string());
        let dig = label::digest(&s.table.tab, &m);
        let mut first = first_votes(&mut s, &m, &all);
        let (notarization, _) = gather_first(&c, &s.table.tab, &m, &first).1.unwrap();
        let opened = open(&c, &m, &notarization);
        let mut second = second_votes(&mut s, &m, &opened, &all);
        let made = gather_second(&s.table, &m, &opened, &second, 0).1.unwrap();
        assert_final(&s, &m, &made.bytes);
        if n == 4 {
            v.bytes("table", s.table.bytes());
            for i in 0..n {
                v.bytes("holding", s.holdings[i].bytes());
                v.bytes(
                    "check",
                    &freshet::stored::seal_bytes(s.holdings[i].bytes())[s.holdings[i].bytes().len()..],
                );
                v.bytes("notarize vote without its signature", &first[i].1);
                v.bytes("finalize vote", &second[i].1);
            }
            let body = statement(&s.table.tab, &first[0].1[..32], &m);
            v.bytes("string that party 1 signs", &c.members.message(1, &body));
            v.digest("vouch digest", &card::statement(&c.members, &s.table.tab, &s.table.terms));
            v.bytes("finalization", &made.bytes);
        }
        v.bytes("tab", &s.table.tab);
        v.bytes("dig", &dig);
        v.bytes("multipliers", &encoded(&label::multipliers(&dig)));
        v.digest("holdings digest", &s.holdings.iter().flat_map(|h| h.bytes().to_vec()).collect::<Vec<_>>());
        v.digest("votes digest", &first.iter().chain(&second).flat_map(|x| x.1.clone()).collect::<Vec<_>>());
        v.bytes("head of the notarization", &notarization[..c.setting.claim_len()]);
        v.bytes("mu", &opened.challenge(&s.table).unwrap().mu);
        v.digest("card digest", &c.card(&s.table));
        v.digest("finalization digest", &made.bytes);
        false_rows(&c.setting, &dig, 0, &mut first, &all[..f], &all[f..2 * f]);
        false_rows(&c.setting, &dig, 1, &mut second, &all[..f], &all[f..2 * f]);
        false_shares(&c.setting, &mut second, &all[..f], &all[f..f + c.setting.degree]);
        let (again, _) = gather_first(&c, &s.table.tab, &m, &first).1.unwrap();
        assert_eq!(again[..c.setting.claim_len()], notarization[..c.setting.claim_len()]);
        assert_eq!(gather_second(&s.table, &m, &opened, &second, 0).1.unwrap().bytes, made.bytes);
    }
    v.finish();
}

const PREPARED: &str = "Freshet, the preparation with the seeds, the order and the framing of tests/support.
The transcript is the digest of all messages. With the last f parties absent, fewer views have a nonce.";

#[test]
fn preparation() {
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/prepare.txt"), PREPARED);
    for (n, absent) in [(4, 0), (7, 0), (10, 3), (16, 0)] {
        let c = committee(n, Seeds::Fixed("vectors"));
        let mut meter = harness::Meter::new(n).with_transcript();
        let all = support::Run::new(&c, support::shape(6, 4, 2, 1));
        let run = support::Run { present: (1..=n - absent).collect(), ..all };
        let made = support::prepare(&mut meter, &c, &run).unwrap();
        v.text("parties", &format!("{n}, absent {absent}"));
        v.bytes("transcript", &meter.transcript());
        v.bytes("tab", &made.table.tab);
        v.digest(
            "holdings digest",
            &made.holdings.iter().flatten().flat_map(|h| h.bytes().to_vec()).collect::<Vec<_>>(),
        );
        v.digest("card digest", &made.card);
    }
    v.finish();
}
