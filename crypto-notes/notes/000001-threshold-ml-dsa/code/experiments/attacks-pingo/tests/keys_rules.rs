//! Moves against the rules on lists, approvals and descriptions. Each file variants/keys-*.toml drops one rule of the
//! crate and plays one move again.
use attacks_pingo::keys::*;
use attacks_pingo::{expect, forges, say};
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::session::Approval;
use pingo::{Abort, key, keygen, params};

const FORMS: [Option<Form>; 2] = [None, Some(Form::Late)];
const ALL: [usize; 5] = [0, 1, 2, 3, 4];
/// The byte of a message of round 3 whose bit 1 is the top bit of the first value of the fraction. A flip adds 512
/// modulo 1,024 under any pad.
const TOP: usize = 64 + 1;

fn setting(form: Option<Form>) -> Setting {
    Setting::new(params::row(5, 5, 3).unwrap(), form, &hosts("rules", 5))
}

/// Five honest parties at 5 of 5, and a coordinator that lies.
fn lied(s: &Setting, lie: Lie) -> Tape {
    run(s, hosts("rules", 5).iter().map(|h| Seat::Honest(*h, [1; 64])).collect(), lie)
}

/// How a run ended: at a refusal, with no certificate, or with what a certified key does.
fn end(s: &Setting, t: &Tape, own: &[mldsa::Poly]) -> String {
    if let Some((round, party, why)) = t.end {
        return format!("party {party} refuses the reply to round {round} ({why:?})");
    }
    let Some(g) = t.certified(s, 0) else {
        let kids: std::collections::BTreeSet<_> = ALL.iter().map(|&i| t.kid(i)).collect();
        let none = ALL.iter().all(|&i| t.certified(s, i).is_none());
        return format!("all sign, on {} records; a certificate that verifies: {}", kids.len(), yes(!none));
    };
    let (all, signed) =
        (s.key(t.record(0), &t.seeds(s, &ALL)), signs(&t.load(s, &ALL), &g, &ALL, &|_, _, _| {}));
    let (planted, kept) = (forges(&g.public.pk, &first(own)), forges(&g.public.pk, &all));
    let (planted, kept, signed) = (yes(planted), yes(kept), told(signed));
    format!(
        "certified; the coordinator forges: {planted}; all stores give the key: {kept}; signatures: {signed}"
    )
}

/// What the lines below read for a run with no lie.
#[test]
fn a_true_run() {
    let s = setting(None);
    let line = end(&s, &lied(&s, &mut |_, _, _| true), &own_key("planted"));
    say!("{}, no lie: {line}", s.name());
    expect(line.ends_with("forges: no; all stores give the key: yes; signatures: 7"));
}

/// (G6). Nobody is corrupt. The coordinator lists commitments and padded values of its own at all places, which sum to
/// the image of its own key, and then the strings that open them.
#[test]
fn a_list_of_its_own() {
    for form in FORMS {
        let (own, s) = (own_key("planted"), setting(form));
        let t = lied(&s, &mut |at, t, replies| {
            if at == At::Reply(3) {
                let sid = s.sid(&t.replies[0][0]);
                let goal = keygen::image_of(&s.toss(&sid, &t.replies[1][0]).0, &own).concat();
                let part = |j| join(&[0; 2816], if j == 0 { &goal } else { &[0; 1536] });
                replies.fill(ALL.iter().flat_map(|&j| entry(&sid, j, &[9; 64], &part(j))).collect());
            } else if at == At::Reply(4) {
                replies.iter_mut().for_each(|r| r[..320].fill(9));
            }
            true
        });
        say!("{}, a list of the coordinator's own: {}", s.name(), end(&s, &t, &own));
        expect(t.end == Some((3, 0, Abort::Refused)));
    }
}

/// (G7) at the own place. The list of round 3 is true, and each party gets another string at its own place, under which
/// its padded value reads as an image. The pad is a hash of the string, so the coordinator cannot choose what it opens,
/// and the move gains nothing when the test is dropped.
#[test]
fn another_string_at_the_own_place() {
    for form in FORMS {
        let s = setting(form);
        let t = lied(&s, &mut |at, t, replies| {
            for (i, reply) in replies.iter_mut().enumerate().filter(|_| at == At::Reply(4)) {
                let opens =
                    |x: &u8| entry(&s.sid(&t.replies[0][0]), i, &[*x; 64], &t.sent[2][i][64..]).split_off(64);
                let x = (0..=255).find(|x| key::image(&opens(x)[key::FRACTION..]).is_ok()).unwrap();
                reply[64 * i..64 * i + 64].fill(x);
            }
            true
        });
        say!("{}, another string at the own place: {}", s.name(), end(&s, &t, &own_key("planted")));
        expect(t.end == Some((4, 0, Abort::Test)));
    }
}

/// (G6) on the padded value. The coordinator shifts that of party 2 in all lists.
#[test]
fn the_own_value_shifted() {
    for form in FORMS {
        let s = setting(form);
        let t = lied(&s, &mut |at, _, sent| {
            if at == At::Sent(3) {
                sent[2][TOP] ^= 2;
            }
            true
        });
        say!("{}, the padded value of party 2 shifted: {}", s.name(), end(&s, &t, &own_key("planted")));
        expect(t.end == Some((3, 2, Abort::Refused)));
    }
}

/// The padded values in lst. The coordinator shifts, in the list of each party, the value of its neighbour.
#[test]
fn a_neighbour_shifted() {
    let s = setting(None);
    let t = lied(&s, &mut |at, _, replies| {
        let shift = |(i, list): (usize, &mut Vec<u8>)| list[(i + 1) % 5 * ENTRY + TOP] ^= 2;
        replies.iter_mut().enumerate().filter(|_| at == At::Reply(3)).for_each(shift);
        true
    });
    say!("{}, the value of a neighbour shifted in each list: {}", s.name(), end(&s, &t, &own_key("planted")));
    expect(t.end.is_none() && t.certified(&s, 0).is_none());
}

/// The signatures under the key of a run that verify, on these approvals.
fn signatures(s: &Setting, t: &Tape, approve: &dyn Fn(usize, usize) -> Approval) -> Result<usize, Stop> {
    let (layout, mut all) = (Layout { blocks: 8, attempts: 4 }, Vec::new());
    sign(&t.load(s, &ALL), &ALL, layout, approve, &|_, _, _| {}, &mut all)?;
    let pk = &t.certified(s, 0).unwrap().public.pk;
    Ok(all.iter().filter(|x| harness::stock::verifies(pk, b"", b"m", x)).count())
}

/// (C14) on kid. The machine of party 4 serves the keys of two runs on one description. Its application approves a
/// message under the second one, and this approval is handed to its pool of the first.
#[test]
fn an_approval_for_another_key() {
    for form in FORMS {
        let s = setting(form);
        let [one, two] = [1, 2].map(|fresh| faithful(&s, &hosts("rules", 5), &[], &|_| [fresh; 64]));
        let approve = |p, _| approval([&s.did, &if p == 4 { two.kid(4) } else { one.kid(p) }], &ALL, p, b"m");
        let good = signatures(&s, &one, &approve);
        say!("{}, signatures under the first key on four approvals for it: {}", s.name(), told(good));
        expect(good == Err(Stop("Reveal", Abort::Refused)));
    }
}

/// (C14) on did. Each machine also stands at its place in a list with strangers, whose group names the kid of the first
/// list's key. Each application approves a message for this other list.
#[test]
fn an_approval_for_another_list() {
    for form in FORMS {
        let (s, own) = (setting(form), hosts("rules", 5));
        let other = |p: usize| {
            let mut list = hosts("strangers", 5);
            list[p] = own[p];
            Setting::new(s.row, form, &list).did
        };
        let (one, dids) = (faithful(&s, &own, &[], &|_| [1; 64]), ALL.map(other));
        let good = signatures(&s, &one, &|p, _| approval([&dids[p], &one.kid(p)], &ALL, p, b"m"));
        say!(
            "{}, signatures under the key of the first list with no approval for it: {}",
            s.name(),
            told(good)
        );
        expect(good == Err(Stop("Reveal", Abort::Refused)));
    }
}

/// The lengths of keys in a description, at 5 of 7. Party 0 enrols two keys in one entry and party 2 an empty one, so
/// the honest party 1 of the roster stands at place 2. The honest parties 3, 4 and 5 approve a set that names party 1.
#[test]
fn a_double_key_beside_an_empty_one() {
    let (roster, extra, set) = (hosts("roster", 7), hosts("extra", 1)[0], [0, 1, 3, 4, 5]);
    let mut keys: Vec<_> = roster.iter().map(keygen::enrol).collect();
    keys[0].extend(keygen::enrol(&extra));
    keys[2].clear();
    let out = Setting::of(params::row(5, 7, 3).unwrap(), None, &keys).map(|s| {
        let seated = [&roster[..1], &[extra], &roster[1..2], &roster[3..]].concat();
        let t = faithful(&s, &seated, &[0, 1], &|_| [1; 64]);
        let asked = set.iter().any(|&p| seated[p] == roster[1]);
        (asked, signs(&t.load(&s, &set), &t.certified(&s, 2).unwrap(), &set, &|_, _, _| {}))
    });
    match out {
        Err(why) => say!("the description is refused ({why:?})"),
        Ok((asked, signed)) => {
            say!(
                "the set 0, 1, 3, 4, 5: the machine of party 1 takes part: {}; signatures: {}",
                yes(asked),
                told(signed)
            )
        }
    }
    expect(out == Err(Abort::Malformed));
}
