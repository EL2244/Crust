//! Limits of key generation and of approvals that hold under all rules, or once a lasting key serves a second use.
use attacks_pingo::keys::*;
use attacks_pingo::{expect, forges, say};
use mldsa::ring::{self, Poly};
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::ext::KEM;
use pingo::{Abort, key, keygen, params, wire};
use std::collections::BTreeSet;

const FORMS: [Option<Form>; 2] = [None, Some(Form::Late)];

fn setting(row: (usize, usize, usize), form: Option<Form>) -> (Setting, Vec<Bytes>) {
    let hosts = hosts("limits", row.1);
    (Setting::new(params::row(row.0, row.1, row.2).unwrap(), form, &hosts), hosts)
}

/// Party 0 is corrupt at 5 of 7, and adds the image of a vector to its contribution. Then a set of five honest parties
/// signs, alone or beside a coordinator that adds c times the first part of this vector to one response.
#[test]
fn a_spoiled_key_and_a_veto() {
    let uniform = |l| mldsa::sample::expand_a_entry(&[1; 32], l, 0);
    let (short, long) = (own_key("veto"), (0..11).map(uniform).collect());
    let shifts = [("no", vec![[0; 256]; 11]), ("a long", long), ("a short", short)];
    let all: Vec<_> = FORMS.iter().flat_map(|form| shifts.iter().map(move |x| (*form, x.0, &x.1))).collect();
    cases(&all, |&(form, what, shift)| {
        let ((s, hosts), set) = (setting((5, 7, 3), form), [1, 2, 3, 4, 5]);
        let mut c = Cheater::new(&s, 0, &hosts[0], &[0; 64]);
        c.gives = Gives::Shifted(shift.clone());
        let others = hosts[1..].iter().map(|h| Seat::Honest(*h, [0; 64]));
        let t =
            run(&s, [Seat::Corrupt(Box::new(c))].into_iter().chain(others).collect(), &mut |_, _, _| true);
        let g = t.certified(&s, 1).unwrap();
        let help = |c: &Poly, active: &[usize], replies: &mut [Vec<u8>]| {
            let reply = &mut replies[active[0]];
            let mut z = wire::unpack(&reply[96..], 23, 1280).unwrap();
            let part = shift[..5].iter().flat_map(|v| ring::multiply(c, v));
            z.iter_mut().zip(part).for_each(|(x, y)| *x = ring::add(*x, y));
            reply.truncate(96);
            wire::pack(&z, 23, reply);
        };
        let stores = t.load(&s, &set);
        let (alone, helped) = (signs(&stores, &g, &set, &|_, _, _| {}), signs(&stores, &g, &set, &help));
        let all = forges(&g.public.pk, &s.key(t.record(1), &t.seeds(&s, &[1, 2, 3, 4, 5, 6])));
        let (name, one, two, six) = (s.name(), told(alone), told(helped), yes(all));
        let line = format!(
            "{name}, {what} shift: certified; signatures alone {one}, with help {two}; six honest stores give the key {six}"
        );
        let as_wanted = |x: Result<usize, Stop>, some| x.is_ok_and(|count| (count > 0) == some);
        (line, as_wanted(alone, what == "no") && as_wanted(helped, what != "a long") && all == (what == "no"))
    });
}

/// Parties 0 and 1 are corrupt at 5 of 5. A second protocol at party 3 shows the shared key of one ciphertext, under
/// the ML-KEM key of key generation or under a key of its own. It is handed the ciphertext of the parcel from party 2.
#[test]
fn a_second_use_of_the_kem_key_opens_a_box() {
    let (s, hosts) = setting((5, 5, 3), Some(Form::Late));
    let t = faithful(&s, &hosts, &[0, 1], &|_| [0; 64]);
    for (what, key) in [("the same key", hosts[3]), ("a key of its own", [9; 64])] {
        let shown = decaps(&key, &s.parcel(&t.replies[0][3], 2, 3)[..KEM]);
        let opened = s.unseal(&t.replies[0][3], 2, 3, &shown).unwrap_or_default();
        let held = t.seeds(&s, &[0, 1]).into_iter().chain(opened).collect();
        let forged = forges(&t.certified(&s, 2).unwrap().public.pk, &s.key(t.record(0), &held));
        say!("a shared key shown under {what}: a forgery {}", yes(forged));
        expect(forged == (key == hosts[3]));
    }
}

/// No run takes place. Each identity key signs one string on request, in the context of certificates or in another
/// one. The adversary asks for the kid of a record that holds its own key.
#[test]
fn identity_keys_that_sign_on_request_certify_any_key() {
    let ((s, hosts), own) = (setting((5, 5, 3), Some(Form::Late)), own_key("planted"));
    let t = keygen::image_of(&[1; 32], &own);
    let record = key::record([&s.did, &[0; 64], &[0; 64], &[0; 64]], &[1; 32], &[0; 2816], &t);
    for ctx in ["pingo/certify", "other/use"] {
        let sign = |i: usize| certify(&hosts[i], ctx.as_bytes(), &key::kid(&record), i);
        let taken = s.verify(&key::kid(&record), &record, &(0..5).flat_map(sign).collect::<Vec<u8>>());
        let forged = taken.map(|g| forges(&g.public.pk, &first(&own)));
        say!(
            "signatures on request under {ctx}: a verifier that is given this kid takes a forgery: {}",
            yes(forged == Ok(true))
        );
        expect(forged == if ctx == "pingo/certify" { Ok(true) } else { Err(Abort::Test) });
    }
}

/// Each application approves one message once. The host keeps the approval for all 24 blocks, or spends it on the
/// first one and then holds none for this key, for which an approval under another kid stands. The coordinator looks
/// for a signature whose hash has three zero bits at fixed places.
#[test]
fn one_approval_serves_many_blocks() {
    cases(&both(&FORMS), |&(form, kept)| {
        let ((s, hosts), set) = (setting((5, 5, 3), form), [0, 1, 2, 3, 4]);
        let t = faithful(&s, &hosts, &[], &|_| [0; 64]);
        let (g, layout) = (t.certified(&s, 0).unwrap(), Layout { blocks: 24, attempts: 8 });
        let approve =
            |p, b| approval([&s.did, if kept || b == 0 { &g.kid } else { &[0; 64] }], &set, p, b"m");
        let mut all = Vec::new();
        let end = sign(&t.load(&s, &set), &set, layout, &approve, &|_, _, _| {}, &mut all);
        let valid: BTreeSet<_> =
            all.iter().filter(|x| harness::stock::verifies(&g.public.pk, b"", b"m", x)).collect();
        let (count, picked) =
            (valid.len(), valid.iter().filter(|x| hash("seed", &[x]).digest32()[0] & 7 == 0).count());
        let line = format!(
            "{}, the approval is kept: {}; distinct signatures {count}, of which {picked} suit",
            s.name(),
            yes(kept)
        );
        let ended = end == if kept { Ok(()) } else { Err(Stop("Reveal", Abort::Refused)) };
        (line, ended && if kept { count > 1 && picked > 0 } else { count == 1 })
    });
}
