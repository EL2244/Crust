//! The binding of a run of key generation, on links that sign each reply of round 1. V is the honest party that the
//! attacker aims at, L the other honest party and C the corrupt one, which also runs the network. An own seed of L
//! from an earlier run may have leaked, so the attacker can start a puppet from L's old seed and clock, but it cannot
//! sign for L. All tests but three run under all six numberings of V, L and C, in a generation and an import.
#[path = "common/links.rs"]
mod links;

use harness::seed::Seeds;
use links::{Form, Links};
use mldsa::Set;
use nunatak::keygen::{self, Bound, HEAD, Job, Keygen, Listed, Share};
use nunatak::{Abort, Roles, hash};

const SEEDS: Seeds = Seeds::Fixed("binding");

/// One setting: the job, the numbers of V, L and C, the links, and the bytes of an import.
struct Case {
    job: Job,
    v: usize,
    l: usize,
    c: usize,
    links: Links,
    dealt: Vec<Vec<u8>>,
}

/// What the network and a snapshot keep of an honest run.
struct Run {
    /// The messages of round 0.
    hello: [Vec<u8>; 3],
    /// The replies of round 1, each with its signature.
    signed: [Vec<u8>; 3],
    /// Copies of the parties after round 0 and after round 1.
    after0: Vec<Listed>,
    after1: Vec<Bound>,
    shares: Vec<Share>,
}

fn cases() -> Vec<Case> {
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(Set::MlDsa65, &SEEDS.get("key", 0, 0), &mut pk, &mut sk));
    let dealt = keygen::split(&sk, &SEEDS.get("split", 0, 0), &[vec![1], vec![2], vec![3]]).unwrap();
    let links = Links::signed(SEEDS);
    let mut all = Vec::new();
    for job in [Job::Generate(Roles::new(2, 0, 1).unwrap()), Job::Import] {
        for (v, l, c) in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] {
            let dealt = dealt.iter().map(|d| d.to_vec()).collect();
            all.push(Case { job, v, l, c, links: links.clone(), dealt });
        }
    }
    all
}

/// The input of round 1 for a party: the round's number, then the others' messages of round 0.
fn heard(to: usize, hello: &[Vec<u8>; 3]) -> Vec<u8> {
    keygen::relay(Job::Import, 0, hello).unwrap().remove(to)
}

/// The input of round 2 for a party's caller: the others' replies of round 1 with their signatures.
fn delivered(to: usize, signed: &[Vec<u8>; 3]) -> Vec<u8> {
    links::relay(Job::Import, 1, signed).unwrap().remove(to)
}

/// Three messages, by the number of their senders.
fn by_number(parts: [(usize, &Vec<u8>); 3]) -> [Vec<u8>; 3] {
    let mut out: [Vec<u8>; 3] = Default::default();
    for (i, part) in parts {
        out[i] = part.clone();
    }
    out
}

impl Case {
    /// Party i after round 0 on a list, from its fresh seed of this number at this clock, and its message.
    fn start_on(&self, keys: &[Vec<u8>; 3], i: usize, fresh: u64, clock: u64) -> (Listed, Vec<u8>) {
        let (seed, identity) = (SEEDS.get("fresh", i, fresh), SEEDS.get("identity", i, 0));
        let state = match self.job {
            Job::Generate(roles) => Listed::new(i, roles, keys, &seed, &identity, clock).unwrap(),
            Job::Import => Listed::import(i, &self.dealt[i], keys, &seed, &identity, clock).unwrap(),
        };
        state.round(&[]).unwrap()
    }

    /// The same on the true list.
    fn start(&self, i: usize, fresh: u64, clock: u64) -> (Listed, Vec<u8>) {
        self.start_on(&self.links.keys, i, fresh, clock)
    }

    /// Round 1 of party i on three messages of round 0, of which it takes the two others.
    fn bind(&self, i: usize, state: Listed, hello: &[Vec<u8>; 3]) -> (Bound, Vec<u8>) {
        self.links.bind(i, state, &heard(i, hello)).unwrap()
    }

    /// Round 2 of party i through its caller.
    fn checked(&self, i: usize, state: Bound, signed: &[Vec<u8>; 3]) -> Result<(Keygen, Vec<u8>), Abort> {
        self.links.checked(self.job, i, state, &delivered(i, signed))
    }

    /// A reply of round 1 without its signature.
    fn bare<'a>(&self, signed: &'a [u8]) -> &'a [u8] {
        &signed[..signed.len() - self.links.token_len()]
    }

    /// The reply of party i with the digest of another reply in its head, signed under the key of i in a list.
    fn anew(&self, list: &Links, i: usize, reply: &[u8], other: &[u8]) -> Vec<u8> {
        let bare = [&reply[..HEAD - 64], &other[HEAD - 64..HEAD], &self.bare(reply)[HEAD..]].concat();
        [&bare[..], &list.token(i, &bare)].concat()
    }

    /// Round 2 of party i with no check of any signature, as the attacker runs its own parties.
    fn unchecked(&self, i: usize, state: Bound, signed: &[Vec<u8>; 3]) -> Result<(Keygen, Vec<u8>), Abort> {
        let others: Vec<&[u8]> = (0..3).filter(|&j| j != i).map(|j| self.bare(&signed[j])).collect();
        state.checked(others[0], others[1])
    }

    /// The rounds from 3 on and the last delivery, from the three parties after round 2.
    fn rest(&self, after2: Vec<(Keygen, Vec<u8>)>) -> Result<Vec<Share>, Abort> {
        let last = if self.job == Job::Import { 4 } else { 9 };
        let (mut states, mut replies): (Vec<Keygen>, Vec<Vec<u8>>) = after2.into_iter().unzip();
        for step in 3..last {
            let inputs = keygen::relay(self.job, step - 1, &replies)?;
            let moves: Result<Vec<_>, Abort> =
                states.into_iter().zip(&inputs).map(|(s, input)| s.round(input)).collect();
            (states, replies) = moves?.into_iter().unzip();
        }
        let inputs = keygen::relay(self.job, last - 1, &replies)?;
        states.into_iter().zip(&inputs).map(|(s, input)| s.finish(input)).collect()
    }

    /// An honest run in which each party takes its fresh seed of this number at this clock.
    fn honest(&self, fresh: u64, clock: u64) -> Run {
        let (states, hello): (Vec<Listed>, Vec<Vec<u8>>) =
            (0..3).map(|i| self.start(i, fresh, clock)).unzip();
        let hello: [Vec<u8>; 3] = hello.try_into().unwrap();
        let after0 = states.iter().map(Listed::copied).collect();
        let (states, signed): (Vec<Bound>, Vec<Vec<u8>>) =
            states.into_iter().enumerate().map(|(i, s)| self.bind(i, s, &hello)).unzip();
        let signed: [Vec<u8>; 3] = signed.try_into().unwrap();
        let after1 = states.iter().map(Bound::copied).collect();
        let after2 = states.into_iter().enumerate().map(|(i, s)| self.checked(i, s, &signed).unwrap());
        let shares = self.rest(after2.collect()).unwrap();
        Run { hello, signed, after0, after1, shares }
    }

    fn name(&self) -> String {
        format!("{:?}, V = {}, L = {}, C = {}", self.job, self.v, self.l, self.c)
    }
}

/// The network shows V the message of round 0 and the signed reply of round 1 that L sent in an earlier run, beside
/// an old or a new message of C, which signs V's own view. The signature holds, but the head names the old run
/// (Order), also where V's seed or V's clock repeats. The twin takes L's new messages, and the run ends in shares.
#[test]
fn an_old_broadcast_with_its_old_signature_is_refused() {
    for case in cases() {
        let (v, l, c) = (case.v, case.l, case.c);
        let old = case.honest(1, 1);
        for (fresh, clock, theirs) in [(2, 2, 1), (2, 2, 2), (1, 2, 1), (2, 1, 1)] {
            let play = |replay: bool| {
                let ((sv, hv), (sl, hl)) = (case.start(v, fresh, clock), case.start(l, 2, 2));
                let (sc, hc) = case.start(c, theirs, theirs);
                let hello = by_number([(v, &hv), (l, if replay { &old.hello[l] } else { &hl }), (c, &hc)]);
                let ((bv, rv), (bc, rc)) = (case.bind(v, sv, &hello), case.bind(c, sc, &hello));
                let (bl, rl) = case.bind(l, sl, &hello);
                let signed = by_number([(v, &rv), (l, if replay { &old.signed[l] } else { &rl }), (c, &rc)]);
                (case.checked(v, bv, &signed), case.checked(l, bl, &signed), case.checked(c, bc, &signed))
            };
            let (at_v, at_l, at_c) = play(false);
            let mut after2 = vec![(v, at_v.unwrap()), (l, at_l.unwrap()), (c, at_c.unwrap())];
            after2.sort_by_key(|x| x.0);
            assert!(
                case.rest(after2.into_iter().map(|x| x.1).collect()).is_ok(),
                "the twin: {}",
                case.name()
            );
            assert_eq!(play(true).0.err(), Some(Abort::Order), "{}, {fresh}, {clock}", case.name());
        }
    }
}

/// The network shows V the old message of L, and lets a live L sign. L hashes the message that it sent in this run,
/// so V refuses its reply (Order), and L refuses V's. Round 1 has no place for a party's own message: an input with
/// all three is Malformed. The twin shows V the new message.
#[test]
fn a_live_party_signs_its_own_new_broadcast_alone() {
    for case in cases() {
        let (v, l, c) = (case.v, case.l, case.c);
        let old = case.honest(1, 1);
        let play = |replay: bool| {
            let ((sv, hv), (sl, hl), (sc, hc)) =
                (case.start(v, 2, 2), case.start(l, 2, 2), case.start(c, 2, 2));
            let shown = by_number([(v, &hv), (l, if replay { &old.hello[l] } else { &hl }), (c, &hc)]);
            let sent = by_number([(v, &hv), (l, &hl), (c, &hc)]);
            let ((bv, rv), (bl, rl)) = (case.bind(v, sv, &shown), case.bind(l, sl, &shown));
            let (to_v, to_l) = (case.bind(c, sc.copied(), &shown).1, case.bind(c, sc, &sent).1);
            let at_v = case.checked(v, bv, &by_number([(v, &rv), (l, &rl), (c, &to_v)])).err();
            let at_l = case.checked(l, bl, &by_number([(v, &rv), (l, &rl), (c, &to_l)])).err();
            (at_v, at_l)
        };
        assert_eq!(play(false), (None, None), "the twin passes: {}", case.name());
        assert_eq!(play(true), (Some(Abort::Order), Some(Abort::Order)), "{}", case.name());
        let all = [&[1u8][..], &old.hello[0], &old.hello[1], &old.hello[2]].concat();
        let refused = case.links.bind(l, case.start(l, 2, 2).0, &all).err();
        assert_eq!(refused, Some(Abort::Malformed), "{}", case.name());
    }
}

/// A changed byte in a message of round 0, which no signature covers, stops its receiver and its sender in round 2
/// (Order): in the fresh string, and in the last encapsulation key where there is one. The twin changes nothing.
#[test]
fn a_changed_message_of_round_zero_stops_both_ends_in_round_two() {
    for case in cases() {
        let (v, l, c) = (case.v, case.l, case.c);
        let play = |at: Option<usize>| {
            let ((sv, hv), (sl, hl), (sc, hc)) =
                (case.start(v, 1, 1), case.start(l, 1, 1), case.start(c, 1, 1));
            let sent = by_number([(v, &hv), (l, &hl), (c, &hc)]);
            let mut shown = sent.clone();
            if let Some(at) = at {
                shown[l][at] ^= 1;
            }
            let ((bv, rv), (bl, rl)) = (case.bind(v, sv, &shown), case.bind(l, sl, &sent));
            let (to_v, to_l) = (case.bind(c, sc.copied(), &shown).1, case.bind(c, sc, &sent).1);
            let at_v = case.checked(v, bv, &by_number([(v, &rv), (l, &rl), (c, &to_v)])).err();
            let at_l = case.checked(l, bl, &by_number([(v, &rv), (l, &rl), (c, &to_l)])).err();
            (at_v, at_l)
        };
        assert_eq!(play(None), (None, None), "the twin passes: {}", case.name());
        for at in [0, keygen::outbound(case.job, 0, l) - 1] {
            assert_eq!(
                play(Some(at)),
                (Some(Abort::Order), Some(Abort::Order)),
                "{}, byte {at}",
                case.name()
            );
        }
    }
}

/// L is told that a stranger holds V's number, and the stranger signs V's messages toward L as its own. L's digest
/// reads the stranger's key, so V refuses L's reply (Order). In the twin both lists are the same.
#[test]
fn a_digest_over_other_identity_keys_is_refused() {
    let stranger = Links::signed(Seeds::Fixed("binding/stranger"));
    for case in cases() {
        let (v, l, c) = (case.v, case.l, case.c);
        let play = |other: bool| {
            let mut told = case.links.clone();
            if other {
                told.keys[v] = stranger.keys[v].clone();
                told.secrets[v] = stranger.secrets[v].clone();
            }
            let ((sv, hv), (sl, hl), (sc, hc)) =
                (case.start(v, 1, 1), case.start_on(&told.keys, l, 1, 1), case.start(c, 1, 1));
            let hello = by_number([(v, &hv), (l, &hl), (c, &hc)]);
            let ((bv, rv), (_, rc)) = (case.bind(v, sv, &hello), case.bind(c, sc, &hello));
            let (bl, rl) = told.bind(l, sl, &heard(l, &hello)).unwrap();
            // Toward L, the holders of V's and C's numbers in its list sign L's digest over the true ciphertexts.
            let (from_v, from_c) = (case.anew(&told, v, &rv, &rl), case.anew(&told, c, &rc, &rl));
            let to_l = by_number([(v, &from_v), (l, &rl), (c, &from_c)]);
            assert!(told.checked(case.job, l, bl, &delivered(l, &to_l)).is_ok(), "L takes its own view");
            case.checked(v, bv, &by_number([(v, &rv), (l, &rl), (c, &rc)])).err()
        };
        assert_eq!(play(false), None, "the twin passes: {}", case.name());
        assert_eq!(play(true), Some(Abort::Order), "{}", case.name());
    }
}

/// The limit of that test: if the lists of V and L each name a stranger in place of the other, the strangers sign each
/// one's own digest, and both end with one key, since sid reads no identity key.
#[test]
fn two_parties_that_each_name_only_corrupt_peers_can_end_with_one_key() {
    let stranger = Links::signed(Seeds::Fixed("binding/stranger"));
    for case in cases() {
        let mut lists = [case.links.clone(), case.links.clone(), case.links.clone()];
        for (at, other) in [(case.v, case.l), (case.l, case.v)] {
            lists[at].keys[other] = stranger.keys[other].clone();
            lists[at].secrets[other] = stranger.secrets[other].clone();
        }
        let start = |i: usize| case.start_on(&lists[i].keys, i, 1, 1);
        let (states, hello): (Vec<Listed>, Vec<Vec<u8>>) = (0..3).map(start).unzip();
        let hello: [Vec<u8>; 3] = hello.try_into().unwrap();
        let bind = |(i, s)| Links::bind(&lists[i], i, s, &heard(i, &hello)).unwrap();
        let (states, replies): (Vec<Bound>, Vec<Vec<u8>>) = states.into_iter().enumerate().map(bind).unzip();
        let mut after2 = Vec::new();
        for (i, state) in states.into_iter().enumerate() {
            let signed = [0, 1, 2].map(|j| case.anew(&lists[i], j, &replies[j], &replies[i]));
            after2.push(lists[i].checked(case.job, i, state, &delivered(i, &signed)).unwrap());
        }
        let shares = case.rest(after2).unwrap();
        assert_eq!(shares[case.v].keys()[case.c], shares[case.l].keys()[case.c], "{}", case.name());
    }
}

/// A clone of L starts on the seed and clock of a finished run, on a list with strangers in place of V and C. They
/// sign the recorded ciphertexts under its digest, and the network replays the later messages of the run. Its seed
/// reads the list, so it sends another message, names another session and refuses them (Mac). The twin is a clone on
/// the true list, which ends with the share of L. So does the control, whose seed read the true list and whose round 1
/// takes that of the strangers.
#[test]
fn a_clone_on_a_list_of_strangers_does_not_get_the_share() {
    let stranger = Links::signed(Seeds::Fixed("binding/stranger"));
    for case in cases() {
        let (l, last) = (case.l, if case.job == Job::Import { 4 } else { 9 });
        let old = case.honest(1, 1);
        let after2 = (0..3).map(|i| case.checked(i, old.after1[i].copied(), &old.signed).unwrap());
        let (mut states, mut replies): (Vec<Keygen>, Vec<Vec<u8>>) = after2.unzip();
        let mut later = Vec::new();
        for step in 3..=last {
            let inputs = keygen::relay(case.job, step - 1, &replies).unwrap();
            later.push(inputs[l].clone());
            if step < last {
                (states, replies) = states.drain(..).zip(&inputs).map(|(s, m)| s.round(m).unwrap()).unzip();
            }
        }
        let play = |strangers: bool, rule: bool| {
            let mut list = case.links.clone();
            for j in (0..3).filter(|&j| strangers && j != l) {
                (list.keys[j], list.secrets[j]) = (stranger.keys[j].clone(), stranger.secrets[j].clone());
            }
            let (clone, hello) = case.start_on(if rule { &list.keys } else { &case.links.keys }, l, 1, 1);
            assert_eq!(hello == old.hello[l], !(strangers && rule), "{}", case.name());
            let (bound, reply) = list.bind(l, clone.relisted(&list.keys), &heard(l, &old.hello))?;
            let signed = [0, 1, 2].map(|j| case.anew(&list, j, &old.signed[j], &reply));
            let mut state = list.checked(case.job, l, bound, &delivered(l, &signed))?.0;
            for input in &later[..later.len() - 1] {
                state = state.round(input)?.0;
            }
            state.finish(&later[later.len() - 1])
        };
        for share in [play(false, true).unwrap(), play(true, false).unwrap()] {
            assert!(
                share.keys() == old.shares[l].keys() && share.s1() == old.shares[l].s1(),
                "{}",
                case.name()
            );
        }
        assert_eq!(play(true, true).err(), Some(Abort::Mac), "{}", case.name());
    }
}

/// The own seed is that of the specification, and reads each of its fields: the first message changes with the order
/// and the ends of the keys, each key, the roles, the kind of run and the number. The twin is the same job again.
#[test]
fn the_own_seed_reads_the_list_the_roles_and_the_number() {
    let case = cases().pop().unwrap();
    let list = |keys: [&str; 3]| keys.map(|k| k.as_bytes().to_vec());
    let nonce = |i: usize, roles: Option<Roles>, keys: [&str; 3]| {
        let state = match roles {
            Some(roles) => Listed::new(i, roles, &list(keys), &[1; 32], &[2; 32], 7).unwrap(),
            None => Listed::import(i, &case.dealt[i], &list(keys), &[1; 32], &[2; 32], 7).unwrap(),
        };
        state.round(&[]).unwrap().1[..32].to_vec()
    };
    let (one, two) = (Roles::new(0, 1, 2), Roles::new(0, 2, 1));
    let mut data = [&b"nunatak/keygen-identity"[..], &[1; 32], &[1, 0]].concat();
    for key in list(["ab", "c", "d"]) {
        data.extend([&(key.len() as u64).to_le_bytes()[..], &key].concat());
    }
    let (own, mut key): ([u8; 32], _) = (hash::digest(&[2; 32], &data)[..32].try_into().unwrap(), [0; 32]);
    hash::stream(&own, &[0; 64], b"nunatak/keygen-hedge", 0).squeeze(&mut key);
    let first = nonce(0, one, ["ab", "c", "d"]);
    assert_eq!(first, hash::hedge(&own, 7, &key), "the form of the seed");
    let lists = [["ab", "d", "c"], ["a", "bc", "d"], ["ax", "c", "d"], ["ab", "x", "d"], ["ab", "c", "x"]];
    let mut all: Vec<Vec<u8>> = lists.into_iter().map(|keys| nonce(0, one, keys)).collect();
    all.extend(
        [(0, two), (0, None), (1, one), (1, None)].map(|(i, roles)| nonce(i, roles, ["ab", "c", "d"])),
    );
    all.push(first);
    assert!(Listed::new(3, one.unwrap(), &list(["ab", "c", "d"]), &[1; 32], &[2; 32], 7).is_none());
    let wide = Roles { dealer: usize::MAX, first: 1, second: 2 };
    assert!(
        Listed::new(0, wide, &list(["ab", "c", "d"]), &[1; 32], &[2; 32], 7).is_none(),
        "roles out of range"
    );
    for i in 0..all.len() {
        assert!(!all[..i].contains(&all[i]), "case {i}");
    }
}

/// The digest reads the order of the keys, the place where one ends, and the roles: a reply from a party whose caller
/// gave another list or other roles is refused (Order) in an unsigned generation. The twin gave the same.
#[test]
fn the_digest_reads_the_order_and_the_ends_of_the_keys_and_the_roles() {
    let list = |keys: [&str; 3]| Links {
        form: Form::Unsigned,
        keys: keys.map(|k| k.as_bytes().to_vec()),
        secrets: Default::default(),
    };
    let (one, two) = (Roles::new(0, 1, 2).unwrap(), Roles::new(0, 2, 1).unwrap());
    let play = |keys: [&str; 3], roles: Roles| {
        let start = |i: usize, r, on: &Links| {
            Listed::new(i, r, &on.keys, &[i as u8; 32], &[9; 32], 0).unwrap().round(&[]).unwrap()
        };
        let mine = list(["ab", "c", "d"]);
        let ((s0, h0), (s1, h1), (s2, h2)) =
            (start(0, one, &mine), start(1, roles, &list(keys)), start(2, one, &mine));
        let hello = [h0, h1, h2];
        let (b0, _) = mine.bind(0, s0, &heard(0, &hello)).unwrap();
        let (_, r1) = list(keys).bind(1, s1, &heard(1, &hello)).unwrap();
        let (_, r2) = mine.bind(2, s2, &heard(2, &hello)).unwrap();
        b0.checked(&r1, &r2).err()
    };
    assert_eq!(play(["ab", "c", "d"], one), None, "the twin passes");
    assert_eq!(play(["ab", "d", "c"], one), Some(Abort::Order), "another order");
    assert_eq!(play(["a", "bc", "d"], one), Some(Abort::Order), "another end of the first key");
    assert_eq!(play(["ab", "c", "d"], two), Some(Abort::Order), "other roles");
}

/// L once signed the ciphertexts of its reply without the head. A puppet from L's old seed gives a reply with V's
/// digest, and the network puts that old signature beside it. A caller that checks the whole reply refuses (Mac), and
/// round 2 refuses ciphertexts with no head (Malformed). The twin is L's signature on its whole reply. The control
/// shows what the duty prevents: if L is party 0, whose ciphertexts are empty, a caller that checks them alone lets
/// V keep a new key of which the puppet and C hold all three pieces.
#[test]
fn an_authentication_of_the_message_without_the_digest_is_refused() {
    for case in cases() {
        let (v, l, c) = (case.v, case.l, case.c);
        let old = case.honest(1, 1);
        let apart = case.links.token(l, &case.bare(&old.signed[l])[HEAD..]);
        let ((sv, hv), (sp, hp), (sc, hc)) = (case.start(v, 2, 2), case.start(l, 1, 1), case.start(c, 2, 2));
        assert_eq!(hp, old.hello[l], "the puppet sends L's old message");
        let hello = by_number([(v, &hv), (l, &hp), (c, &hc)]);
        let ((bv, rv), (bc, rc)) = (case.bind(v, sv, &hello), case.bind(c, sc, &hello));
        let (bp, whole) = case.bind(l, sp, &hello);
        let forged = [case.bare(&whole), &apart].concat();
        let with = |reply: &Vec<u8>| by_number([(v, &rv), (l, reply), (c, &rc)]);
        assert!(case.checked(v, bv.copied(), &with(&whole)).is_ok(), "the twin passes: {}", case.name());
        assert_eq!(case.checked(v, bv.copied(), &with(&forged)).err(), Some(Abort::Mac), "{}", case.name());
        let headless = [&case.bare(&whole)[HEAD..], &apart].concat();
        let refused = case.unchecked(v, bv.copied(), &with(&headless)).err();
        assert_eq!(refused, Some(Abort::Malformed), "{}", case.name());
        if l == 0 && case.job != Job::Import {
            assert!(
                case.links.holds(l, &case.bare(&forged)[HEAD..], &apart),
                "the check of the control holds"
            );
            let mut after2 = vec![(v, bv), (l, bp), (c, bc)];
            after2.sort_by_key(|x| x.0);
            let after2 = after2.into_iter().map(|(i, b)| case.unchecked(i, b, &with(&forged)).unwrap());
            let shares = case.rest(after2.collect()).unwrap();
            assert_ne!(shares[v].pk(), old.shares[v].pk(), "a new key");
            assert_eq!((&shares[l].s1()[c], &shares[c].s1()[l]), (&shares[v].s1()[c], &shares[v].s1()[l]));
        }
    }
}

/// The caller checks each whole reply under the key at its sender's number. It refuses (Mac) L's reply under the key
/// of C or of V, under a signature on the head alone, and with a changed byte in the head or in the ciphertexts. It
/// refuses (Malformed) an input with a byte more or less. The twin is L's reply under its own signature. The check
/// needs no secret key.
#[test]
fn the_caller_checks_the_whole_reply_under_the_key_of_its_sender() {
    for case in cases() {
        let (v, l, c) = (case.v, case.l, case.c);
        let run = case.honest(1, 1);
        let bare = case.bare(&run.signed[l]);
        let public = Links { secrets: Default::default(), ..case.links.clone() };
        let play = |reply: &[u8], token: &[u8]| {
            let mut signed = run.signed.clone();
            signed[l] = [reply, token].concat();
            public.checked(case.job, v, run.after1[v].copied(), &delivered(v, &signed)).err()
        };
        let own = case.links.token(l, bare);
        assert_eq!(play(bare, &own), None, "the twin passes: {}", case.name());
        for other in [c, v] {
            let token = case.links.token(other, bare);
            assert_eq!(play(bare, &token), Some(Abort::Mac), "the key of {other}: {}", case.name());
        }
        if l > 0 {
            let token = case.links.token(l, &bare[..HEAD]);
            assert_eq!(play(bare, &token), Some(Abort::Mac), "the head alone: {}", case.name());
        }
        for at in [0, HEAD - 1, HEAD.min(bare.len() - 1), bare.len() - 1] {
            let mut other = bare.to_vec();
            other[at] ^= 1;
            assert_eq!(play(&other, &own), Some(Abort::Mac), "byte {at}: {}", case.name());
        }
        let input = delivered(v, &run.signed);
        for other in [&[&input[..], &[0]].concat()[..], &input[..input.len() - 1]] {
            let refused = case.links.checked(case.job, v, run.after1[v].copied(), other).err();
            assert_eq!(refused, Some(Abort::Malformed), "{} bytes: {}", other.len(), case.name());
        }
    }
}

/// The control of that test: with no leak and no copy, a caller that signs and checks the head alone lets the network
/// put its own ciphertext for a lower V behind the true head of L. It then holds the pair key of V and L, under which
/// it opens V's message of round 2 to L in an import. The caller that checks the whole reply refuses (Mac).
#[test]
fn a_signature_on_the_head_alone_gives_the_network_a_pair_key() {
    for case in cases().into_iter().filter(|case| case.job == Job::Import && case.v < case.l) {
        let (v, l) = (case.v, case.l);
        let run = case.honest(1, 1);
        let at = 32 + (l - v - 1) * 1568;
        let (ct, ss) =
            kem::encapsulate(kem::Set::MlKem1024, &run.hello[v][at..at + 1568], &[42; 32]).unwrap();
        let mut signed = run.signed.clone();
        signed[l][HEAD + 1568 * v..HEAD + 1568 * (v + 1)].copy_from_slice(&ct);
        assert_eq!(
            case.checked(v, run.after1[v].copied(), &signed).err(),
            Some(Abort::Mac),
            "{}",
            case.name()
        );
        let (state, reply) = case.unchecked(v, run.after1[v].copied(), &signed).unwrap();
        let (sid, place) = (state.sid().unwrap(), (6 + v) as u32);
        let opens = |secret: &[u8; 32]| {
            let (mut key, mut one) = ([0; 32], [0; 32]);
            hash::stream(secret, &sid, b"nunatak/keygen-pair", 0).squeeze(&mut key);
            hash::stream(&key, &sid, b"nunatak/keygen-link", place).squeeze(&mut one);
            let from: usize = (0..l).map(|other| keygen::length(case.job, 2, v, other)).sum();
            let message = &reply[from..from + keygen::length(case.job, 2, v, l)];
            let (body, tag) = message.split_at(message.len() - 32);
            let name = hash::sid(&[&sid[..], tag].concat());
            let mut pad = hash::stream(&key, &name, b"nunatak/keygen-pad", place);
            let plain: Vec<u8> = body.iter().map(|b| b ^ pad.byte()).collect();
            hash::mac(&one, b"nunatak/keygen-link", &plain) == tag
        };
        assert!(opens(&ss), "{}", case.name());
        assert!(!opens(&[42; 32]), "another secret opens nothing: {}", case.name());
    }
}

/// Round 2 judges the length of each reply (Malformed), and it tests the lower party's reply whole before the higher
/// party's. The twin is the two true replies.
#[test]
fn round_two_judges_lengths_and_takes_the_replies_in_order() {
    for case in cases() {
        let v = case.v;
        let run = case.honest(1, 1);
        let true_ones: Vec<&[u8]> = (0..3).filter(|&j| j != v).map(|j| case.bare(&run.signed[j])).collect();
        let play = |first: &[u8], second: &[u8]| run.after1[v].copied().checked(first, second).err();
        assert_eq!(play(true_ones[0], true_ones[1]), None, "the twin passes: {}", case.name());
        for place in 0..2 {
            let n = true_ones[place].len();
            let longer = [true_ones[place], &[0]].concat();
            for len in [0, HEAD - 1, HEAD, n - 1, n + 1].into_iter().filter(|&len| len != n) {
                let mut two = true_ones.clone();
                two[place] = &longer[..len];
                assert_eq!(play(two[0], two[1]), Some(Abort::Malformed), "{place}, {len}: {}", case.name());
            }
        }
        let false_head = |reply: &[u8]| [&[reply[0] ^ 1], &reply[1..]].concat();
        assert_eq!(play(&[], &false_head(true_ones[1])), Some(Abort::Malformed), "{}", case.name());
        assert_eq!(play(&false_head(true_ones[0]), &[]), Some(Abort::Order), "{}", case.name());
    }
}

/// Under a key that both ends hold, V's own authentication would pass at V. The head names its sender, so V's own
/// head before L's ciphertexts is refused (Order), as is a change of any byte of the head, and V's own reply has
/// another length (Malformed). The two replies in the other order are refused too. The twin is L's reply.
#[test]
fn a_head_names_its_label_and_its_sender() {
    for case in cases() {
        let (v, l) = (case.v, case.l);
        let run = case.honest(1, 1);
        let play = |reply: &[u8]| {
            let mut signed = run.signed.clone();
            signed[l] = reply.to_vec();
            case.unchecked(v, run.after1[v].copied(), &signed).err()
        };
        assert_eq!(play(&run.signed[l]), None, "the twin passes: {}", case.name());
        let mine = [&run.signed[v][..HEAD], &run.signed[l][HEAD..]].concat();
        assert_eq!(play(&mine), Some(Abort::Order), "V's head: {}", case.name());
        for at in 0..HEAD {
            let mut other = run.signed[l].clone();
            other[at] ^= 1;
            assert_eq!(play(&other), Some(Abort::Order), "byte {at}: {}", case.name());
        }
        assert_eq!(play(&run.signed[v]), Some(Abort::Malformed), "V's reply: {}", case.name());
        let others: Vec<&[u8]> = (0..3).filter(|&j| j != v).map(|j| case.bare(&run.signed[j])).collect();
        let swapped = run.after1[v].copied().checked(others[1], others[0]).err();
        assert_eq!(swapped, Some(Abort::Malformed), "{}", case.name());
    }
}

/// Round 1 runs through bind alone (Order for round), bind does not run before round 0 nor finish before the last
/// round (Order), and bind refuses a list with an empty key or with one key at two numbers (Malformed), before it reads
/// its input. The twin is bind at round 1 on three keys.
#[test]
fn round_one_runs_through_bind_on_three_distinct_keys() {
    for case in cases() {
        let v = case.v;
        let run = case.honest(1, 1);
        let input = heard(v, &run.hello);
        let bind = |keys: &[Vec<u8>; 3]| case.start_on(keys, v, 1, 1).0.bind(&input).err();
        assert_eq!(bind(&case.links.keys), None, "the twin passes");
        assert_eq!(run.after0[v].copied().round(&input).err(), Some(Abort::Order));
        for i in 0..3 {
            let (mut empty, mut twice) = (case.links.keys.clone(), case.links.keys.clone());
            empty[i].clear();
            twice[i] = case.links.keys[(i + 1) % 3].clone();
            assert_eq!(bind(&empty), Some(Abort::Malformed), "key {i} is empty");
            assert_eq!(bind(&twice), Some(Abort::Malformed), "key {i} is the next party's");
            let unread = case.start_on(&twice, v, 1, 1).0.bind(&[]).err();
            assert_eq!(unread, Some(Abort::Malformed), "key {i} twice, on the input of round 0");
        }
        let other = run.after0[v].copied().bind(&[]).err();
        assert_eq!(other, Some(Abort::Order), "on the input of round 0");
        let early = Listed::import(v, &case.dealt[v], &case.links.keys, &[1; 32], &[2; 32], 0).unwrap();
        assert_eq!(early.bind(&[]).err(), Some(Abort::Order), "at round 0, on its input");
        let after2 = (0..3).map(|i| case.checked(i, run.after1[i].copied(), &run.signed).unwrap());
        let (mut states, replies): (Vec<Keygen>, Vec<Vec<u8>>) = after2.unzip();
        let third = keygen::relay(case.job, 2, &replies).unwrap().remove(v);
        assert!(states[v].copied().round(&third).is_ok(), "round 3 takes its input");
        assert_eq!(states.remove(v).finish(&third).err(), Some(Abort::Order), "finish at round 3");
    }
}

/// The head and sid are those of the specification.
#[test]
fn the_head_and_sid_are_those_of_the_specification() {
    for case in cases() {
        let run = case.honest(1, 1);
        let rb = match case.job {
            Job::Generate(roles) => 3 * roles.dealer as u8 + roles.first as u8,
            Job::Import => 0,
        };
        let mut data = [&b"nunatak/keygen-run"[..], &[rb]].concat();
        for key in &case.links.keys {
            data.extend_from_slice(&(key.len() as u64).to_le_bytes());
            data.extend_from_slice(key);
        }
        data.extend_from_slice(&run.hello.concat());
        let mut request = [&b"nunatak/keygen"[..], &[rb], &run.hello.concat()].concat();
        for i in 0..3 {
            let head = [&b"nunatak/keygen-bound"[..], &[i as u8], &hash::sid(&data)].concat();
            assert_eq!(run.signed[i][..HEAD], head);
            assert_eq!(case.bare(&run.signed[i]).len(), HEAD + 1568 * i);
            request.extend_from_slice(&case.bare(&run.signed[i])[HEAD..]);
        }
        let state = case.checked(case.v, run.after1[case.v].copied(), &run.signed).unwrap().0;
        assert_eq!(state.sid(), Some(hash::sid(&request)));
    }
}

/// The four cases of a leaked seed that the specification names. Old messages pass at a V whose seed
/// and clock both repeat, and at a copy of V from after round 0 or 1. A copy of L from after round 0 signs a new
/// run over its old message, and the puppet then takes its place to the end of a generation. A seed that repeats at
/// a later clock gives the old encapsulation keys under a new fresh string. A puppet takes the place of an L that
/// stopped after round 1, beside a V that still waits.
#[test]
fn the_binding_does_not_bear_a_repeated_start_or_a_copy() {
    for case in cases() {
        let (v, l, c) = (case.v, case.l, case.c);
        let old = case.honest(1, 1);
        let again = case.bind(v, case.start(v, 1, 1).0, &old.hello).0;
        let copy = case.bind(v, old.after0[v].copied(), &old.hello).0;
        for state in [again, copy, old.after1[v].copied()] {
            assert!(case.checked(v, state, &old.signed).is_ok(), "{}", case.name());
        }
        let ((sv, hv), (sp, _), (sc, hc)) = (case.start(v, 2, 2), case.start(l, 1, 1), case.start(c, 2, 2));
        let hello = by_number([(v, &hv), (l, &old.hello[l]), (c, &hc)]);
        let ((bv, rv), (bc, rc)) = (case.bind(v, sv, &hello), case.bind(c, sc, &hello));
        let signed = by_number([(v, &rv), (l, &case.bind(l, old.after0[l].copied(), &hello).1), (c, &rc)]);
        let puppet = sp.bind(&heard(l, &hello)).unwrap().0;
        let mut after2 = vec![(v, case.checked(v, bv, &signed).unwrap())];
        after2.push((l, case.unchecked(l, puppet, &signed).unwrap()));
        after2.push((c, case.unchecked(c, bc, &signed).unwrap()));
        if case.job != Job::Import {
            after2.sort_by_key(|x| x.0);
            let shares = case.rest(after2.into_iter().map(|x| x.1).collect()).unwrap();
            assert_ne!(shares[v].pk(), old.shares[v].pk(), "a new key");
            assert_eq!((&shares[l].s1()[c], &shares[c].s1()[l]), (&shares[v].s1()[c], &shares[v].s1()[l]));
        }
        let later = case.start(l, 1, 2).1;
        assert_ne!(later[..32], old.hello[l][..32]);
        assert_eq!(later[32..], old.hello[l][32..]);
        if case.job != Job::Import {
            let puppet = case.start(l, 1, 1).0.bind(&heard(l, &old.hello)).unwrap().0;
            let mut waiting = vec![(v, old.after1[v].copied()), (l, puppet), (c, old.after1[c].copied())];
            waiting.sort_by_key(|x| x.0);
            let after2 = waiting.into_iter().map(|(i, b)| case.checked(i, b, &old.signed).unwrap());
            let shares = case.rest(after2.collect()).unwrap();
            assert_eq!((&shares[l].s1()[c], &shares[c].s1()[l]), (&shares[v].s1()[c], &shares[v].s1()[l]));
        }
    }
}
