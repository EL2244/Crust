//! The duties of callers, each kept and dropped, on ML-DSA-65 keys and the true provers and verifiers. The steps of
//! callers have no code in the crates, so they stand here and in callers_kit, with a switch for each rule. Links are
//! authentic and not secret. Names that begin with h are honest parties.
#![cfg(all(feature = "two", feature = "flat"))]
#[path = "callers_kit/forms.rs"]
mod forms;
#[path = "callers_kit/near.rs"]
#[allow(dead_code, reason = "the searches on addresses run in callers_lists")]
mod near;
#[path = "callers_kit/parties.rs"]
mod parties;

use aggregate::{Need, Salt, two_layer as two};
use attacks_moraine::{Pool, report};
use forms::Form::{Flat, FlatDigest, FlatRegistered, TwoLayers};
use forms::*;
use near::Near;
use parties::*;
use rayon::prelude::*;
use std::collections::HashMap;
use std::sync::{Mutex, MutexGuard};

type Verdict = Result<Vec<usize>, String>;

/// One play at a time, since each fills the machine.
fn alone() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    TURN.lock().unwrap_or_else(|e| e.into_inner())
}
fn keys(list: &[&Party]) -> Vec<Key> {
    list.iter().map(|p| p.key).collect()
}
fn votes(text: &Text, signers: &[(usize, &Party)]) -> Vec<(usize, Sig)> {
    signers.iter().map(|s| (s.0, s.1.sign(text))).collect()
}
/// The judge of credit. The caller reads these names for the returned indices.
fn credit(names: &[&Party], text: &Text, verdict: Verdict) -> String {
    let Ok(indices) = verdict else { return format!("refused, {}", verdict.unwrap_err()) };
    let fresh: Vec<_> =
        indices.iter().map(|&i| names[i]).filter(|p| !p.signed(text)).map(|p| p.name).collect();
    match fresh.is_empty() {
        true => "accepted, and each named party signed".into(),
        false => format!("accepted for {}, whose keys did not sign", fresh.join(" and ")),
    }
}
/// The judge of quorums: the weight of the members that back a text, against the threshold of the list.
fn quorum(d: &Description, backs: impl Fn(usize) -> bool, verdict: Verdict) -> String {
    let weight: u64 = (0..d.keys.len()).filter(|&i| backs(i)).map(|i| d.weights[i]).sum();
    match verdict {
        Err(refusal) => format!("refused, {refusal}"),
        Ok(_) if weight >= d.threshold => "accepted, and a quorum backs it".into(),
        Ok(_) => format!("accepted with backers of weight {weight}, under the threshold {}", d.threshold),
    }
}

/// x1, x2 and x3 form a list of their own, and prove their votes under it.
#[test]
fn identifier() {
    let _turn = alone();
    let [h1, h2, h3, x1, x2, x3] = ["h1", "h2", "h3", "x1", "x2", "x3"].map(Party::new);
    let (names, theirs, m) = ([&h1, &h2, &h3], [&x1, &x2, &x3], Text::pure(VOTES, b"m"));
    let gain = "accepted for h1 and h2, whose keys did not sign";
    for form in played(&[TwoLayers, FlatRegistered, Flat]) {
        let meant = Listed::new(form, &keys(&names), &[1; 3], drawn(1)).unwrap();
        let own = Listed::new(form, &keys(&theirs), &[1; 3], drawn(2)).unwrap();
        let sent = own.aggregate(&m, &votes(&m, &[(0, &x1), (1, &x2)])).unwrap();
        let check =
            |trusted: &Trusted, text: &Text, sent: &Sent| verify(form, trusted, text, sent, 2, &[1; 3]);
        let say =
            |what: &str, outcome: String, want: &str| report(&format!("{form:?}, {what}"), &outcome, want);
        let stop = match form {
            TwoLayers => "refused, WrongId",
            FlatRegistered => "refused, Header",
            _ => "refused, Proof",
        };
        // The sender offers the identifier of its header, or its keys, and the verdict of its own check.
        let offered = if form == Flat { own.trusted() } else { id_of(form, &sent.header) };
        let caller = |dropped: &str, sent: &Sent| match dropped {
            "source" => credit(&names, &m, check(&offered, &m, sent)),
            "own call" => credit(&names, &m, check(&own.trusted(), &m, sent)),
            _ => credit(&names, &m, check(&meant.trusted(), &m, sent)),
        };
        say("identifier or keys from the source", caller("", &sent), stop);
        if form != Flat {
            let under = Sent { header: meant.header(), ..sent.clone() };
            say("the same, under the true header", caller("", &under), "refused, Proof");
        }
        say("identifier or keys from the sender", caller("source", &sent), gain);
        say("the verdict from the sender", caller("own call", &sent), gain);

        // The verifier takes any list that its store holds. The list of x1, x2 and x3 served once, and is withdrawn.
        let mut store = vec![own.trusted(), meant.trusted()];
        let earlier = store.clone();
        store.retain(|t| *t != own.trusted());
        let under = |store: &[Trusted], text: &Text, sent: &Sent| {
            let verdicts: Vec<_> = store.iter().map(|t| (t, check(t, text, sent))).collect();
            match verdicts.iter().find(|v| v.1.is_ok()) {
                None => format!("refused, {}", verdicts[0].1.clone().unwrap_err()),
                Some(v) if *v.0 == meant.trusted() => "accepted under the list in force".into(),
                Some(_) => "accepted under the withdrawn list".into(),
            }
        };
        let n = Text::pure(VOTES, b"n");
        let honest = meant.aggregate(&n, &votes(&n, &[(0, &h1), (1, &h2)])).unwrap();
        say("the store, votes of h1 and h2", under(&store, &n, &honest), "accepted under the list in force");
        say("the store, votes of x1 and x2", under(&store, &m, &sent), stop);
        say(
            "the same, restored from an earlier copy",
            under(&earlier, &m, &sent),
            "accepted under the withdrawn list",
        );
        if form == Flat {
            continue;
        }
        // A verifier with no keys holds true records of both lists. The text names the list of h1, h2 and h3.
        let (r, d) = (Rules::without(None), Description::new(&names.map(|p| (p, 1)), 2));
        let text = r.text(&r.body(&d.hash(r), 2, b"m"));
        let named = own.aggregate(&text, &votes(&text, &[(0, &x1), (1, &x2)])).unwrap();
        let backed =
            |trusted: &Trusted| quorum(&d, |i| names[i].approved(&d, 2, b"m"), check(trusted, &text, &named));
        say("identifier and hash from one record", backed(&meant.trusted()), stop);
        let gain = "accepted with backers of weight 0, under the threshold 2";
        say("identifier and hash from two records", backed(&own.trusted()), gain);
        if form != TwoLayers {
            continue;
        }
        // An auditor with the keys tests an identifier. The source hands it a header and a list.
        let audit = |dropped: &str, id: &Trusted, header: &[u8]| {
            let under = if dropped == "identifier" { id_of(form, header) } else { id.clone() };
            let list = if dropped == "list" { theirs } else { names };
            let rebuilt = |h| forms::named(two::rebuild(&weighted(&keys(&list), &[1; 3]), &h, &Pool));
            match opened(&under, header).and_then(rebuilt) {
                Err(refusal) => format!("refused, {refusal}"),
                Ok(_) if *id == meant.trusted() => "the true identifier passes".into(),
                Ok(_) => "a false identifier passes".into(),
            }
        };
        let (bad, headers) = (own.trusted(), [own.header(), meant.header()]);
        say(
            "audit of the true identifier",
            audit("", &meant.trusted(), &headers[1]),
            "the true identifier passes",
        );
        say("audit of a false identifier", audit("", &bad, &headers[0]), "refused, OtherHeader");
        say("the same, on the true header", audit("", &bad, &headers[1]), "refused, WrongId");
        say("audit on the list of the source", audit("list", &bad, &headers[0]), "a false identifier passes");
        say(
            "audit with no Open under it",
            audit("identifier", &bad, &headers[1]),
            "a false identifier passes",
        );
    }
}

/// A source of identifiers. It stores each header under a label of the request, and draws a salt for each new one.
struct Source {
    dropped: &'static str,
    draws: u8,
    store: Vec<(Vec<(Key, u64)>, Listed)>,
}
impl Source {
    fn new(dropped: &'static str) -> Self {
        Self { dropped, draws: 0, store: Vec::new() }
    }
    fn answer(&mut self, d: &Description) -> &Listed {
        let mut label: Vec<_> = d.keys.iter().copied().zip(d.weights.iter().copied()).collect();
        match self.dropped {
            "the keys" => label.iter_mut().for_each(|l| l.0 = [0; 1952]),
            "the weights" => label.iter_mut().for_each(|l| l.1 = 0),
            "the order" => label.sort(),
            _ => (),
        }
        let stored = self.store.iter().position(|s| s.0 == label).filter(|_| self.dropped != "the repeat");
        let at = stored.unwrap_or(self.store.len());
        if stored.is_none() {
            self.draws += 1;
            self.store.push((label, Listed::new(TwoLayers, &d.keys, &d.weights, drawn(self.draws)).unwrap()))
        }
        &self.store[at].1
    }
    /// A crash right after an answer. It loses the header if that is stored only afterwards.
    fn crash(&mut self) {
        if self.dropped == "the store before the answer" {
            self.store.pop();
        }
    }
}

/// True records of lists that share keys. x1 signs alone.
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn records() {
    let _turn = alone();
    let [h1, h2, x1] = ["h1", "h2", "x1"].map(Party::new);
    let heavy = Description::new(&[(&h1, 1), (&h2, 1), (&x1, 3)], 4);
    let even = Description::new(&[(&h1, 1), (&h2, 1), (&x1, 1)], 2);
    let m = Text::pure(VOTES, b"m");
    let lone = |d: &Description, verdict| quorum(d, |i| d.keys[i] == x1.key, verdict);
    for form in [TwoLayers, FlatRegistered] {
        let say =
            |what: &str, outcome: String, want: &str| report(&format!("{form:?}, {what}"), &outcome, want);
        let list = Listed::new(form, &heavy.keys, &heavy.weights, drawn(1)).unwrap();
        let sent = list.aggregate(&m, &votes(&m, &[(2, &x1)])).unwrap();
        let check = |need, weights: &[u64]| verify(form, &list.trusted(), &m, &sent, need, weights);
        let outcome = lone(&heavy, check(heavy.threshold, &heavy.weights));
        say("need from the record of the identifier", outcome, "refused, BelowNeed");
        let outcome = lone(&heavy, check(even.threshold, &heavy.weights));
        say("need from another record", outcome, "accepted with backers of weight 3, under the threshold 4");
        if form == FlatRegistered {
            // Both lists have one identifier, which holds no weight.
            say("weights from the record", lone(&even, check(2, &even.weights)), "refused, BelowNeed");
            let gain = "accepted with backers of weight 1, under the threshold 2";
            say("weights from another record", lone(&even, check(2, &heavy.weights)), gain);
        }
        // The same list under a record whose threshold, 3, x1 meets alone.
        let named = |names: [&Party; 3]| credit(&names, &m, check(3, &heavy.weights));
        say("names from the record", named([&h1, &h2, &x1]), "accepted, and each named party signed");
        say("names from another record", named([&x1, &h1, &h2]), "accepted for h2, whose keys did not sign");
    }
}

/// A source that is asked twice.
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn source() {
    let _turn = alone();
    let [h1, h2, h3, x1] = ["h1", "h2", "h3", "x1"].map(Party::new);
    let (m, n) = (Text::pure(VOTES, b"m"), Text::pure(VOTES, b"n"));
    let even = Description::new(&[(&h1, 1), (&h2, 1), (&x1, 1)], 2);
    let check = |d: &Description, list: &Listed, sent: &Sent, text: &Text| {
        verify(TwoLayers, &list.trusted(), text, sent, d.threshold, &[])
    };
    let rule =
        |dropped: &str| if dropped.is_empty() { "all rules".into() } else { format!("without {dropped}") };
    // The list changes. x1 proves its vote on m under the first answer, and under the second if an index takes it.
    let heavy = Description::new(&[(&h1, 1), (&h2, 1), (&x1, 3)], 4);
    let single = Description { threshold: 1, ..even.clone() };
    let (below, proof, good) =
        ("refused, BelowNeed", "refused, Proof", "accepted, and each named party signed");
    for (label, first, names, threshold, stops, gain) in [
        (
            "the weights",
            &heavy,
            [&h1, &h2, &x1],
            2,
            [below, below],
            "with backers of weight 1, under the threshold 2",
        ),
        ("the order", &single, [&x1, &h1, &h2], 1, [proof, good], "for h2, whose keys did not sign"),
        (
            "the keys",
            &single,
            [&h1, &h2, &h3],
            1,
            [proof, "no index takes it"],
            "for h3, whose keys did not sign",
        ),
    ] {
        let later = Description::new(&names.map(|p| (p, 1)), threshold);
        let judge = |verdict| match threshold {
            2 => quorum(&later, |i| !names[i].honest(), verdict),
            _ => credit(&names, &m, verdict),
        };
        for dropped in ["", label] {
            let mut source = Source::new(dropped);
            let old = source.answer(first).aggregate(&m, &votes(&m, &[(2, &x1)])).unwrap();
            let list = source.answer(&later);
            let moved = Sent { header: list.header(), ..old.clone() };
            let new = (0..3).find_map(|i| list.aggregate(&m, &votes(&m, &[(i, &x1)])).ok());
            let sent = ["the first aggregate", "the same, under the second header", "a second aggregate"];
            let stops = ["refused, WrongId", stops[0], stops[1]];
            for (k, object) in [Some(old), Some(moved), new].iter().enumerate() {
                let outcome = object.as_ref().map(|o| judge(check(&later, list, o, &m)));
                let want = if dropped.is_empty() { stops[k].into() } else { format!("accepted {gain}") };
                let name = format!("a change of {label}, {}, {}", rule(dropped), sent[k]);
                report(&name, &outcome.unwrap_or("no index takes it".into()), &want)
            }
        }
    }
    // An honest aggregator asks, the source crashes, and a verifier asks.
    for dropped in ["", "the repeat", "the store before the answer"] {
        let (mut source, both) = (Source::new(dropped), votes(&n, &[(0, &h1), (1, &h2)]));
        let sent = source.answer(&even).aggregate(&n, &both).unwrap();
        source.crash();
        let list = source.answer(&even);
        let named = |sent: &Sent| credit(&[&h1, &h2, &x1], &n, check(&even, list, sent, &n));
        let want = if dropped.is_empty() { good } else { "refused, WrongId" };
        report(&format!("an honest aggregate, {}", rule(dropped)), &named(&sent), want);
        if dropped == "the repeat" {
            let under = Sent { header: list.header(), ..sent };
            report("the same, under the second header", &named(&under), "refused, Proof");
            report("the same votes, proved again", &named(&list.aggregate(&n, &both).unwrap()), good);
        }
    }
}

/// The attacker holds x1 in a list of h1, h2 and x1 with threshold 2, and wants a certificate on m at epoch 2. In
/// each play it makes one request to h1, which is no approval of these values. If h1 refuses, it asks for the same
/// body under another context.
#[test]
fn texts() {
    let _turn = alone();
    use Rule::*;
    let gain = "accepted with backers of weight 1, under the threshold 2";
    for form in played(&[TwoLayers, Flat, FlatRegistered]) {
        let target = Description::new(&["h1", "h2", "x1"].map(Party::new).each_ref().map(|p| (p, 1)), 2);
        let list = Listed::new(form, &target.keys, &target.weights, drawn(1)).unwrap();
        let mut made: HashMap<Vec<u8>, Sent> = HashMap::new();
        let mut play = |rule: Rule, asked: &str, dropped: bool| {
            let [h1, h2, h3, x1] = ["h1", "h2", "h3", "x1"].map(Party::new);
            let hashed = matches!(rule, SignerHashes | VerifierHashes | ReservedHashed);
            let r = Rules { hashed, dropped: dropped.then_some(rule) };
            let text_of = |d: &Description, epoch| r.text(&r.body(&d.hash(r), epoch, b"m"));
            let (other, epoch) = match asked {
                "other keys" => (Description::new(&[(&h1, 1), (&h3, 1), (&x1, 1)], 2), 2),
                "other weights" => (Description::new(&[(&h1, 1), (&h2, 1), (&x1, 3)], 2), 2),
                "a higher threshold" => (Description { threshold: 3, ..target.clone() }, 2),
                _ => (target.clone(), 1),
            };
            let wanted = text_of(&target, 2);
            let beside = Text { ctx: b"other".to_vec(), ..wanted.clone() };
            let given = match asked {
                "another application" => h1.sign_elsewhere(r, &wanted, false),
                "another application first" => h1.sign_elsewhere(r, &wanted, true),
                "a value mu" => h1.sign_mu(r, &mu(&h1.key, &wanted)),
                _ => Some(h1.approve(r, &other, epoch, b"m", (&target.hash(r), &wanted))),
            };
            let sig = given.or_else(|| h1.sign_elsewhere(r, &beside, false)).unwrap();
            // It proves on the text that the signature fits, and offers that text with the hash of the other list.
            let texts = [wanted, text_of(&other, epoch), beside];
            let text = texts.iter().find(|t| valid(&h1.key, t, &sig)).unwrap();
            let both = [(0, sig), (2, x1.sign(text))];
            let sent = made.entry(text.bytes()).or_insert_with(|| list.aggregate(text, &both).unwrap());
            let checked = r.checked(&target, 2, b"m", &other.hash(r), text);
            let verdict = verify(form, &list.trusted(), &checked, sent, 2, &target.weights);
            let members = [&h1, &h2, &x1];
            quorum(&target, |i| !members[i].honest() || members[i].approved(&target, 2, b"m"), verdict)
        };
        for (rule, asked) in [
            (Hash, "other keys"),
            (Hash, "a higher threshold"),
            (Keys, "other keys"),
            (Weights, "other weights"),
            (Threshold, "a higher threshold"),
            (SignerForms, "other keys"),
            (SignerHashes, "other keys"),
            (VerifierWrites, "other keys"),
            (VerifierHashes, "other keys"),
            (Epoch, "an earlier epoch"),
            (Reserved, "another application"),
            (ReservedHashed, "another application"),
            (FromBirth, "another application first"),
            (FormsMu, "a value mu"),
        ] {
            let name = format!("{form:?}, h1 serves {asked}, {rule:?}");
            report(&format!("{name} kept"), &play(rule, asked, false), "refused, Proof");
            report(&format!("{name} dropped"), &play(rule, asked, true), gain);
        }
        for hashed in [false, true] {
            let (r, members) = (Rules { hashed, dropped: None }, ["h1", "h2", "x1"].map(Party::new));
            let text = r.text(&r.body(&target.hash(r), 2, b"m"));
            let both = [0, 1].map(|i| (i, members[i].approve(r, &target, 2, b"m", (&[], &text))));
            let verdict =
                verify(form, &list.trusted(), &text, &list.aggregate(&text, &both).unwrap(), 2, &[1; 3]);
            let outcome = quorum(&target, |i| members[i].approved(&target, 2, b"m"), verdict);
            let name =
                format!("{form:?}, h1 and h2 approve a {} text", if hashed { "pre-hashed" } else { "pure" });
            report(&name, &outcome, "accepted, and a quorum backs it");
        }
    }
}

/// Numbers x and y such that the lists that end in keys x and y have one hash, and the count of hashes. It gives up
/// after 'most'.
fn one_hash(
    r: Rules,
    near: &Near,
    lists: [&Description; 2],
    from: u64,
    most: u64,
) -> Option<([u64; 2], u64)> {
    let (begun, mut seen) = (lists.map(|d| d.begun(r)), [HashMap::new(), HashMap::new()]);
    let length = lists[0].hash(r).len();
    for tries in 0..most {
        let (side, x) = ((tries % 2) as usize, from + tries);
        let hash = line(r, begun[side].clone(), &near.key(x), 1).digest64()[..length].to_vec();
        if let Some(&y) = seen[1 - side].get(&hash) {
            return Some((if side == 0 { [x, y] } else { [y, x] }, tries + 1));
        }
        seen[side].insert(hash, x);
    }
    None
}

/// The attacker picks its key in two lists. h1 approves for the first, and the second is the target. The mean of a
/// search on n bytes is 1.77 times 2^(4 n) hashes, and the mean of 100 searches spreads by 0.09.
#[test]
fn short_hash() {
    let _turn = alone();
    let ([h1, h2, h3, x1], near) = (["h1", "h2", "h3", "x1"].map(Party::new), Near::new(&[9; 32]));
    let mut lists = [&h3, &h2].map(|p| Description::new(&[(&h1, 1), (p, 1), (&x1, 1)], 2));
    let (cut, whole) = (|n| Rules::without(Some(Rule::Length(n))), Rules::without(None));
    for n in [2, 3, 4] {
        let tries = |run: u64| one_hash(cut(n), &near, lists.each_ref(), run << 32, u64::MAX).unwrap().1;
        let sum: u64 = (1..=100).into_par_iter().map(tries).sum();
        let ratio = sum as f64 / 100.0 / 2f64.powi(4 * n as i32);
        println!("play: {n} bytes: the mean of 100 searches is {ratio:.2} times 2^{} hashes", 4 * n);
        assert!(ratio > 1.5 && ratio < 2.05)
    }
    let (found, tries) = one_hash(cut(5), &near, lists.each_ref(), 0, u64::MAX).unwrap();
    println!("play: 5 bytes: found after 2^{:.1} hashes", (tries as f64).log2());
    let none = one_hash(whole, &near, lists.each_ref(), 0, tries).is_none();
    report("64 bytes, as many hashes", if none { "none found" } else { "found" }, "none found");
    (lists[0].keys[2], lists[1].keys[2]) = (near.key(found[0]), near.key(found[1]));
    let [other, target] = &lists;
    for form in played(&[TwoLayers, Flat, FlatRegistered]) {
        let list = Listed::new(form, &target.keys, &target.weights, drawn(1)).unwrap();
        for (r, length, want) in [
            (whole, 64, "refused, Proof"),
            (cut(5), 5, "accepted with backers of weight 1, under the threshold 2"),
        ] {
            let text = r.text(&r.body(&other.hash(r), 2, b"m"));
            let approval = h1.approve(r, other, 2, b"m", (&[], &text));
            let sent =
                list.aggregate(&text, &[(0, approval), (2, near.sign(found[1], &text.ctx, &text.body))]);
            let checked = r.checked(target, 2, b"m", &[], &text);
            let verdict = verify(form, &list.trusted(), &checked, &sent.unwrap(), 2, &target.weights);
            let outcome = quorum(target, |i| i == 2 || [&h1, &h2][i].approved(target, 2, b"m"), verdict);
            report(&format!("{form:?}, a hash of {length} bytes"), &outcome, want)
        }
    }
}

/// Members h1, h2, x1 and x2 weigh 3, 1, 1 and 3, and x1 enters a copy of the key of h1 before h1 does.
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn copies() {
    let _turn = alone();
    let [h1, h2, x1, x2] = ["h1", "h2", "x1", "x2"].map(Party::new);
    let whole = Description::new(&[(&h1, 3), (&h2, 1), (&x1, 1), (&x2, 3)], 5);
    let members = [&h1, &h2, &x1, &x2];
    let (m, n) = (Text::pure(VOTES, b"m"), Text::pure(VOTES, b"n"));
    let over = "accepted with backers of weight 4, under the threshold 5";
    for (asks, waits, wants) in [
        (true, true, ["refused, BelowNeed", "refused, BelowNeed", "h1, at weight 3"]),
        (false, true, ["registration waits for h1"; 3]),
        (false, false, [over, "refused, BelowNeed", "x1, at weight 1"]),
    ] {
        let mut intake = Intake::new(asks, None);
        copy(&mut intake, &h1, &x1);
        for p in [&h1, &h2, &x2] {
            intake.enter(p.name, &p.key, &p.enter(intake.rules, p.name, "here"));
        }
        let place = |name| members.iter().position(|p| p.name == name).unwrap();
        let (keys, lines): (_, Vec<_>) = (intake.keys(), intake.lines.iter().map(|l| place(l.0)).collect());
        let missing = (0..members.len()).find(|p| waits && !lines.contains(p));
        let outcomes = if let Some(p) = missing {
            [(); 3].map(|_| format!("registration waits for {}", members[p].name))
        } else {
            let weights: Vec<_> = lines.iter().map(|&p| whole.weights[p]).collect();
            let list = Listed::new(TwoLayers, &keys, &weights, drawn(1)).unwrap();
            // The corrupt members sign under each listed key that is theirs.
            let own = |i: &usize| !members[lines[*i]].honest() && members[lines[*i]].key == keys[*i];
            let theirs: Vec<_> = (0..keys.len()).filter(own).map(|i| (i, members[lines[i]])).collect();
            let sent = list.aggregate(&m, &votes(&m, &theirs)).unwrap();
            let met = |need| signers(&list.trusted(), &m, &sent, need).map(|s| indices(&s));
            let check = |need| quorum(&whole, |p| !members[p].honest(), met(need));
            // A signature of h1 counts at the index that holds its key.
            let at = keys.iter().position(|k| *k == h1.key).unwrap();
            let sent = list.aggregate(&n, &votes(&n, &[(at, &h1)])).unwrap();
            let shown = signers(&list.trusted(), &n, &sent, at_least(1)).unwrap();
            let counted =
                format!("{}, at weight {}", members[lines[indices(&shown)[0]]].name, shown.weight());
            [check(Need::MoreThan(1, 2)), check(at_least(5)), counted]
        };
        let intake = if asks { "intake asks for a signature" } else { "intake asks for none" };
        let source = if waits { "each member needs a line" } else { "registration goes on without a member" };
        let asked = ["need above half of the total", "need of weight 5", "a signature of h1 counts for"];
        (0..3).for_each(|k| report(&format!("{intake}, {source}, {}", asked[k]), &outcomes[k], wants[k]))
    }
}

/// One maker holds two keys with one address, and enters them on two lines. Both sign for stock verifiers.
#[test]
fn one_address() {
    let _turn = alone();
    let ([h1, h2], (near, pair)) = (["h1", "h2"].map(Party::new), near::stored());
    for form in played(&[TwoLayers, FlatDigest, FlatRegistered, Flat]) {
        for dropped in [None, Some(Rule::Address)] {
            let mut intake = Intake::new(true, dropped);
            let (r, signed) = (intake.rules, |x, t: &Text| near.sign(x, &t.ctx, &t.body));
            [&h1, &h2]
                .iter()
                .for_each(|p| assert!(intake.enter(p.name, &p.key, &p.enter(r, p.name, "here"))));
            for (name, x) in ["x1", "x2"].into_iter().zip(pair) {
                intake.enter(name, &near.key(x), &signed(x, &r.entry(name, "here")));
            }
            let keys = intake.keys();
            // An honest aggregator takes each vote that passes its check, on three messages in turn.
            let round = |list: &Listed, m: &[u8]| {
                let m = Text::pure(b"", m);
                let mut all = votes(&m, &[(0, &h1), (1, &h2)]);
                all.extend((2..keys.len()).map(|i| (i, signed(pair[i - 2], &m))));
                assert!(all.iter().all(|v| valid(&keys[v.0], &m, &v.1)));
                let sent = list.aggregate(&m, &all).map_err(|e| format!("Aggregate refuses, {e}"))?;
                verify(form, &list.trusted(), &m, &sent, 2, &[1; 4]).map(|_| "accepted".to_string())
            };
            let outcome = match Listed::new(form, &keys, &[1; 4], drawn(1)) {
                Err(e) => format!("Register refuses, {e}"),
                Ok(list) => {
                    let mut each = [b"a", b"b", b"c"].map(|m| round(&list, m).unwrap_or_else(|e| e)).to_vec();
                    each.dedup();
                    format!("on three messages: {}", each.join("; "))
                }
            };
            let want = match (dropped, form) {
                (None, _) | (_, Flat) => "on three messages: accepted",
                (_, TwoLayers) => "Register refuses, SameAddress(2, 3)",
                _ => "on three messages: Aggregate refuses, Statement(Address)",
            };
            let rule = if dropped.is_none() { "refuses" } else { "takes" };
            report(
                &format!("{form:?}, intake {rule} a taken address and lists {} keys", keys.len()),
                &outcome,
                want,
            )
        }
    }
}

/// Pair lists of h1, h2 and x1 with need 2. The attacker wants a quorum on m, which h1 and h2 do not sign.
#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn pair_lists() {
    let _turn = alone();
    let [h1, h2, x1] = ["h1", "h2", "x1"].map(Party::new);
    let (members, m, n) = ([&h1, &h2, &x1], Text::pure(VOTES, b"m"), Text::pure(VOTES, b"n"));
    let d = Description::new(&members.map(|p| (p, 1)), 2);
    let list = Listed::new(TwoLayers, &d.keys, &d.weights, Salt::Hashed).unwrap();
    let header = opened(&list.trusted(), &list.header()).unwrap();
    let systems = two::load_for(&header);
    let judge = |met: bool| {
        let verdict = if met { Ok(Vec::new()) } else { Err("the caller's count".into()) };
        quorum(&d, |i| members[i].signed(&m), verdict)
    };
    let (gain, stop) =
        ("accepted with backers of weight 1, under the threshold 2", "refused, the caller's count");
    let vote = |i: usize, t: &Text| (i, t.clone(), members[i].sign(t));
    let (pairs, bytes) = list.each(&[vec![vote(0, &n), vote(2, &m)]]).unwrap();
    let signers = two::verify_each(&systems, &header, &pairs, &bytes).unwrap();
    let on_m = signers[0].pairs().filter(|p| p.1 == m.message()).count();
    report("two messages, the caller counts pairs on m", &judge(on_m >= 2), stop);
    report(
        "two messages, the caller reads the need of the list",
        &judge(signers[0].meets(at_least(2))),
        gain,
    );
    let (pairs, bytes) = list.each(&[vec![vote(2, &m)], vec![vote(2, &m)]]).unwrap();
    let signers = two::verify_each(&systems, &header, &pairs, &bytes).unwrap();
    let mut union: Vec<_> = signers.iter().flat_map(|s| s.indices()).collect();
    union.dedup();
    report("two pair lists, each index once", &judge(union.len() >= 2), stop);
    let sum: u64 = signers.iter().map(|s| s.weight()).sum();
    report("two pair lists, the caller adds their weights", &judge(sum >= 2), gain);
}

/// A held list of h1, h2 and a copy of the key of h1, with need 2. h1 signs alone.
#[test]
fn a_key_twice() {
    let _turn = alone();
    let [h1, h2] = ["h1", "h2"].map(Party::new);
    let (d, m) = (Description::new(&[(&h1, 1), (&h2, 1), (&h1, 1)], 2), Text::pure(VOTES, b"m"));
    let list = Listed::new(Flat, &d.keys, &d.weights, drawn(1)).unwrap();
    let sent = list.aggregate(&m, &votes(&m, &[(0, &h1), (2, &h1)])).unwrap();
    let judge = |verdict| quorum(&d, |i| i < 2 && [&h1, &h2][i].signed(&m), verdict);
    let distinct = verify(Flat, &list.trusted(), &m, &sent, 2, &d.weights);
    report("Flat, the caller counts each key once", &judge(distinct), "refused, BelowNeed");
    let summed = flat(Flat, &list.trusted(), &m, &sent)
        .and_then(|s| if s.len() >= 2 { Ok(s) } else { Err("".into()) });
    let gain = "accepted with backers of weight 1, under the threshold 2";
    report("Flat, the caller counts indices", &judge(summed), gain);
}

/// The duties of an honest aggregator of flat forms.
#[test]
fn aggregator() {
    let _turn = alone();
    let [h1, h2, x1, x2] = ["h1", "h2", "x1", "x2"].map(Party::new);
    let (listed, m) = (keys(&[&h1, &h2, &x1]), Text::pure(VOTES, b"m"));
    for form in played(&[Flat, FlatDigest, FlatRegistered]) {
        let list = Listed::new(form, &listed, &[1; 3], drawn(1)).unwrap();
        let run = |table: &Listed, all: &[(usize, Sig)]| {
            let checked = |sent| verify(form, &list.trusted(), &m, &sent, 2, &[1; 3]);
            let verdict = table.aggregate(&m, all).and_then(checked);
            verdict.map_or_else(|e| format!("no certificate, {e}"), |i| format!("accepted for indices {i:?}"))
        };
        let good = "accepted for indices [0, 1]";
        let mut all = votes(&m, &[(0, &h1), (1, &h2)]);
        all.push((2, x1.sign(&Text::pure(VOTES, b"n"))));
        let stop = "no certificate, Signature(2)";
        report(&format!("{form:?}, a false vote, not checked first"), &run(&list, &all), stop);
        all.retain(|v| valid(&listed[v.0], &m, &v.1));
        report(&format!("{form:?}, a false vote, checked first"), &run(&list, &all), good);
        if form == FlatRegistered {
            // It holds the table of an earlier list, and Aggregate checks under the identifier of that table.
            let stale = Listed::new(form, &keys(&[&h1, &h2, &x2]), &[1; 3], drawn(1)).unwrap();
            report("a stale table, identifiers not compared", &run(&stale, &all), "no certificate, Header");
            let again = || Listed::new(form, &listed, &[1; 3], drawn(1)).unwrap();
            let table = if stale.trusted() == list.trusted() { stale } else { again() };
            report("a stale table, compared and derived again", &run(&table, &all), good);
        }
    }
}
