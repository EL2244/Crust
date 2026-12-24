//! Key generation on lists that name corrupt peers, on one holder of two numbers, and among runs that wait at once.
//! These moves use no fault of the crate: the duties of callers and of lists exclude them, or the text names them as
//! limits.
use attacks_nunatak::group::{Host, ROLES, batch, generated, session, split, stock_key};
use attacks_nunatak::links::Links;
use attacks_nunatak::ring::plus;
use attacks_nunatak::runs::{Opened, Run, Sent, Setting, under_any_key, with_digest_of};
use attacks_nunatak::{judge, report};
use harness::seed::Seeds;
use nunatak::Abort;
use nunatak::hash::Key;
use nunatak::keygen::{self, Share};
use nunatak::party::Party;

/// s1 as the sum of the pieces in two shares.
fn sum_of(a: &Share, b: &Share) -> Vec<u32> {
    let (i, j) = (a.party(), b.party());
    plus(&plus(&a.s1()[j], &b.s1()[i]), &a.s1()[3 - i - j])
}

/// A list that keeps the key of own at number i, and names strangers at the other numbers.
fn among_strangers(setting: &Setting, i: usize, own: usize) -> Setting {
    let mut other = setting.clone();
    other.links = Links::signed(Seeds::Fixed("attacks-nunatak/strangers"));
    (other.links.keys[i], other.links.secrets[i]) =
        (setting.links.keys[own].clone(), setting.links.secrets[own].clone());
    other
}

/// The peers know only the public key that they aim at, and take t0 = 0. In the control one peer is honest, and the
/// other changes the piece of rho that it opens.
#[test]
fn two_corrupt_peers_end_a_generation_under_a_foreign_key() {
    let foreign = generated(Seeds::Fixed("attacks-nunatak/peers/foreign"));
    let setting = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/peers/any"));
    let (mut ended, mut stopped) = (0, Vec::new());
    for v in 0..3 {
        let (share, _) = under_any_key(&setting, v, [(0, 0); 3], foreign[0].pk(), &[0; 1536]).unwrap();
        ended += usize::from(share.pk() == foreign[0].pk() && Party::from_share(&share).is_some());
        let Opened { mut run, sent, .. } = setting.opened([(0, 0); 3]);
        let sender = (v + 1) % 3;
        run.change(sender, |s| s.with_fault(if sender == ROLES.dealer { 6 } else { 5 }, v, 0));
        stopped.push(run.carried(sent).err());
    }
    report(
        "two corrupt peers",
        &format!("{ended} of 3 roles keep the foreign key"),
        "3 of 3 roles keep the foreign key",
    );
    report("one corrupt peer", &format!("{stopped:?}"), "[Some(Key), Some(Key), Some(Key)]");
}

/// V and W run on the true list. A process O runs at the number of C on a list of strangers, C signs the messages of
/// O as its own, and the strangers sign those of V and W toward O.
fn passed_off(
    setting: &Setting,
    o: &Setting,
    secret: Key,
    c: usize,
    signer: &Setting,
) -> Result<Vec<Share>, Abort> {
    let of = |i: usize| if i == c { o } else { setting };
    let [(s0, h0), (s1, h1), (s2, h2)] =
        [0, 1, 2].map(|i| if i == c { o.start_as(i, &secret, (7, 7)) } else { setting.start(i, (0, 0)) });
    let hello = [h0, h1, h2];
    let [(b0, m0), (b1, m1), (b2, m2)] = [(0, s0), (1, s1), (2, s2)].map(|(i, s)| of(i).bind(i, s, &hello));
    let messages = [m0, m1, m2];
    let mut after = [None, None, None];
    for (i, state) in [b0, b1, b2].into_iter().enumerate() {
        let by = |j: usize| {
            if i == c {
                o
            } else if j == c {
                signer
            } else {
                setting
            }
        };
        let to = |j| by(j).signed(j, &with_digest_of(j, &messages[j], &messages[i]));
        let signed = [0, 1, 2].map(|j| if j == i { Vec::new() } else { to(j) });
        after[i] = Some(of(i).checked(i, state, &signed)?);
    }
    let (run, sent) = Run::new(setting.job, after);
    run.carried(sent)
}

#[test]
fn a_corrupt_party_passes_off_the_messages_of_another_process() {
    let setting = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/peers/true"));
    let (v, c) = (0, 1);
    let mut outsider = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/peers/outsider"));
    outsider = among_strangers(&outsider, c, c);
    let shares = passed_off(&setting, &outsider, outsider.identity(c), c, &setting).unwrap();
    let mut hosts = Host::all(&shares, setting.seeds);
    let plan = hosts[v].party.plan(ROLES, 32);
    batch(&mut hosts, plan).unwrap();
    let mut approval = hosts[c].party.approve(ROLES, b"", b"approved by the outsider").unwrap();
    let ended = session(&mut hosts, ROLES, &mut approval, b"approved by the outsider", 1).unwrap();
    let signs =
        harness::stock::verifies(shares[v].pk(), b"", b"approved by the outsider", &ended.signature.unwrap());
    report("an outsider", &format!("signs as E2 beside V: {signs}"), "signs as E2 beside V: true");

    let mut second = among_strangers(&setting, c, v);
    second.seeds = Seeds::Fixed("attacks-nunatak/peers/second draw");
    let shares = passed_off(&setting, &second, setting.identity(v), c, &setting).unwrap();
    let whole = judge::signs(shares[v].pk(), &sum_of(&shares[v], &shares[c]));
    report(
        "V at two numbers",
        &format!("its two shares sign alone: {whole}"),
        "its two shares sign alone: true",
    );
    let refused = passed_off(&setting, &second, setting.identity(v), c, &second).err();
    report("with no signature of C", &format!("{refused:?}"), "Some(Mac)");
}

/// A twin of V starts on the seed and clock of V, on a list of strangers. They sign the recorded messages of round 1
/// toward it, and the network replays the later ones. In the first pass a hook lets round 1 take this list after the
/// seed has read the true one, so the twin draws as V does. In the second pass the hook changes nothing.
#[test]
fn a_twin_on_a_list_of_strangers() {
    let setting = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/peers/twin"));
    let (v, strangers) = (ROLES.second, among_strangers(&setting, ROLES.second, ROLES.second));
    for one_list in [false, true] {
        let [(s0, h0), (s1, h1), (s2, h2)] = [0, 1, 2].map(|i| setting.start(i, (0, 0)));
        let hello = [h0, h1, h2];
        let [(b0, m0), (b1, m1), (b2, m2)] =
            [(0, s0), (1, s1), (2, s2)].map(|(i, s)| setting.bind(i, s, &hello));
        let signed = [(0, m0), (1, m1), (2, m2)].map(|(i, m)| setting.signed(i, &m));
        let after = [(0, b0), (1, b1), (2, b2)].map(|(i, b)| Some(setting.checked(i, b, &signed).unwrap()));
        let (run, sent) = Run::new(setting.job, after);
        let (mut shares, record) = run.recorded(sent);

        let twin = if one_list { &strangers } else { &setting }.start(v, (0, 0)).0;
        let (state, own) = strangers.bind(v, twin.relisted(&strangers.links.keys), &hello);
        let to = |j| strangers.signed(j, &with_digest_of(j, &signed[j], &own));
        let toward = [0, 1, 2].map(|j| if j == v { Vec::new() } else { to(j) });
        let mut alone = [None, None, None];
        alone[v] = Some(strangers.checked(v, state, &toward).unwrap());
        let (run, sent) = Run::new(setting.job, alone);
        let replay = |step: usize, sent: &mut Sent| *sent = record[step - 2].clone();
        let outcome = match run.rest(sent, replay).and_then(|mut ended| ended[v].take().unwrap()) {
            Ok(twin) => {
                shares[v] = twin;
                let mut hosts = Host::all(&shares, setting.seeds);
                let plan = hosts[ROLES.first].party.plan(ROLES, 32);
                batch(&mut hosts, plan).unwrap();
                let message = b"approved for the key of the strangers";
                let mut approval = hosts[v].party.approve(ROLES, b"", message).unwrap();
                let sig = session(&mut hosts, ROLES, &mut approval, message, 1).unwrap().signature.unwrap();
                let signs = harness::stock::verifies(shares[ROLES.dealer].pk(), b"", message, &sig);
                format!("keeps a share, and its approval signs under the true key: {signs}")
            }
            Err(why) => format!("stops with {why:?}"),
        };
        let expected = match one_list {
            true => "stops with Mac",
            false => "keeps a share, and its approval signs under the true key: true",
        };
        report(&format!("the twin, one list at the start and in round 1 {one_list}"), &outcome, expected);
    }
}

/// Two identity keys of one holder differ as strings. The same key at two numbers is refused.
#[test]
fn one_holder_of_two_numbers() {
    let mut setting = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/peers/two numbers"));
    let Opened { run, sent, heard, .. } = setting.opened([(0, 0); 3]);
    let shares = run.carried(sent).unwrap();
    report(
        "two keys of one holder",
        judge::key(shares[2].pk(), Some(&sum_of(&shares[0], &shares[1]))),
        "key",
    );
    setting.links.keys[1] = setting.links.keys[0].clone();
    let input = keygen::relay(setting.job, 0, &heard.hello).unwrap().remove(2);
    let refused = setting.start(2, (0, 0)).0.bind(&input).err();
    report("one key at two numbers", &format!("{refused:?}"), "Some(Malformed)");
}

/// Each party has begun two runs on one list, which its caller names 0 and 1. The network joins each run of party 0
/// with the runs of the other name at the others. In the control each caller adds the name to the keys on which
/// it starts its party.
#[test]
fn the_network_picks_which_waiting_runs_meet() {
    let s = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/peers/waiting"));
    for named in [false, true] {
        let start = |i: usize, name: u64| {
            let mut on = s.clone();
            on.links.keys.iter_mut().for_each(|k| k.extend(vec![name as u8; named.into()]));
            on.start(i, (name, name))
        };
        let mut waiting = [0, 1, 2].map(|i| [0, 1].map(|name| Some(start(i, name))));
        let mut filed: [[Vec<u8>; 2]; 3] = Default::default();
        let mut join = |names: [usize; 3]| {
            let [(s0, h0), (s1, h1), (s2, h2)] = [0, 1, 2].map(|i| waiting[i][names[i]].take().unwrap());
            let inputs = keygen::relay(s.job, 0, &[h0, h1, h2])?;
            let [(b0, m0), (b1, m1), (b2, m2)] =
                [(0, s0), (1, s1), (2, s2)].map(|(i, state)| state.bind(&inputs[i]).unwrap());
            let signed = [(0, m0), (1, m1), (2, m2)].map(|(i, m)| s.signed(i, &m));
            let after = [s.checked(0, b0, &signed)?, s.checked(1, b1, &signed)?, s.checked(2, b2, &signed)?];
            let (run, sent) = Run::new(s.job, after.map(Some));
            for share in run.carried(sent)? {
                filed[share.party()][names[share.party()]] = share.pk().to_vec();
            }
            Ok::<(), Abort>(())
        };
        let ended = [join([0, 1, 1]), join([1, 0, 0])];
        let crossed = filed[0][0] != filed[1][0] && filed[0][0] == filed[1][1] && filed[1] == filed[2];
        let expected = if named { "[Err(Order), Err(Order)], false" } else { "[Ok(()), Ok(())], true" };
        let name = format!("name in the digest {named}; ends, and keys filed under crossed names");
        report(&name, &format!("{ended:?}, {crossed}"), expected);
    }
}

/// Party 0 imports another key than the two others. It meets the test of pk, and each of the others meets a value of
/// t and a keyed hash that were made on two keys.
#[test]
fn imports_of_two_keys_meet() {
    let seeds = Seeds::Fixed("attacks-nunatak/peers/two keys");
    let mut mixed = Setting::import(seeds);
    mixed.bytes[0] = split(&stock_key(Seeds::Fixed("attacks-nunatak/peers/other key")).1, seeds).remove(0);
    let at = |i: usize| {
        let Opened { mut run, sent, .. } = mixed.opened([(0, 0); 3]);
        (0..3).filter(|&j| j != i).for_each(|j| drop(run.remove(j)));
        run.round(&sent).err()
    };
    report(
        "imports of two keys, refusals in round 3 by party",
        &format!("{:?}", [0, 1, 2].map(at)),
        "[Some(Key), Some(Key), Some(Key)]",
    );
}
