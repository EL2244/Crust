//! Coins that return, known sources, and lasting keys that are read later.
use crate::{FORMS, batch, gain, made, pke};
use attacks_moulin_majority::algebra::{centred, minus, plus, solve, through, values};
use attacks_moulin_majority::desk::{At, End, Record, Session, close, open, phase, run, wrap};
use attacks_moulin_majority::world::{Draw, World, forges, life};
use attacks_moulin_majority::{framed, play};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::{LEN_K, LEN_L, inverse_ntt, ntt};
use moulin_core::gauss::{sample, widths::WIDE_MASK};
use moulin_core::hash::{g_under, prf};
use moulin_core::pack::len;
use moulin_core::secret::Secret;
use moulin_majority::channel::{Channel, empty, source};
use moulin_majority::committee::{SHARE, Share, Shared, Task};
use moulin_majority::coordinator::{Keying, Turn};
use moulin_majority::deal::Deal;
use moulin_majority::keygen::KeyGen;
use moulin_majority::pairs::Greeting;
use moulin_majority::prepare::Outputs;
use moulin_majority::sealed::{HASH, Source, follow_keygen};
use moulin_majority::suite::{
    DEAL, DRAW, FOR_KEM, FOR_WIDE, PAIR, POINT, SEALED_COINS, SEALED_SEED, VIEW_STREAM,
};
use moulin_majority::wire::{Landed, TAG};
use moulin_majority::{Step, ext};

/// The pair key of two places, lower first, from the secret and the ciphertext that each made.
pub fn pair_key(task: &Task, ends: [usize; 2], secrets: [&[u8; 32]; 2], sent: [&[u8]; 2]) -> [u8; 64] {
    let (part, context) = (ends.map(|i| task.group.part(i)), task.context());
    let half =
        |k: usize| prf(secrets[k], PAIR, &[&part[k], &part[1 - k], &context, sent[0], sent[1]]).bytes::<64>();
    std::array::from_fn(|n| half(0)[n] ^ half(1)[n])
}

/// The channel of a place with run keys, from pair keys by place.
fn keyed(record: &Record, place: usize, keys: Vec<u8>) -> Channel {
    let mut ch = Channel::new(record.session.task.group.clone(), place, Secret::new(keys));
    ch.session = record.rid();
    ch.derive_session_keys();
    ch
}

/// The outputs of a place in a recorded batch of 4, from its pair keys.
fn outputs(record: &Record, on: &Shared, place: usize, keys: Vec<u8>) -> Outputs {
    record
        .outputs(&on.key, place, &[0; 64 * 8], &keyed(record, place, keys).session_keys())
        .unwrap_or_default()
}

/// Its share of s.
pub fn from_pair_keys(record: &Record, on: &Shared, place: usize, keys: Vec<u8>) -> Vec<Fp> {
    let (mask, loaded) = (outputs(record, on, place, keys).mask, record.loaded(place));
    if mask.is_empty() { loaded } else { plus(&loaded, &mask) }
}

/// The sum mod P of round 24 plus the wide masks under these keys.
pub fn wide_sum(record: &Record, keys: &[Vec<u8>]) -> Vec<Fp> {
    let mut sum = values::<Fp>(&record.rounds[23].reply.common, 0, LEN_L + 21);
    for key in keys {
        let wide =
            sample([0, 1, 2, 3].map(|j| g_under(key, DRAW, &[b"wide", &[j, 0]])), WIDE_MASK, LEN_L + 21);
        sum.iter_mut().zip(wide.iter()).for_each(|(x, &y)| *x = *x + Fp::from_i64(y));
    }
    sum
}

/// What follows in key generation from known source bytes under a hedge of zeros: the coins of the k-th ciphertext, and
/// the key of the wide masks.
struct Known {
    seeds: [[u8; 64]; 3],
    secret: Option<Vec<u8>>,
}

impl Known {
    fn of(w: &World, task: &Task, own: &[u8], i: usize, draw: Draw) -> Self {
        let seeds = [0, 1, 2].map(|k| prf(&[0; 64], "hedge", &[&w.known_source(i, draw, k)]).bytes());
        let drawn = Source::new(&w.known_source(i, draw, 0), &[0; 64], 0).draw(task.group.kind, false, own);
        Self { seeds, secret: task.sealed.then(|| drawn[64..].to_vec()) }
    }

    fn coins(&self, task: &Task, i: usize, j: usize, key: &[u8]) -> [u8; 32] {
        let ([from, to], k) = ([i, j].map(|x| task.group.number(x)), j - usize::from(j > i));
        match &self.secret {
            Some(secret) => prf(secret, SEALED_COINS, &[&task.write(), &from, &to, key]).bytes(),
            None => source(&self.seeds[0], FOR_KEM).bytes::<128>()[32 * k..][..32].try_into().unwrap(),
        }
    }

    fn wide(&self, record: &Record, i: usize) -> Vec<u8> {
        let number = record.session.task.group.number(i);
        let derived =
            |secret: &Vec<u8>| prf(secret, SEALED_SEED, &[&record.rounds[23].view, &number]).bytes();
        source(&self.secret.as_ref().map_or(self.seeds[2], derived), FOR_WIDE).bytes::<64>().to_vec()
    }
}

/// A key at 3 of 3 whose first parties have known sources, with a hedge of zeros or a secret one.
fn known(sealed: bool, count: usize, hedged: bool) -> (World, Shared, Record, Vec<Known>) {
    let mut w = World::new("known sources", 3, sealed);
    (0..count).filter(|_| !hedged).for_each(|i| w.zero_hedge(i));
    let (on, ran, draw) = made(&w, 3, 3);
    let one = |i: usize| Known::of(&w, &ran.record.session.task, on.committee.key(i as u8 + 1), i, draw);
    let known = (0..count).map(one).collect();
    (w, on, ran.record, known)
}

#[test]
fn known_sources() {
    for (sealed, form) in FORMS {
        for (hedged, hedge) in [(false, "no hedge"), (true, "a hedge")] {
            let (w, on, record, at) = known(sealed, 2, hedged);
            let task = &record.session.task;
            w.corrupt(2);
            let made = [0, 1].map(|i| (i, on.committee.key(2 - i as u8)));
            let [a, b] =
                made.map(|(i, key)| ext::encapsulate(key, &at[i].coins(task, i, 1 - i, key)).unwrap());
            let key = pair_key(task, [0, 1], [&a.1, &b.1], [&a.0, &b.0]);
            let keys = [&[0; 64], &key[..], &w.inside(2).share.unwrap().pair_keys[..64]].concat();
            let later = batch(&w, &on, 0, &[1, 2, 3], 4, &[life(0); 3]);
            let share = from_pair_keys(&later.record, &on, 0, keys);
            let name = format!("known sources at both ends of a pair, 1 corrupt, {hedge}, {form}");
            play(&name, gain(w.forges_from(&on, &[(1, share)], &[2])), gain(!hedged));
        }
        for (count, hedged, name) in
            [(3, false, "all, no hedge"), (2, false, "all but one, no hedge"), (3, true, "all, a hedge")]
        {
            let (_, on, record, at) = known(sealed, count, hedged);
            let s1 = wide_sum(&record, &Vec::from_iter((0..count).map(|i| at[i].wide(&record, i))));
            let name = format!("wide masks from known sources at {name}, nobody corrupt, {form}");
            play(&name, gain(forges(on.key.bytes(), &s1)), gain(count == 3 && !hedged));
        }
    }
}

/// The coordinator alone runs key generation with party 1. It replaces the ciphertexts to it, takes the secrets of those
/// from it from the known source, and plays the other two parties on the crate's code.
fn impostors(sealed: bool, hedged: bool) -> String {
    let mut w = World::new("impostors", 3, sealed);
    if !hedged {
        w.zero_hedge(0);
    }
    let committee = w.committee(3, 0..3);
    let session = Session::keygen(&w, &committee, 0);
    let (task, group, all) = (&session.task, &session.task.group, [0, 1, 2]);
    w.approve_run(0);
    let (mut party, first) = session.start(&w, 0, life(0)).unwrap();
    let (known, mut wire, mut keys) =
        (Known::of(&w, task, committee.key(1), 0, life(0)), vec![first], Vec::new());
    for j in [1, 2] {
        let (sent, secret) = ext::encapsulate(committee.key(1), &[j as u8; 32]).unwrap();
        let key = committee.key(j as u8 + 1);
        let (got, guessed) = ext::encapsulate(key, &known.coins(task, 0, j, key)).unwrap();
        keys.push([&pair_key(task, [0, j], [&guessed, &secret], [&got, &sent])[..], &[5; 128]].concat());
        wire.push([&[j as u8; 64], &sent[..], &sent[..]].concat());
    }
    let (mut desk, mut view) = (Keying::KeyGen(Box::new(follow_keygen(&committee, sealed).0)), [0; 64]);
    let (mut played, mut shares): (Vec<KeyGen>, Vec<Share>) = (Vec::new(), Vec::new());
    for r in 1.. {
        let read = |i| {
            if sealed && r >= 3 {
                open(VIEW_STREAM, &view, group, &all, &wire, i, false)
            } else {
                Some(wire[i].clone())
            }
        };
        let Some(sent) = all.map(read).into_iter().collect::<Option<Vec<_>>>() else {
            return format!("the message of round {r} stays shut");
        };
        let sent = Vec::from_iter(sent.into_iter().map(Some));
        let relayed =
            if let Keying::KeyGen(follower) = &desk { Keying::relay(&follower.ch, &sent).ok() } else { None };
        let inner = match desk.round(&sent) {
            Ok(Turn::Reply(inner) | Turn::Done(_, inner)) => inner,
            Err(_) => relayed.unwrap(),
        };
        let outer = wrap(task, group, r, inner.clone(), &wire, &mut view);
        match party.round(&outer.to(0)) {
            Err(abort) => return End::Party(r, 0, abort).told(),
            Ok(message) => wire[0] = message,
        }
        if r == 28 {
            break;
        }
        for j in [1, 2] {
            let message = if r == 1 {
                let mut ch = Channel::new(group.clone(), j, Secret::new(keys[j - 1].clone()));
                (ch.session, ch.view, ch.round) = (task.session(&inner.common), view, 2);
                ch.derive_session_keys();
                let (impostor, message) = KeyGen::on_keys(&committee, ch);
                played.push(impostor);
                message
            } else {
                played[j - 1].ch.tail =
                    outer.private[j][outer.private[j].len() - if sealed { 3 * HASH } else { 0 }..].to_vec();
                match played[j - 1].round(&inner.to(j), &[j as u8; 64]).unwrap() {
                    Step::Send(message) => message,
                    Step::Done(share, message) => {
                        shares.push(share);
                        message
                    }
                }
            };
            wire[j] = close(task, &played[j - 1].ch, r + 1, &message);
        }
    }
    let s1 = through(&[2, 3], &[&shares[0].mod_q[..], &shares[1].mod_q[..]], 0);
    let signs = forges(w.holds(0).unwrap().key.bytes(), &s1);
    format!(
        "party 1 reports a key, under which the coordinator {}",
        if signs { "signs alone" } else { "cannot sign" }
    )
}

#[test]
fn a_known_source_at_one_party() {
    for (sealed, form) in FORMS {
        let stops =
            if sealed { "the message of round 3 stays shut" } else { "place 0 stops at reply 3 (FalseTag)" };
        for (hedged, hedge, due) in [
            (false, "no hedge", "party 1 reports a key, under which the coordinator signs alone"),
            (true, "a hedge", stops),
        ] {
            play(
                &format!("changed ciphertexts, nobody corrupt, {hedge}, {form}"),
                impostors(sealed, hedged),
                due,
            );
        }
    }
}

/// The values of the second deal of a resharing that an old party dealt to a new one, from the run key of the two.
fn dealt(record: &Record, key: &[u8], dealer: usize, to: usize) -> Vec<Fp> {
    let (round, group) = (&record.rounds[1], &record.session.task.group);
    let (field, mut keys) = (&round.fields[1], vec![0; 64 * group.partners(to).len()]);
    keys[64 * dealer..64 * (dealer + 1)].copy_from_slice(key);
    let (ch, count) = (Channel::replay(group.clone(), to, &keys), field.entry[0][0].count);
    let sent = field.to[dealer].iter().position(|&j| j == to);
    let piece = |k| values(&round.entry(1, dealer), k * len(&field.entry[0]), count);
    let (mut points, label) =
        (sent.map_or(vec![Fp::ZERO; count], piece), if sent.is_some() { DEAL } else { POINT });
    ch.draw(label, &Deal::name(true), &[[dealer, to]], sent.is_none(), count, &mut points, &[0]);
    points
}

/// A dealer's values at 0 in that deal, from its channel.
fn own_part(ch: &Channel) -> Vec<Fp> {
    Deal { kept: true, counts: [SHARE + 16, LEN_L + 32] }.send(ch).0.0.to_vec()
}

/// The key from the sum of round 4 among three old parties, and the parts of dealers 1 and 3 in the mask. Dealer 2 weighs
/// 1 and 2 on each two coefficients, so 2 s_(2i) - s_(2i+1) is known, and t fixes the rest.
fn key_from_parts(on: &Shared, sum: &[Fp], one: &[Fp], three: &[Fp]) -> bool {
    let at = |n: usize| {
        sum[n] + one[n / 2] + if n.is_multiple_of(2) { three[n / 2] } else { Fp::small(3) * three[n / 2] }
    };
    let known = Vec::from_iter(
        (0..1_408).map(|i| Fq::from_i64(centred(at(2 * i) + at(2 * i) - at(2 * i + 1)) % (1 << 40))),
    );
    let image = |entries: &[(usize, Fq)]| {
        let mut x = vec![Fq::ZERO; LEN_L];
        entries.iter().for_each(|&(i, e)| x[i] = e);
        let y = on.key.matrix().times(&x);
        Vec::from_iter((0..LEN_K / 2).map(|k| y[2 * k] + y[2 * k] - y[2 * k + 1]))
    };
    let columns = Vec::from_iter((0..640).map(|i| image(&[(2 * i, Fq::ONE), (2 * i + 1, Fq::from_i64(2))])));
    let (t, fixed) = (on.key.t(), image(&Vec::from_iter((0..640).map(|i| (2 * i + 1, -known[i])))));
    let right = |k: usize| t[2 * k] + t[2 * k] - t[2 * k + 1] - fixed[k] - known[640 + k];
    let rows = (0..LEN_K / 2).map(|k| columns.iter().map(|c| c[k]).chain([right(k)]).collect());
    let s1 = |even: Vec<Fq>| Vec::from_iter((0..640).flat_map(|i| [even[i], even[i] + even[i] - known[i]]));
    solve(rows.collect()).1.is_some_and(|even| forges(on.key.bytes(), &s1(even)))
}

/// A resharing toward a first target ends after round 1, where corrupt new party 2 reads the coins of old party 1. The
/// source of this party repeats toward a second target, where new party 2 is honest and new party 3 corrupt. The
/// coordinator replaces the ciphertext and the tag from new party 2, so the old parties open their sum.
fn returned_coins(sealed: bool, repeats: bool) -> String {
    let w = World::new("returned coins", 9, sealed);
    [2, 4, 8].into_iter().for_each(|c| w.corrupt(c));
    let (on, ..) = made(&w, 3, 3);
    let toward = |new, hold| {
        let mut session = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, new..new + 3), new);
        session.hold = Some(hold);
        session
    };
    let first = run(&w, &toward(3, 1), &[life(0); 6], &mut |_, _| {});
    let coins = pke::coins(&w.inside(4).kem, &first.record.rounds[0].entry(1, 0)[1_568..3_136]);
    let (session, draws) =
        (toward(6, 3), [life(u64::from(!repeats)), life(1), life(1), life(1), life(1), life(1)]);
    let (sent, secret) = ext::encapsulate(on.committee.key(1), &[1; 32]).unwrap();
    let mut ran = run(&w, &session, &draws, &mut |record, at| {
        if let (At::Reply(reply), 1) = (at, record.rounds.len()) {
            reply.private[0][1_568..3_136].copy_from_slice(&sent);
        }
    });
    let (got, guessed) = ext::encapsulate(w.committee(3, 6..9).key(2), &coins).unwrap();
    if got[..] != ran.record.rounds[0].entry(1, 0)[1_568..3_136] {
        return "the coins do not return".into();
    }
    let (record, mut keys) = (&ran.record, vec![0; 64 * 6]);
    keys[..64].copy_from_slice(&pair_key(&session.task, [0, 4], [&guessed, &secret], [&got, &sent]));
    let (mut two, mut reply) = (keyed(record, 4, keys), record.rounds[2].reply.clone());
    two.view = record.rounds[2].view;
    reply.private[0][3 * TAG..4 * TAG].copy_from_slice(&two.tag(b"dealt", 4, 0, &[]));
    let terms = (0..3).map(|i| values::<Fp>(&ran.processes[i].round(&reply.to(i)).unwrap(), 0, SHARE + 16));
    let sum = terms.reduce(|a, b| plus(&a, &b)).unwrap();
    let three = record.channel(&w, 5, life(1));
    let points = [(two, 4), (three, 5)].map(|(ch, to)| dealt(record, &ch.session_keys()[..64], 0, to));
    let forged =
        key_from_parts(&on, &sum, &through(&[2, 3], &points, 0), &own_part(&record.channel(&w, 2, life(1))));
    gain(forged).into()
}

#[test]
fn coins_that_return() {
    for (sealed, repeats, name, due) in [
        (false, true, "one repeat, no layer", "a forgery"),
        (false, false, "no repeat, no layer", "the coins do not return"),
        (true, true, "one repeat, sealed", "the coins do not return"),
    ] {
        play(&format!("coins read at a first target, {name}"), returned_coins(sealed, repeats), due);
    }
}

/// After a sealed resharing old party 1 erases its share. It is read while it keeps its KEM key and hedge.
#[test]
fn an_old_party_that_is_read_later() {
    for (supplied, name) in [(true, "its draw was supplied"), (false, "its draw stays secret")] {
        let w = World::new("read later", 6, true);
        w.corrupt(2);
        let ((on, ..), to) = (made(&w, 3, 3), w.committee(3, 3..6));
        let session = Session::reshare(&w, &on, 0, &[1, 2, 3], &to, 3);
        let (ran, task) = (run(&w, &session, &[life(0); 6], &mut |_, _| {}), &session.task);
        w.write_disk(0, None);
        w.corrupt(0);
        let (read, bytes) = (w.inside(0), if supplied { w.known_source(0, life(0), 0) } else { [0; 64] });
        let drawn = Source::new(&bytes, &read.hedge, 0).draw(task.group.kind, false, on.committee.key(1));
        let (mut ch, greeting, first) =
            Greeting::sealed(task, &on.committee, &to, false, &read.kem, empty(), &drawn).unwrap();
        let landed = Landed::cut(first.0, &task.group, 0, &ran.record.rounds[0].reply.to(0)).unwrap();
        ch.session = ran.record.rid();
        greeting.finish(&mut ch, task, &landed).unwrap();
        let sum = values(&ran.record.rounds[3].reply.common, 0, SHARE + 16);
        let forged =
            key_from_parts(&on, &sum, &own_part(&ch), &own_part(&ran.record.channel(&w, 2, life(0))));
        play(
            &format!("KEM key and hedge of an old party, beside 1 corrupt, {name}"),
            gain(forged),
            gain(supplied),
        );
    }
}

fn erase_points(share: &mut Share) {
    share.mod_p.fill(Fp::ZERO);
    share.mod_q.fill(Fq::ZERO);
}

fn erase_all(share: &mut Share) {
    erase_points(share);
    share.pair_keys.fill(0);
}

/// x / c in R_q, polynomial by polynomial.
fn over(x: &[Fq], c: &[i64; 256]) -> Vec<Fq> {
    let mut c = c.map(Fq::from_i64);
    ntt(&mut c);
    let mut x = x.to_vec();
    for poly in x.chunks_mut(256) {
        ntt(poly);
        poly.iter_mut().zip(&c).for_each(|(x, c)| *x = *x * c.inv());
        inverse_ntt(poly);
    }
    x
}

/// A batch at 3 of 5 signs once. All parties then erase their points, and all else but one kind of state (hedges stay
/// with KEM keys). The first parties are read, and the adversary tries each way on what it finds.
fn outlived(sealed: bool, kept: &str, read: usize) -> String {
    let (w, m) = (World::new("outlives", 5, sealed), framed(b"one"));
    let (on, made, _) = made(&w, 3, 5);
    let mut ran = batch(&w, &on, 0, &[1, 2, 3], 4, &[life(0); 3]);
    let End::Batch(desk) = &mut ran.end else { panic!() };
    w.approve(&[0, 1, 2], &m);
    let signs = |k: u8| (k, phase(&mut ran.processes, desk, &[k], &m, &mut |_, _| {}));
    let (k, signed) = (0..4).map(signs).find(|x| !x.1.signatures.is_empty()).unwrap();
    (0..5).for_each(|i| w.change_disk(i, if kept == "pair keys" { erase_points } else { erase_all }));
    (0..5).filter(|_| kept != "KEM keys").for_each(|i| w.erase_keys(i));
    ran.processes.retain(|_| kept == "a ready batch");
    (0..read).for_each(|i| w.corrupt(i));
    let held = ran.processes.iter_mut().take(2).map(|p| p.batch_inside().s1.to_vec());
    let (held, c) =
        (Vec::from_iter(held), moulin_core::fips::ball(signed.signatures[0][..48].try_into().unwrap()));
    let stored = [0, 1].map(|i| w.inside(i).share.unwrap().pair_keys[..192].to_vec());
    let mut opened = [vec![0; 192], vec![0; 192]];
    for [i, j] in [[0, 1], [0, 2], [1, 2]].into_iter().filter(|pair| pair[1] < read) {
        let sent = [(i, j - 1), (j, i)]
            .map(|(x, k)| made.record.rounds[0].entry(1, x)[1_568 * k..][..1_568].to_vec());
        let open = |x: usize, k: usize| ext::decapsulate(&w.inside(x).kem, sent[k][..].try_into().unwrap());
        let key =
            pair_key(&made.record.session.task, [i, j], [&open(j, 0), &open(i, 1)], [&sent[0], &sent[1]]);
        for (x, y) in [(i, j), (j, i)].into_iter().filter(|x| x.0 < 2) {
            opened[x][64 * y..64 * (y + 1)].copy_from_slice(&key);
        }
    }
    let spent = |i: usize, keys: Vec<u8>| {
        let made = outputs(&ran.record, &on, i, keys).attempts.into_iter().nth(k as usize).flatten();
        let nonce = made.map_or(vec![Fq::ZERO; LEN_L], |made| made.mask_q.to_vec());
        over(&minus(&values(&signed.rounds[5].sent[i], 0, LEN_L), &nonce), &c)
    };
    let mut ways = Vec::from_iter(
        (!held.is_empty() && forges(on.key.bytes(), &through(&[1, 2], &held, 0))).then_some("the batch"),
    );
    for keys in [stored, opened] {
        let loads = [0, 1].map(|i| from_pair_keys(&ran.record, &on, i, keys[i].clone()));
        ways.extend(forges(on.key.bytes(), &through(&[1, 2], &loads, 0)).then_some("the mask of the key"));
        let nonces = [0, 1].map(|i| spent(i, keys[i].clone()));
        ways.extend(forges(on.key.bytes(), &through(&[1, 2], &nonces, 0)).then_some("the spent nonce"));
    }
    if ways.is_empty() { "no forgery".into() } else { format!("a forgery by {}", ways.join(" and by ")) }
}

#[test]
fn what_outlives_a_share() {
    let both = "a forgery by the mask of the key and by the spent nonce";
    for (sealed, form) in FORMS {
        for (kept, read, due) in [
            ("pair keys", 2, both),
            ("a ready batch", 2, "a forgery by the batch"),
            ("KEM keys", 3, both),
            ("KEM keys", 2, "no forgery"),
            ("nothing", 3, "no forgery"),
        ] {
            let name = format!("{read} of 5 read after their shares have gone, {kept} kept, {form}");
            play(&name, outlived(sealed, kept, read), due);
        }
    }
}
