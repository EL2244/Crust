//! What the plays on key generation share: a run whose messages the coordinator records and may change, and the
//! hashes of the specification by which a corrupt party forms its own keys and MACs.
#![allow(dead_code)]
use attacks_gyre_helped::algebra::{from_transform, solve};
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::judge::key;
use attacks_gyre_helped::world::{Keys, hand_off, request};
use gyre_helped::ext::kem_key;
use gyre_helped::field::{add, mul};
use gyre_helped::finish::Session;
use gyre_helped::hash::{Digest, bytes_of, digest, short, uniforms};
use gyre_helped::image::image;
use gyre_helped::key::{N1, N2, Public, SET};
use gyre_helped::keygen::{Committee, Party, Step, first_message, relay};
use gyre_helped::levels::{self, Form, Use};
use gyre_helped::links::{Linking, Links, route_first, route_second};
use gyre_helped::pack::{point, weights};
use gyre_helped::sign::formatted;
use gyre_helped::wire::{Abort, Reader, Writer};
use harness::seed::fixed;

/// The task of a run.
pub const TASK: [u8; 32] = [7; 32];

/// The lasting decapsulation seed of a machine.
pub fn lasting(machine: usize) -> [u8; 64] {
    fixed("lasting", machine as u64)
}

/// The fresh seed of a machine.
pub fn fresh(machine: usize) -> [u8; 32] {
    fixed("fresh", machine as u64)
}

/// The authentic keys of the named machines.
pub fn list(machines: &[usize]) -> Vec<Vec<u8>> {
    machines.iter().map(|&p| kem_key(&lasting(p))).collect()
}

/// The machines 0 to n - 1.
pub fn first(n: usize) -> Vec<usize> {
    (0..n).collect()
}

/// The shape as the hashes take it.
pub fn shape(c: &Committee) -> Vec<u8> {
    c.shape().iter().flat_map(|&x| (x as u32).to_le_bytes()).chain([u8::from(c.shared)]).collect()
}

/// The digest of all parties.
pub fn parties(keys: &[Vec<u8>]) -> Digest {
    digest(b"gyre-helped/parties", &[&keys.concat()])
}

/// The name of a run.
pub fn name(c: &Committee, keys: &[Vec<u8>]) -> Digest {
    digest(b"gyre-helped/keygen", &[&TASK, &shape(c), &parties(keys)])
}

/// A MAC under the label seal.
pub fn seal(
    key: &[u8; 32],
    name: &Digest,
    ends: (usize, usize),
    stage: u32,
    on: &Digest,
    body: &[u8],
) -> [u8; 32] {
    let [a, b, s] = [ends.0 as u32, ends.1 as u32, stage].map(u32::to_le_bytes);
    short(b"gyre-helped/seal", &[key, name, &a, &b, &s, on, body])
}

/// What a helper's last MAC to a holder covers beside kid.
pub fn handed(image: &[u8], (rho, t): (&[u8; 32], &[u32]), points: &[u32], masks: &[u32]) -> Vec<u8> {
    [image, rho, &bytes_of(t), &bytes_of(points), &bytes_of(masks)].concat()
}

/// A count and then that many lists.
pub fn read_lists(bytes: &[u8]) -> Vec<Vec<u32>> {
    let mut r = Reader::new(bytes);
    (0..r.number(2048).unwrap()).map(|_| r.list(1 << 26).unwrap()).collect()
}

/// The same, written.
pub fn write_lists(lists: &[Vec<u32>]) -> Vec<u8> {
    let mut w = Writer::new();
    w.number(lists.len());
    lists.iter().for_each(|l| w.values(l));
    w.finish()
}

/// Column by column, the value at x of the polynomial through the lists at the nodes.
pub fn columns_at(x: u32, nodes: &[u32], lists: &[&[u32]]) -> Vec<u32> {
    let w = &weights(nodes, &[x])[0];
    (0..lists[0].len()).map(|c| (0..w.len()).fold(0, |s, i| add(s, mul(w[i], lists[i][c])))).collect()
}

/// A change of a message to a party or of its reply. It sees the party and the step at which it takes the message.
pub type Change<'a> = &'a mut dyn FnMut(usize, Step, Vec<u8>) -> Vec<u8>;

/// No change.
pub fn same(_: usize, _: Step, bytes: Vec<u8>) -> Vec<u8> {
    bytes
}

/// What the coordinator records: for each party its steps, each with the message as delivered and the reply as sent.
pub type Record = Vec<Vec<(Step, Vec<u8>, Vec<u8>)>>;

/// The message and the reply of party p at the last time that it stood at a step.
pub fn at(record: &Record, p: usize, step: Step) -> (&[u8], &[u8]) {
    let x = record[p].iter().rfind(|x| x.0 == step).unwrap();
    (&x.1, &x.2)
}

/// The parties of a run on the named machines, in the order of the list.
pub fn start(c: &Committee, machines: &[usize]) -> Result<Vec<Party>, Abort> {
    let keys = list(machines);
    let party = |(p, &x): (usize, &usize)| Party::new(c, p, &TASK, keys.clone(), &lasting(x), &fresh(x));
    machines.iter().enumerate().map(party).collect()
}

/// Runs key generation to its end, or names the parties that refuse, with the step and reason of the last one.
pub fn drive(c: &Committee, parties: &mut [Party], message: Change, reply: Change) -> Result<Record, String> {
    let (mut due, mut record) = (first_message(c, &TASK), vec![Vec::new(); parties.len()]);
    loop {
        let (mut replies, mut refused, mut why) =
            (vec![Vec::new(); parties.len()], Vec::new(), String::new());
        for p in 0..parties.len() {
            if let Some(m) = due[p].take() {
                let step = parties[p].step();
                let m = message(p, step, m);
                match parties[p].round(&m) {
                    Ok(sent) => {
                        replies[p] = reply(p, step, sent.clone());
                        record[p].push((step, m, sent));
                    }
                    Err(e) => {
                        refused.push(p);
                        why = format!("at {step:?} ({e:?})");
                    }
                }
            }
        }
        if !refused.is_empty() {
            return Err(format!("parties {refused:?} refuse {why}"));
        }
        if replies[0].is_empty() {
            return Ok(record);
        }
        due = relay(c, &replies).unwrap();
    }
}

/// The keys of parties that are done.
pub fn keys_of(parties: &mut [Party]) -> Keys {
    let holders = parties.iter_mut().filter_map(|p| p.holder_key()).collect();
    let helpers = parties.iter_mut().filter_map(|p| p.helper_key()).collect();
    Keys { public: parties[0].take_public().unwrap(), holders, helpers }
}

/// The links of party p, formed again from two seeds and the two messages that it took.
pub fn links(
    p: usize,
    name: &Digest,
    keys: &[Vec<u8>],
    (own, seed): (&[u8; 64], &[u8; 32]),
    taken: [&[u8]; 2],
) -> Result<Links, Abort> {
    let private = short(b"gyre-helped/private", &[seed, own, name]);
    let mut linking = Linking::new(p, name, keys.to_vec(), own, seed, &private)?;
    linking.first()?;
    linking.second(taken[0])?;
    linking.third(taken[1])
}

/// The reply in which party p deals the given values, on its run keys with the helpers.
pub fn dealing(c: &Committee, p: usize, run: &[[u8; 32]], name: &Digest, values: &[u32]) -> Vec<u8> {
    let dealt = levels::deal(&Form::new(c.helpers, c.level, c.seeds(p)), run, name, p, values);
    let mut lists = vec![Vec::new(); c.parties()];
    for b in (0..c.helpers).filter(|&b| b != p) {
        lists[b] = dealt.points[b].clone();
        levels::pad(&run[b], name, Use::Pad, (p, b), &mut lists[b], true);
    }
    [vec![18], write_lists(&lists)].concat()
}

/// A helper's last reply in setting B: the head, its masked points, and the padded points of masks for each holder.
pub struct Last {
    pub rho: [u8; 32],
    pub t: Vec<u32>,
    pub digest: Digest,
    pub masked: Vec<u32>,
    pub sent: Vec<Vec<u32>>,
}

/// Reads the last reply of a helper.
pub fn last(c: &Committee, reply: &[u8]) -> Last {
    let mut r = Reader::new(&reply[1 + 32 * c.helpers..]);
    let (rho, t, digest) = (r.short().unwrap(), r.values(N2).unwrap(), r.digest().unwrap());
    let masked = r.values(c.handed()).unwrap();
    let sent = (0..c.holders).map(|_| (r.list(1 << 20).unwrap(), r.short().unwrap()).0).collect();
    Last { rho, t, digest, masked, sent }
}

/// Helper a's points of s1 and then of each sigma_i, from its last reply and its run keys with the named holders.
/// T points of its masks fix them, and fewer are read as if they did.
pub fn unmask(
    c: &Committee,
    a: usize,
    holders: &[usize],
    run: impl Fn(usize) -> [u8; 32],
    name: &Digest,
    reply: &[u8],
) -> Vec<u32> {
    let (seeds, last) = (levels::mask_seeds(c.holders, c.threshold, a), last(c, reply));
    let held = |&j: &usize| {
        if seeds.contains(&j) {
            return uniforms(&mut levels::stream(&run(j), name, Use::Mask, a, c.helpers + j), c.handed());
        }
        let mut sent = last.sent[j].clone();
        levels::pad(&run(j), name, Use::MaskPad, (a, c.helpers + j), &mut sent, false);
        sent
    };
    let (held, nodes): (Vec<_>, Vec<_>) = holders.iter().map(|j| (held(j), point(*j))).unzip();
    let mask = columns_at(0, &nodes, &Vec::from_iter(held.iter().map(|l| &l[..])));
    last.masked.iter().zip(mask).map(|(&x, y)| add(x, y)).collect()
}

/// The verdict on equations in the transform of s1, which elimination alone solves.
pub fn by_elimination(pk: &[u8], rows: Vec<Vec<u32>>) -> &'static str {
    if rows.iter().flatten().all(|&v| v == 0) {
        return "all equations read 0 = 0";
    }
    // With zeros on the right the system always fits, so it fails by its rank alone.
    let bare = rows.iter().map(|r| [&r[..N1], &[0]].concat()).collect();
    match solve(rows, N1) {
        Some(hat) => key(pk, &from_transform(&hat.concat())),
        None if solve(bare, N1).is_some() => "the equations do not fit each other",
        None => "the rank is below 1,280",
    }
}

/// A test signature on a dealt batch with an honest coordinator, in which each holder follows the crate on its key
/// file.
pub fn test_signature(keys: &Keys, set: &[u32]) -> &'static str {
    test_signature_on(keys, set, |_| &keys.public)
}

/// The same, where data(j) gives the public data as the build of holder j holds them.
pub fn test_signature_on<'a>(keys: &Keys, set: &[u32], data: impl Fn(usize) -> &'a Public) -> &'static str {
    let (public, mut batch) = (&keys.public, keys.dealt_batch("test", 60));
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    let (all, m) = (Vec::from_iter(0..public.helpers() as u32), formatted(b"", b"test").unwrap());
    for g in 0..60 {
        let request = request(&mut signers, g, set, 1, &all);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let (mut s, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
        let r1 = round(&mut signers, set, |p| p.round1_among(data(p.me()), set, &m, &one)).unwrap();
        let two = s.round_two(&r1).unwrap();
        let r2 = round(&mut signers, set, |p| p.round2(data(p.me()), &two)).unwrap();
        if let Ok(three) = s.round_three(public, &r2) {
            let r3 = round(&mut signers, set, |p| p.round3(data(p.me()), &three)).unwrap();
            let good =
                s.finish(public, &r3).is_ok_and(|x| harness::stock::verifies(public.pk(), b"", b"test", &x));
            return if good { "signs" } else { "fails" };
        }
    }
    "fails"
}

/// A stock key of the adversary's own: rho, s1 and the whole t.
pub fn own_key() -> ([u8; 32], Vec<u32>, Vec<u32>) {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[1; 32], &mut pk, &mut sk));
    let parts = mldsa::encode::sk_decode(SET, &sk);
    let s1 = parts.s1[..5].concat();
    let image = gyre_helped::shows::apply(&mldsa::PublicKey::expand(SET, &pk).unwrap().a, &s1);
    (parts.rho, s1[..N1].to_vec(), (0..N2).map(|c| add(image[c], parts.s2[c / 256][c % 256])).collect())
}

/// A second run in setting B, on a task and seeds of its own, whose helpers are all corrupt. The helpers make the
/// links, skip all else, and send each holder rho, t and 64 bytes of their choice, under MACs on the kid that they
/// name, or else on the kid that a holder forms. They hand out zeros as masked points, so the shares fit no key. It
/// gives the holders.
pub fn unfit_run(
    c: &Committee,
    machines: &[usize],
    (rho, t): (&[u8; 32], &[u32]),
    sent: &Digest,
    kid: Option<Digest>,
) -> Result<Vec<Party>, Abort> {
    let (m, keys) = (c.helpers, list(machines));
    let (task, seed) = ([8; 32], |x: usize| fixed("second run", x as u64));
    let name = digest(b"gyre-helped/keygen", &[&task, &shape(c), &parties(&keys)]);
    let holder = |p: usize| Party::new(c, p, &task, keys.clone(), &lasting(machines[p]), &seed(machines[p]));
    let mut holders = (m..c.parties()).map(holder).collect::<Result<Vec<_>, _>>()?;
    let linking = |a: usize| Linking::new(a, &name, keys.clone(), &lasting(machines[a]), &[3; 32], &[4; 32]);
    let mut helpers = (0..m).map(linking).collect::<Result<Vec<_>, _>>()?;
    let mut ask = |to: &[Vec<u8>]| -> Result<Vec<Vec<u8>>, Abort> {
        holders.iter_mut().zip(to).map(|(h, message)| Ok(h.round(message)?[1..].to_vec())).collect()
    };
    let one: Vec<_> = helpers.iter_mut().map(|l| l.first().unwrap()).collect();
    let to = route_first(&[one, ask(&vec![task.to_vec(); c.holders])?].concat(), 0)?;
    let two: Vec<_> = (0..m).map(|a| helpers[a].second(&to[a]).unwrap()).collect();
    let to = route_second(&[two, ask(&to[m..])?].concat(), 0)?;
    let links: Vec<Links> = (0..m).map(|a| helpers[a].third(&to[a]).unwrap()).collect();
    ask(&to[m..])?;
    let public = Public::new(rho, t, &[0; 64], c.shape()).unwrap();
    let kid = kid.unwrap_or(digest(b"gyre-helped/kid", &[&name, sent, &shape(c), public.pk()]));
    for j in 0..c.holders {
        let mut w = Writer::new();
        w.bytes(rho);
        w.values(t);
        w.bytes(sent);
        for a in 0..m {
            let seeded = levels::mask_seeds(c.holders, c.threshold, a).contains(&j);
            let (points, masks) = (vec![0; c.handed()], vec![0; if seeded { 0 } else { c.handed() }]);
            let body = handed(&image(&public), (rho, t), &points, &masks);
            w.values(&points);
            w.values(&masks);
            w.bytes(&seal(&links[a].lasting[m + j], &name, (a, m + j), 3, &kid, &body));
        }
        holders[j].round(&w.finish())?;
    }
    Ok(holders)
}
