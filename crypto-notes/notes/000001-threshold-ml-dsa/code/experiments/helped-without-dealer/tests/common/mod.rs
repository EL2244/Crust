//! Key generation, pools and signatures in each form, by the calls that a build with no feature has.
use glaze_helped::ahead::Shape;
use glaze_helped::key::{Group, Outside, Store};
use glaze_helped::keygen::{KeyGen, Next, Relay};
use glaze_helped::rows::Plan;
use glaze_helped::session::Approval;
use glaze_helped::{Abort, Layout, keygen};
use harness::meter::{Silence, all};
use harness::seed::Seeds;
use harness::vectors::read as lines_of;
use harness::{Meter, Phase, To, hex};
use std::sync::Arc;

pub const CTX: &[u8] = b"vectors";
pub const MSG: &[u8] = b"a message";

/// Named values of a run.
pub type Lines = Vec<(&'static str, Vec<u8>)>;
/// A value, or the step that ended the run, with the place of the first party that gave no reply and its reason.
pub type End<T> = Result<T, String>;

/// A generated key: the group as a verifier reads it, the stores, the did of the description, and the kid under which
/// each party filed its string.
pub struct Made {
    pub group: Arc<Group>,
    pub stores: Vec<Store>,
    pub did: [u8; 64],
    pub filed: Vec<[u8; 64]>,
}

fn sent<T>(step: &str, replies: Vec<Result<T, Silence<Abort>>>) -> End<Vec<T>> {
    all(replies).map_err(|(place, why)| format!("{step}, {place}, {why:?}"))
}

/// What a coordinator or a verifier gives.
fn read<T>(out: Result<T, Abort>) -> End<T> {
    out.map_err(|why| format!("coordinator, {why:?}"))
}

/// Work ahead of the message at these pools.
fn early<'a, P: 'a>(
    mut pools: impl Iterator<Item = &'a mut P>,
    work: impl Fn(&mut P) -> Result<(), Abort>,
) -> End<()> {
    pools.try_for_each(work).map_err(|why| format!("ahead, {why:?}"))
}

fn own<P>(p: &mut Option<P>) -> Result<&mut P, Abort> {
    p.as_mut().ok_or(Abort::Refused)
}

/// A run of key generation.
pub fn generate(meter: &mut Meter, plan: &Plan, seeds: Seeds, run: u64) -> End<Made> {
    assert!(helped_without_dealer::bare(), "run this crate alone, since another one turns a feature on");
    let everyone = Vec::from_iter(0..plan.row().base.n);
    let lasting: Vec<[u8; 64]> = everyone.iter().map(|&i| seeds.get("party", i, 0)).collect();
    let keys = Vec::from_iter(lasting.iter().map(keygen::enrol));
    let description = keygen::describe(plan, &keys).expect("a description");
    let (did, mut relay) = (keygen::digest(&description), Relay::new(&description).expect("a relay"));
    meter.begin(Phase::Keygen);
    let moves = meter.round_by_value(&everyone, lasting, To::All(&[]), |i, own, _| {
        KeyGen::start(&own, &did, i, &description, &seeds.get("run", i, run))
    });
    let (mut runs, mut out): (Vec<_>, Vec<_>) = sent("start", moves)?.into_iter().unzip();
    for _ in 0..3 {
        let replies = read(relay.round(&out))?;
        let moves =
            meter.round_by_value(&everyone, runs, To::Each(&replies), |_, k, m| match k.reply(m)? {
                Next::Send(k, out) => Ok((*k, out)),
                Next::Certify(..) => Err(Abort::Refused),
            });
        (runs, out) = sent("reply", moves)?.into_iter().unzip();
    }
    let replies = read(relay.round(&out))?;
    let moves = meter.round_by_value(&everyone, runs, To::Each(&replies), |_, k, m| match k.reply(m)? {
        Next::Certify(record, string, out) => Ok(((record, string), out)),
        Next::Send(..) => Err(Abort::Refused),
    });
    let (disks, out): (Vec<_>, Vec<_>) = sent("certify", moves)?.into_iter().unzip();
    let filed = Vec::from_iter(disks.iter().map(|d| keygen::named(&description, &d.1).expect("a name").1));
    let (record, replies) = (disks[0].0.clone(), read(relay.round(&out))?);
    let loads = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (_, string), m| {
        keygen::load(&description, (&filed[i], i), &string, m)
    });
    let stores = sent("load", loads)?;
    assert!(filed.iter().all(|kid| *kid == filed[0]), "all load one key");
    let group = read(keygen::verify(&description, &filed[0], &record, &replies[0]))?;
    Ok(Made { group: Arc::new(group), stores, did, filed })
}

/// The first run of key generation that passes.
pub fn generated(meter: &mut Meter, plan: &Plan, seeds: Seeds) -> Made {
    (0..8).find_map(|run| generate(meter, plan, seeds, run).ok()).expect("a key")
}

/// A line of a file of vectors.
pub fn stored(file: &str, name: &str) -> String {
    let lines = lines_of(format!("{}/../../glaze/helped/vectors/{file}.txt", env!("CARGO_MANIFEST_DIR")));
    lines.into_iter().find(|line| line.0 == name).unwrap_or_else(|| panic!("{file}: no line {name}")).1
}

/// Holds the lines of a run against those of a file under a head.
pub fn meets(file: &str, head: &str, lines: Lines, count: usize) {
    assert_eq!(lines.len(), count);
    for (name, value) in lines {
        let text = if value.len() == 1 { value[0].to_string() } else { hex(&value) };
        assert_eq!(stored(file, &format!("{head}, {name}")), text, "{file}: {head}, {name}");
    }
}

/// The pools by party, and their replies to Name by place.
fn by_party<P>(n: usize, order: &[usize], named: Vec<(P, Vec<u8>)>) -> (Vec<Option<P>>, Vec<Vec<u8>>) {
    let (mut pools, mut names) = (Vec::from_iter((0..n).map(|_| None)), Vec::new());
    for (&i, (p, reply)) in order.iter().zip(named) {
        pools[i] = Some(p);
        names.push(reply);
    }
    (pools, names)
}

/// The names of a ready pool.
fn ready(names: &[&[u8; 64]], meter: &Meter) -> Lines {
    let mut out =
        Vec::from_iter(["pid", "lst", "tr", "tr'"].into_iter().zip(names.iter().map(|x| x.to_vec())));
    out.push(("transcript with the pool", meter.transcript().to_vec()));
    out
}

/// Checks a signature by the stock verifiers, and notes it with a count.
fn signed(out: &mut Lines, meter: &mut Meter, made: &Made, count: (&'static str, usize), sig: &[u8]) {
    meter.signed_stock(&made.group.public.pk, CTX, MSG, sig);
    out.push((count.0, vec![count.1 as u8]));
    out.push(("transcript with the signature", meter.transcript().to_vec()));
    out.push(("signature", harness::vectors::digest(sig).to_vec()));
}

/// The approval of party i, on the did that it trusts, the kid under which it filed its string and the set that its
/// application picked.
fn approval(made: &Made, set: &[usize], i: usize) -> Approval {
    let (did, kid) = (made.did, made.filed[i]);
    Approval { did, kid, set: set.to_vec(), party: i, ctx: CTX.to_vec(), message: MSG.to_vec() }
}

/// A pool and a signature with helpers online, for a signer set, its named set and the approvers, and then blocks up to
/// the proofs of one more call. Signers work ahead of the message if the flag is set.
pub fn online(
    meter: &mut Meter,
    made: &Made,
    sets: [&[usize]; 3],
    layout: Layout,
    (seeds, ahead): (Seeds, bool),
) -> End<Lines> {
    use glaze_helped::coordinator::{After, Coordinator};
    use glaze_helped::session::Pool;
    let ([set, named, approvers], n) = (sets, made.stores.len());
    let order = &made.group.places(set, named).expect("places");
    let keys = order.iter().map(|&i| Arc::new(made.stores[i].key(set, named).expect("a key"))).collect();
    meter.begin(Phase::Offline);
    let (mut c, request) = Coordinator::new(made.group.clone(), set, named, layout).expect("a coordinator");
    let started = meter.round_by_value(order, keys, To::All(&request), |i, key, m| {
        Pool::name(key, m, layout, &seeds.get("name", i, 0))
    });
    let (mut pools, names) = by_party(n, order, sent("name", started)?);
    let list = read(c.named(&names))?;
    let mut out = sent("start", meter.round(order, &mut pools, To::All(&list), |_, p, m| own(p)?.start(m)))?;
    let roots = loop {
        match read(c.coins(&out))? {
            After::Coins(m) => {
                out = sent("coins", meter.round(order, &mut pools, To::All(&m), |_, p, m| own(p)?.coins(m)))?
            }
            After::Roots(m) => {
                let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.roots(m, &seeds.get("roots", i, 0));
                break sent("roots", meter.round(order, &mut pools, To::Each(&m), step))?;
            }
        }
    };
    let lists = read(c.rooted(&roots))?;
    let points = sent("toss", meter.round(order, &mut pools, To::Each(&lists), |_, p, m| own(p)?.toss(m)))?;
    let toss = read(c.tossed(&points))?;
    sent("ready", meter.deliver(order, &mut pools, To::All(&toss), |_, p, m| own(p)?.ready(m)))?;
    let (mut lines, mut kept) = (ready(&c.names(), meter), vec![Vec::new(); n]);
    let (outside, mut done) = (Vec::from_iter(approvers.iter().copied().filter(|i| !set.contains(i))), false);
    for b in 0..layout.blocks {
        let [commit, score] = if done { ["last commit", "last score"] } else { ["commit", "score"] };
        let active = Vec::from_iter(c.actives(b).iter().map(|&p| order[p]));
        meter.begin(Phase::Offline);
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.commit(m, &seeds.get(commit, i, b as u64));
        let commits = sent("commit", meter.round(&active, &mut pools, To::All(&c.commit(b)), step))?;
        if ahead {
            early(pools.iter_mut().flatten(), |p| p.ahead(b))?;
        }
        meter.begin(Phase::Online);
        let mask = approvers.iter().map(|i| 1 << i).sum();
        let (mut s, each) = read(c.reveal(read(c.committed(b, &commits))?, mask, CTX, MSG))?;
        // Approvers outside the set are asked once for a message.
        let unasked = outside.iter().filter(|&&i| kept[i].is_empty()).map(|&i| (i, c.keepers(b)));
        let (asked, each): (Vec<_>, Vec<_>) = order.iter().copied().zip(each).chain(unasked).unzip();
        let step = |i: usize, p: &mut Option<Pool>, m: &[u8]| match p {
            Some(p) if approvers.contains(&i) => p.approve(m, &approval(made, set, i)),
            Some(p) => p.help(m),
            None => {
                let (kid, ctx, message) = (made.filed[i], CTX.to_vec(), MSG.to_vec());
                made.stores[i].approve(m, &Outside { did: made.did, kid, party: i, ctx, message })
            }
        };
        let replies = sent("reveal", meter.round(&asked, &mut pools, To::Each(&each), step))?;
        asked.iter().zip(replies).for_each(|(&i, m)| kept[i] = m);
        let request = read(c.revealed(&mut s, &kept))?;
        if c.opened(&s) {
            let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.score(m, &seeds.get(score, i, b as u64));
            let scores = sent("score", meter.round(&active, &mut pools, To::All(&request), step))?;
            if let Some((_, m)) = read(c.scored(&mut s, &scores))? {
                let proofs =
                    sent("prove", meter.round(&active, &mut pools, To::All(&m), |_, p, m| own(p)?.prove(m)))?;
                let each = read(c.proved(&mut s, &proofs))?;
                if done {
                    lines.push(("next block with a call", vec![b as u8]));
                    lines.push(("its ct", s.content().to_vec()));
                    lines.push(("its proofs", harness::vectors::digest(&proofs.concat()).to_vec()));
                    lines.push(("its view", s.view().to_vec()));
                    break;
                }
                let answers = sent(
                    "answer",
                    meter.round(order, &mut pools, To::Each(&each), |_, p, m| own(p)?.answer(m)),
                )?;
                if let Some(sig) = read(c.answered(s, &answers))? {
                    signed(&mut lines, meter, made, ("blocks used", b + 1), &sig);
                    done = true;
                }
            }
        } else {
            kept.iter_mut().for_each(Vec::clear);
        }
        pools.iter_mut().flatten().for_each(|p| p.close(b));
    }
    if done { Ok(lines) } else { Err("no block signs".into()) }
}

/// The same with helpers ahead, for the holders and the signers of a pool with a number.
pub fn ahead(
    meter: &mut Meter,
    made: &Made,
    sets: [&[usize]; 2],
    shape: Shape,
    (seeds, ahead): (Seeds, bool),
) -> End<Lines> {
    use glaze_helped::ahead::{After, Approval, Coordinator, Pool};
    let ([set, a], number) = (sets, shape.coin as u64);
    let order = &made.group.places(set, a).expect("places");
    let keys = order.iter().map(|&i| Arc::new(made.stores[i].key(set, a).expect("a key"))).collect();
    meter.begin(Phase::Offline);
    let (mut c, request) = Coordinator::new(made.group.clone(), set, a, shape).expect("a coordinator");
    let started = meter.round_by_value(order, keys, To::All(&request), |i, key, m| {
        Pool::name(key, m, [shape.series, shape.blocks, shape.attempts], &seeds.get("name", i, number))
    });
    let (mut pools, names) = by_party(made.stores.len(), order, sent("name", started)?);
    let list = read(c.named(&names))?;
    let mut out = sent("start", meter.round(order, &mut pools, To::All(&list), |_, p, m| own(p)?.start(m)))?;
    let roots = loop {
        match read(c.engines(&out))? {
            After::Engines(m) => {
                out = sent(
                    "engines",
                    meter.round(order, &mut pools, To::Each(&m), |_, p, m| own(p)?.engines(m)),
                )?
            }
            After::Roots(m) => {
                let step =
                    |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.roots(m, &seeds.get("roots", i, number));
                break sent("roots", meter.round(order, &mut pools, To::Each(&m), step))?;
            }
        }
    };
    let lists = read(c.rooted(&roots[..a.len()]))?;
    let points = sent("toss", meter.round(order, &mut pools, To::Each(&lists), |_, p, m| own(p)?.toss(m)))?;
    let toss = read(c.tossed(&points))?;
    let echo = sent("echo", meter.round(order, &mut pools, To::All(&toss), |_, p, m| own(p)?.echo(m)))?;
    let tags = read(c.echoed(&echo))?;
    sent("ready", meter.deliver(a, &mut pools, To::Each(&tags), |_, p, m| own(p)?.ready(m)))?;
    order[a.len()..].iter().for_each(|&j| pools[j] = None);
    let (mut lines, mut b, mut used) = (ready(&c.names(), meter), 0, 0);
    while b < shape.layout().blocks {
        let count = (number << 16) + b as u64;
        meter.begin(Phase::Offline);
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.commit(m, &seeds.get("commit", i, count));
        let commits = sent("commit", meter.round(a, &mut pools, To::All(&c.commit(b)), step))?;
        if ahead && b.is_multiple_of(shape.blocks) {
            early(pools.iter_mut().flatten(), |p| p.ahead(b / shape.blocks))?;
        }
        used += shape.attempts;
        meter.begin(Phase::Online);
        let (mut s, m) = read(c.reveal(read(c.committed(b, &commits))?, CTX, MSG))?;
        let step = |i: usize, p: &mut Option<Pool>, m: &[u8]| {
            let (kid, set, signers) = (made.filed[i], set.to_vec(), a.to_vec());
            let (ctx, message) = (CTX.to_vec(), MSG.to_vec());
            own(p)?.approve(m, &Approval { did: made.did, kid, set, signers, party: i, ctx, message })
        };
        let m = read(c.revealed(&mut s, &sent("reveal", meter.round(a, &mut pools, To::All(&m), step))?))?;
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.score(m, &seeds.get("score", i, count));
        let scores = sent("score", meter.round(a, &mut pools, To::All(&m), step))?;
        let mut next = b + 1;
        if let Some((_, m)) = read(c.scored(&mut s, &scores, 0))? {
            let proofs = sent("prove", meter.round(a, &mut pools, To::All(&m), |_, p, m| own(p)?.prove(m)))?;
            let mut each = read(c.proved(&mut s, &proofs))?;
            if shape.coin {
                let parts =
                    sent("coin", meter.round(a, &mut pools, To::Each(&each), |_, p, m| own(p)?.coin(m)))?;
                let m = read(c.coined(&mut s, &parts))?;
                let parts =
                    sent("second", meter.round(a, &mut pools, To::All(&m), |_, p, m| own(p)?.second(m)))?;
                each = read(c.folded(&mut s, &parts))?;
            }
            let opened =
                sent("open", meter.round(a, &mut pools, To::Each(&each), |_, p, m| own(p)?.open(m)))?;
            let m = read(c.opened(&mut s, &opened))?;
            let answers =
                sent("answer", meter.round(a, &mut pools, To::All(&m), |_, p, m| own(p)?.answer(m)))?;
            if let Some(sig) = read(c.answered(s, &answers))? {
                signed(&mut lines, meter, made, ("attempts used", used), &sig);
                return Ok(lines);
            }
            // A call spends the series.
            next = (b / shape.blocks + 1) * shape.blocks;
        }
        pools.iter_mut().flatten().for_each(|p| p.close(b));
        b = next;
    }
    Err("no block signs".into())
}

/// The same on dealt masks, where all holders take part and the first f + 1 approve.
pub fn dealt(meter: &mut Meter, made: &Made, layout: Layout, (seeds, ahead): (Seeds, bool)) -> End<Lines> {
    use glaze_helped::dealt::coordinator::{After, Coordinator};
    use glaze_helped::dealt::session::Pool;
    let set = &Vec::from_iter(0..made.stores.len());
    let keys = made.stores.iter().map(|s| Arc::new(s.dealt_key().expect("a key"))).collect();
    meter.begin(Phase::Offline);
    let (mut c, request) = Coordinator::new(made.group.clone(), layout).expect("a coordinator");
    let started = meter.round_by_value(set, keys, To::All(&request), |i, key, m| {
        Pool::name(key, m, layout, &seeds.get("name", i, 0))
    });
    let (mut pools, names): (Vec<_>, Vec<_>) = sent("name", started)?.into_iter().unzip();
    let (list, fresh) = (read(c.named(&names))?, |what, i, count| seeds.get(what, i, count));
    let mut out = sent("start", meter.round(set, &mut pools, To::All(&list), |_, p, m| p.start(m)))?;
    let roots = loop {
        match read(c.coins(&out))? {
            After::Coins(m) => {
                let step = |i, p: &mut Pool, m: &[u8]| p.coins(m, &fresh("note", i, 0));
                out = sent("coins", meter.round(set, &mut pools, To::Each(&m), step))?;
            }
            After::Roots(m) => {
                let step =
                    |i, p: &mut Pool, m: &[u8]| p.roots(m, &fresh("roots", i, 0), &fresh("opening", i, 0));
                break sent("roots", meter.round(set, &mut pools, To::Each(&m), step))?;
            }
        }
    };
    let each = read(c.rooted(&roots))?;
    let list = c.tossed(&sent("toss", meter.round(set, &mut pools, To::Each(&each), |_, p, m| p.toss(m)))?);
    let step = |i, p: &mut Pool, m: &[u8]| p.link(m, &fresh("link", i, 0));
    let links = sent("link", meter.round(set, &mut pools, To::All(&read(list)?), step))?;
    let each = read(c.linked(&links))?;
    sent("ready", meter.deliver(set, &mut pools, To::Each(&each), |_, p, m| p.ready(m)))?;
    let (mut lines, approvers) = (ready(&c.names(), meter), set.len() / 2 + 1);
    for b in 0..layout.blocks {
        meter.begin(Phase::Offline);
        let step = |i, p: &mut Pool, m: &[u8]| p.commit(m, &fresh("commit", i, b as u64));
        let commits = sent("commit", meter.round(set, &mut pools, To::All(&c.commit(b)), step))?;
        if ahead {
            early(pools.iter_mut(), |p| p.ahead(b))?;
        }
        meter.begin(Phase::Online);
        let (mut s, each) = read(c.reveal(read(c.committed(b, &commits))?, (1 << approvers) - 1, CTX, MSG))?;
        let step = |i: usize, p: &mut Pool, m: &[u8]| {
            if i < approvers { p.approve(m, &approval(made, set, i)) } else { p.help(m) }
        };
        let request =
            c.revealed(&mut s, &sent("reveal", meter.round(set, &mut pools, To::Each(&each), step))?);
        let step = |i, p: &mut Pool, m: &[u8]| p.score(m, &fresh("score", i, b as u64));
        let scores = sent("score", meter.round(set, &mut pools, To::All(&read(request)?), step))?;
        if let Some((_, m)) = read(c.scored(&mut s, &scores, 0))? {
            let step = |i, p: &mut Pool, m: &[u8]| p.prove(m, &fresh("prove", i, b as u64));
            let proofs = sent("prove", meter.round(set, &mut pools, To::All(&m), step))?;
            let each = read(c.proved(&mut s, &proofs))?;
            let answers =
                sent("answer", meter.round(set, &mut pools, To::Each(&each), |_, p, m| p.answer(m)))?;
            if let Some(sig) = read(c.answered(s, &answers))? {
                signed(&mut lines, meter, made, ("blocks used", b + 1), &sig);
                return Ok(lines);
            }
        }
        pools.iter_mut().for_each(|p| p.close(b));
    }
    Err("no block signs".into())
}
