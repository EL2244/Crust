//! Key generation, a pool and a signature in each form, by the calls that a build with no feature has.
use harness::meter::{Silence, all};
use harness::seed::Seeds;
use harness::vectors::digest;
use harness::{Meter, Phase, To};
use pingo::coordinator::{After, Coordinator};
use pingo::engine::Layout;
use pingo::params::{Row, row};
use pingo::session::{Approval, Pool};
use pingo::{Abort, bound, key, keygen};
use std::sync::Arc;

/// The context of the signature, and that of the last block, which runs up to Prove once a block has signed.
pub const CTX: [&[u8]; 2] = [b"vectors", b"a context"];
pub const MSG: &[u8] = b"a message";

/// Named values of a run.
pub type Lines = Vec<(&'static str, Vec<u8>)>;
/// A value, or the step that ended the run, with the place of the first party that gave no reply and its reason.
pub type End<T> = Result<T, String>;
/// The group, the stores, the kids under which the parties filed their strings, and the did of the description.
pub type Made<G, S> = (G, Vec<S>, Vec<[u8; 64]>, [u8; 64]);

/// What to run: the row, the signer set, the pool, the seeds, and whether signers work ahead of the message.
#[derive(Clone, Copy)]
pub struct Task<'a> {
    pub row: Row,
    pub set: &'a [usize],
    pub layout: Layout,
    pub seeds: Seeds,
    pub ahead: bool,
}

/// A task for five signers, on blocks of five attempts.
pub fn task(n: usize, active: usize, set: &[usize], blocks: usize) -> Task<'_> {
    assert!(shared_without_dealer::bare(), "run this crate alone, since another one turns a feature on");
    let (row, layout) = (row(5, n, active).expect("a row"), Layout { blocks, attempts: 5 });
    Task { row, set, layout, seeds: Seeds::Fixed("vectors"), ahead: false }
}

fn sent<T>(step: &str, replies: Vec<Result<T, Silence<Abort>>>) -> End<Vec<T>> {
    all(replies).map_err(|(place, why)| format!("{step}, {place}, {why:?}"))
}

/// What a coordinator or a verifier gives.
fn read<T>(out: Result<T, Abort>) -> End<T> {
    out.map_err(|why| format!("coordinator, {why:?}"))
}

fn own<P>(p: &mut Option<P>) -> Result<&mut P, Abort> {
    p.as_mut().ok_or(Abort::Refused)
}

/// The approval of party i, on the did that it trusts, the kid under which it filed its string and the set that its
/// application picked.
fn approval(did: &[u8; 64], filed: &[[u8; 64]], set: &[usize], i: usize, ctx: &[u8]) -> Approval {
    Approval {
        did: *did,
        kid: filed[i],
        set: set.to_vec(),
        party: i,
        ctx: ctx.to_vec(),
        message: MSG.to_vec(),
    }
}

/// A run of key generation in the module keys. A bound form takes a digest of the build.
macro_rules! generate {
    ($meter:ident, $task:ident, $run:ident, $keys:ident, $describe:expr $(, $build:expr)?) => {{
        use $keys::{KeyGen, Next, Relay};
        let (seeds, everyone) = ($task.seeds, Vec::from_iter(0..$task.row.n));
        let lasting: Vec<[u8; 64]> = everyone.iter().map(|&i| seeds.get("party", i, 0)).collect();
        let description = $describe(&Vec::from_iter(lasting.iter().map($keys::enrol))).expect("a description");
        let (did, mut relay) = ($keys::digest(&description), Relay::new(&description).expect("a relay"));
        $meter.begin(Phase::Keygen);
        let moves = $meter.round_by_value(&everyone, lasting, To::All(&[]), |i, own, _| {
            KeyGen::start(&own, &did, i, &description, $(&$build(i),)? &seeds.get("run", i, $run))
        });
        let (mut runs, mut out): (Vec<_>, Vec<_>) = sent("start", moves)?.into_iter().unzip();
        for _ in 0..3 {
            let replies = read(relay.round(&out))?;
            let moves = $meter.round_by_value(&everyone, runs, To::Each(&replies), |_, k, m| match k.reply(m)? {
                Next::Send(k, out) => Ok((*k, out)),
                Next::Certify(..) => Err(Abort::Refused),
            });
            (runs, out) = sent("reply", moves)?.into_iter().unzip();
        }
        let replies = read(relay.round(&out))?;
        let moves = $meter.round_by_value(&everyone, runs, To::Each(&replies), |_, k, m| match k.reply(m)? {
            Next::Certify(record, string, out) => Ok(((record, string), out)),
            Next::Send(..) => Err(Abort::Refused),
        });
        let (disks, out): (Vec<_>, Vec<_>) = sent("certify", moves)?.into_iter().unzip();
        let filed = Vec::from_iter(disks.iter().map(|d| $keys::named(&d.1).expect("a name").1));
        let (record, replies) = (disks[0].0.clone(), read(relay.round(&out))?);
        let loads = $meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (_, string), m| {
            $keys::load(&description, (&filed[i], i), &string, m $(, &$build(i))?)
        });
        let stores = sent("load", loads)?;
        assert!(filed.iter().all(|kid| *kid == filed[0]), "all load one key");
        (read($keys::verify(&description, &filed[0], &record, &replies[0]))?, stores, filed, did)
    }};
}

/// The rounds from the list of names to the toss, which all forms share. It gives the request of Ready.
macro_rules! toss {
    ($meter:ident, $c:ident, $set:ident, $pools:ident, $names:ident, $roots:expr) => {{
        let list = read($c.named(&$names))?;
        let mut out =
            sent("start", $meter.round($set, &mut $pools, To::All(&list), |_, p, m| own(p)?.start(m)))?;
        let roots = loop {
            match read($c.coins(&out))? {
                After::Coins(m) => {
                    out = sent(
                        "coins",
                        $meter.round($set, &mut $pools, To::All(&m), |_, p, m| own(p)?.coins(m)),
                    )?
                }
                After::Roots(m) => {
                    break sent("roots", $meter.round($set, &mut $pools, To::Each(&m), $roots))?;
                }
            }
        };
        let lists = read($c.rooted(&roots))?;
        let points = $meter.round($set, &mut $pools, To::Each(&lists), |_, p, m| own(p)?.toss(m));
        read($c.tossed(&sent("toss", points)?))?
    }};
}

/// The pools by party, and their replies to Name by place.
fn by_party<P>(n: usize, set: &[usize], named: Vec<(P, Vec<u8>)>) -> (Vec<Option<P>>, Vec<Vec<u8>>) {
    let (mut pools, mut names) = (Vec::from_iter((0..n).map(|_| None)), Vec::new());
    for (&i, (p, reply)) in set.iter().zip(named) {
        pools[i] = Some(p);
        names.push(reply);
    }
    (pools, names)
}

/// Notes a key.
fn made(meter: &Meter, kid: &[u8; 64], pk: &[u8]) -> Lines {
    let transcript = meter.transcript().to_vec();
    vec![
        ("transcript of key generation", transcript),
        ("kid", kid.to_vec()),
        ("public key", digest(pk).to_vec()),
    ]
}

/// Notes the names of a ready pool.
fn ready(out: &mut Lines, names: [&[u8; 64]; 3], meter: &Meter) {
    out.extend(["pid", "lst", "tr"].into_iter().zip(names.map(|x| x.to_vec())));
    out.push(("transcript with the pool", meter.transcript().to_vec()));
}

/// Checks a signature by the stock verifiers, and notes it with the count of blocks.
fn signed(out: &mut Lines, meter: &mut Meter, pk: &[u8], blocks: usize, sig: &[u8]) {
    meter.signed_stock(pk, CTX[0], MSG, sig);
    out.push(("blocks used", vec![blocks as u8]));
    out.push(("transcript with the signature", meter.transcript().to_vec()));
    out.push(("signature", digest(sig).to_vec()));
}

/// Key generation in the plain form.
pub fn plain_keys(meter: &mut Meter, task: Task, run: u64) -> End<Made<Arc<key::Group>, key::Store>> {
    let (group, stores, filed, did) =
        generate!(meter, task, run, keygen, |keys| keygen::describe(&task.row, keys));
    Ok((Arc::new(group), stores, filed, did))
}

/// A pool in the plain form, and its blocks until one signs.
pub fn plain_signs(meter: &mut Meter, task: Task, made: &Made<Arc<key::Group>, key::Store>) -> End<Lines> {
    let (Task { row, set, layout, seeds, ahead }, (group, stores, filed, did), mut out) =
        (task, made, Vec::new());
    let keys = set.iter().map(|&i| Arc::new(stores[i].key(set).expect("a key"))).collect();
    meter.begin(Phase::Offline);
    let (mut c, request) = Coordinator::new(group.clone(), set, layout).expect("a coordinator");
    let named = meter.round_by_value(set, keys, To::All(&request), |i, key, m| {
        Pool::name(key, m, layout, &seeds.get("name", i, 0))
    });
    let (mut pools, names) = by_party(row.n, set, sent("name", named)?);
    let roots = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.roots(m, &seeds.get("roots", i, 0));
    let toss = toss!(meter, c, set, pools, names, roots);
    sent("ready", meter.deliver(set, &mut pools, To::All(&toss), |_, p, m| own(p)?.ready(m)))?;
    ready(&mut out, c.names(), meter);
    let (mut b, mut done) = (0, false);
    while b < layout.blocks {
        let (ctx, mut next) = (CTX[done as usize], b + 1);
        let active = Vec::from_iter(c.actives(b).iter().map(|&p| set[p]));
        meter.begin(Phase::Offline);
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.commit(m, &seeds.get("commit", i, b as u64));
        let commits = sent("commit", meter.round(&active, &mut pools, To::All(&c.commit(b)), step))?;
        if ahead {
            pools
                .iter_mut()
                .flatten()
                .try_for_each(|p| p.ahead(b))
                .map_err(|why| format!("ahead, {why:?}"))?;
        }
        meter.begin(Phase::Online);
        let (mut s, each) = read(c.reveal(read(c.committed(b, &commits))?, ctx, MSG))?;
        let step =
            |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.reveal_for(m, &approval(did, filed, set, i, ctx));
        let reveals = sent("reveal", meter.round(set, &mut pools, To::Each(&each), step))?;
        let request = read(c.revealed(&mut s, &reveals))?;
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.score(m, &seeds.get("score", i, b as u64));
        let scores = sent("score", meter.round(&active, &mut pools, To::All(&request), step))?;
        if let Some((_, request)) = read(c.scored(&mut s, &scores))? {
            let proofs = meter.round(&active, &mut pools, To::All(&request), |_, p, m| own(p)?.prove(m));
            let proofs = sent("prove", proofs)?;
            let each = read(c.proved(&mut s, &proofs))?;
            if done {
                out.push(("ct of block 5", s.content().to_vec()));
                out.push(("proofs of block 5", digest(&proofs.concat()).to_vec()));
                out.push(("view of block 5", s.view().to_vec()));
                break;
            }
            let answers = meter.round(set, &mut pools, To::Each(&each), |_, p, m| own(p)?.answer(m));
            if let Some(sig) = read(c.answered(s, &sent("answer", answers)?))? {
                signed(&mut out, meter, &group.public.pk, b + 1, &sig);
                (done, next) = (true, next.max(layout.blocks - 1));
            }
        }
        pools.iter_mut().flatten().for_each(|p| p.close(b));
        b = next;
    }
    if done { Ok(out) } else { Err("no block signs".into()) }
}

/// A whole run in the plain form.
pub fn plain(task: Task, run: u64) -> End<Lines> {
    let mut meter = Meter::new(task.row.n).with_transcript();
    let keys = plain_keys(&mut meter, task, run)?;
    Ok([made(&meter, &keys.2[0], &keys.0.public.pk), plain_signs(&mut meter, task, &keys)?].concat())
}

/// Key generation in a bound form.
pub fn bound_keys(
    meter: &mut Meter,
    form: bound::Form,
    task: Task,
    run: u64,
) -> End<Made<bound::Group, bound::Store>> {
    let describe = |keys: &Vec<Vec<u8>>| bound::describe(form, &task.row, keys);
    Ok(generate!(meter, task, run, bound, describe, |i| [i as u8; 32]))
}

/// A pool in the form of the key, and its blocks until one signs.
pub fn bound_signs(meter: &mut Meter, task: Task, made: &Made<bound::Group, bound::Store>) -> End<Lines> {
    use bound::{Coordinator, Form, Pool};
    let (Task { row, set, layout, seeds, ahead }, (group, stores, filed, did), mut out) =
        (task, made, Vec::new());
    let keys = set.iter().map(|&i| stores[i].key(set).expect("a key")).collect();
    meter.begin(Phase::Offline);
    let (mut c, request) =
        Coordinator::new(group, set, layout, &seeds.get("request", 0, 0)).expect("a coordinator");
    let named = meter.round_by_value(set, keys, To::All(&request), |i, key, m| {
        Pool::name(&key, m, layout, &seeds.get("name", i, 0))
    });
    let (mut pools, names) = by_party(row.n, set, sent("name", named)?);
    let toss = toss!(meter, c, set, pools, names, |_, p, m| own(p)?.roots(m));
    if group.form() == Form::Late {
        let tags = sent("ready", meter.round(set, &mut pools, To::All(&toss), |_, p, m| own(p)?.ready(m)))?;
        let each = read(c.echoed(&tags))?;
        sent("echo", meter.deliver(set, &mut pools, To::Each(&each), |_, p, m| own(p)?.echo(m)))?;
    } else {
        sent("ready", meter.deliver(set, &mut pools, To::All(&toss), |_, p, m| own(p)?.ready(m)))?;
    }
    ready(&mut out, c.names(), meter);
    let (mut b, mut done) = (0, false);
    while b < layout.blocks {
        let (ctx, mut next) = (CTX[done as usize], b + 1);
        let active = Vec::from_iter(c.actives(b).iter().map(|&p| set[p]));
        meter.begin(Phase::Offline);
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.commit(m, &seeds.get("commit", i, b as u64));
        let commits = sent("commit", meter.round(&active, &mut pools, To::All(&c.commit(b)), step))?;
        if ahead {
            pools
                .iter_mut()
                .flatten()
                .try_for_each(|p| p.ahead(b))
                .map_err(|why| format!("ahead, {why:?}"))?;
        }
        meter.begin(Phase::Online);
        let (mut s, each) = read(c.reveal(read(c.committed(b, &commits))?, ctx, MSG))?;
        let step =
            |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.reveal_for(m, &approval(did, filed, set, i, ctx));
        let reveals = sent("reveal", meter.round(set, &mut pools, To::Each(&each), step))?;
        let each = read(c.revealed(&mut s, &reveals))?;
        let scores = meter.round(&active, &mut pools, To::Each(&each), |_, p, m| own(p)?.score(m));
        if let Some((_, each)) = read(c.scored_from(&mut s, &sent("score", scores)?, 0))? {
            let proofs = meter.round(set, &mut pools, To::Each(&each), |_, p, m| own(p)?.prove(m));
            let proofs = sent("prove", proofs)?;
            if done {
                let unsealed = read(c.unsealed(&s, &proofs))?;
                out.push(("ct of block 5", s.content().to_vec()));
                out.push(("replies to Prove in block 5", digest(&proofs.concat()).to_vec()));
                out.push(("proofs of block 5", digest(&unsealed.concat()).to_vec()));
                break;
            }
            let each = read(c.proved(&mut s, &proofs))?.ok_or("a signer sealed zeros")?;
            let answers = meter.round(set, &mut pools, To::Each(&each), |_, p, m| own(p)?.answer(m));
            if let Some(sig) = read(c.answered(s, &sent("answer", answers)?))? {
                signed(&mut out, meter, &group.values().public.pk, b + 1, &sig);
                (done, next) = (true, next.max(layout.blocks - 1));
            }
        }
        pools.iter_mut().flatten().for_each(|p| p.close(b));
        b = next;
    }
    if done { Ok(out) } else { Err("no block signs".into()) }
}

/// A whole run in a bound form.
pub fn bound(form: bound::Form, task: Task, run: u64) -> End<Lines> {
    let mut meter = Meter::new(task.row.n).with_transcript();
    let keys = bound_keys(&mut meter, form, task, run)?;
    let pk = &keys.0.values().public.pk;
    Ok([made(&meter, &keys.2[0], pk), bound_signs(&mut meter, task, &keys)?].concat())
}
