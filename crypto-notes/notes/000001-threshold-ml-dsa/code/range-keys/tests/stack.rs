//! Each step of a party overwrites STACK bytes below its caller, and leaves none of the seeds, keys and points that the
//! test seeks. Check leaves deeper frames, of the test of seals. Forget and drop are only searched.
#![allow(unsafe_code)]
mod common;
use common::{committee, evil, terms};
use harness::seed::Seeds;
use range_keys::coordinator::{Opened, relay};
use range_keys::keygen::{COMPLAINT, hello};
use range_keys::shape::{CT_LEN, DEGREE_TESTS, EK_LEN, LOT, SEAL_LEN, SEED, STACK};
use range_keys::share::add_values;
use range_keys::wire::get_values;
use range_keys::{Shape, deal, label};
use std::hint::black_box;

const DEPTH: usize = 1 << 19;
/// Room for return addresses, and for the frames of the allocator after a wipe.
const SLACK: usize = 256;
const PAINT: u8 = 0xaa;
type Sought = Vec<[u8; 16]>;

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; DEPTH + 8192]);
}

#[inline(never)]
fn below<T>(step: impl FnOnce() -> T, out: &mut Option<T>) {
    *out = Some(step());
}

#[inline(never)]
fn snap(into: &mut [u8]) {
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    for (i, x) in into.iter_mut().enumerate() {
        *x = unsafe { ((top - DEPTH + i) as *const u8).read_volatile() };
    }
}

/// What a step leaves below its caller.
#[derive(Debug, PartialEq)]
struct Left {
    /// A sought value lies on the stack.
    found: bool,
    /// The last frames of the step are overwritten, to the full depth.
    wiped: bool,
    /// No frame is left below this depth.
    within: bool,
}

const CLEAN: Left = Left { found: false, wiped: true, within: true };

/// Runs a step on a painted stack. Its wipe begins within room bytes of the caller. The search holds the sought values
/// with all bits flipped, so that it leaves no copy.
#[inline(never)]
fn watch<T>(flipped: &Sought, room: usize, step: impl FnOnce() -> T) -> (T, Left) {
    let (mut stack, mut out) = (vec![0; DEPTH], Box::new(None));
    paint();
    below(step, &mut out);
    snap(&mut stack);
    let found = stack.windows(16).any(|w| flipped.contains(&black_box(std::array::from_fn(|i| !w[i]))));
    let wiped = stack[DEPTH - STACK - room..].split(|&x| x != 0).any(|zeros| zeros.len() + SLACK >= STACK);
    let within = stack[..DEPTH - STACK].iter().filter(|&&x| x != 0 && x != PAINT).count() <= SLACK;
    (out.unwrap(), Left { found, wiped, within })
}

fn clean<T>(name: &str, flipped: &Sought, step: impl FnOnce() -> T) -> T {
    // These steps hold secrets around a stock signer, whose own wipe begins lower and reaches deeper.
    let room = match name {
        "hello" | "join" => 2 << 10,
        "deal" => 4 << 10,
        _ => STACK,
    };
    let (out, left) = watch(flipped, room, step);
    // The test of a seal reads public values alone, in deeper frames.
    assert_eq!(Left { within: left.within || name == "check", ..left }, CLEAN, "{name}");
    out
}

fn flip(bytes: &[u8]) -> [u8; 16] {
    std::array::from_fn(|i| !bytes[i])
}

fn flip_words(values: &[u32]) -> [u8; 16] {
    std::array::from_fn(|i| !values[i / 4].to_le_bytes()[i % 4])
}

/// One round. The call of party 5 is watched.
fn step<P, Q>(
    name: &str,
    flipped: &Sought,
    states: Vec<P>,
    call: impl Fn(usize, P) -> (Q, Vec<u8>),
) -> (Vec<Q>, Vec<Vec<u8>>) {
    let one = |(i, p)| if i == 4 { clean(name, flipped, || call(i, p)) } else { call(i, p) };
    states.into_iter().enumerate().map(one).unzip()
}

/// Seven parties. Party 5 complains of dealer 1, takes an item of dealer 2 and reads a stream of dealer 3.
fn run() {
    let c = committee(7, Seeds::Fixed("stack"));
    let (g, shape) = (&c.group, Shape { nonces: 2, spare_nonces: 1, spare_keys: 1 });
    let seed = |name, i| Box::new(c.seeds.get::<64>(name, i, 0));
    let (first, second, lasting) =
        (seed("hello", 4), seed("join", 4), Box::new(c.seeds.get("lasting", 4, 0)));
    let (lives, id) = (evil::lives(&c), &c.identities[4]);
    let sid = evil::sid(&c, shape, &lives);

    let once = label::once_seed(&first, &lasting, &g.list().hash, 5);
    let set = mldsa::Set::MlDsa87;
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, once[..].try_into().unwrap(), &mut pk, &mut sk));
    let mut sought =
        vec![flip(&first[..]), flip(&lasting[..]), flip(&once), flip(&sk[32..]), flip(&sk[128..])];
    let (set, root) = (mldsa::Set::MlDsa65, Box::new(c.seeds.get("identity", 4, 0)));
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &root, &mut pk, &mut sk) && pk == id.public_key());
    sought.extend([flip(&sk[32..]), flip(&sk[128..])]);
    let greet = || hello(g, 5, &first, &lasting).unwrap().0;
    let greeted = clean("hello", &sought, greet);

    let kem = |i: u8| label::kem_seed(&second, &lasting, &sid, 5, i);
    sought.extend([flip(&second[..]), flip(&kem(2)), flip(&kem(7)), flip(&kem(7)[32..])]);
    let unsigned =
        || greeted.join_unsigned(g, id.public_key(), shape, &terms(), &lives, &second, &lasting).unwrap();
    drop(clean("join, unsigned", &sought, unsigned));
    let greeted = greet();
    let join = || greeted.join(g, id, shape, &terms(), &lives, &second, &lasting, &[0; 32]).unwrap();
    drop(clean("join", &sought, join));

    let (p, joins): (Vec<_>, Vec<_>) = (0..7).map(|i| evil::join(&c, shape, i)).unzip();
    let (opened, asks) = Opened::new(g, shape, &terms(), &lives, &joins).unwrap();
    let third = seed("deal", 4);
    let count = SEED * shape.lots(g) + DEGREE_TESTS;
    let (coins, fresh) = label::dealer(&third, &lasting, &sid, 5, &asks[4], 7, count);
    let lots = deal::form_lots(g, &shape, &sid, 5, &fresh).values;
    let last = LOT * (shape.lots(g) - 1);
    sought.extend([flip(&third[..]), flip(&coins[192..]), flip_words(&fresh[count - 4..])]);
    let coin = coins[192..].try_into().unwrap();
    let link = kem::encapsulate(kem::Set::MlKem1024, &joins[6][4 * EK_LEN..5 * EK_LEN], coin).unwrap().1;
    sought.extend([flip(&link[..]), flip(&label::tag_key(&sid, 5, 7, &link))]);
    sought.extend([
        flip_words(&lots[last..]),
        flip_words(&lots[last + SEED..]),
        flip_words(&lots[last + LOT - 4..]),
    ]);
    let (p, mut dealings) =
        step("deal", &sought, p, |i, p| p.deal(g, &asks[i], &third, &lasting, &[5; 32]).unwrap());
    dealings[0] = evil::deal(&c, shape, 1, &asks[0], 1, |_| (), 5);

    let (checking, asks) = opened.check(g, dealings).unwrap();
    let front = g.header_len() + SEAL_LEN + 64 * shape.lots(g);
    let mut at = 7;
    for i in [1, 2, 3, 4, 6, 7] {
        let parcel = &asks[4][at + front..at + front + deal::parcel_len(g, &shape, i, 5)];
        let secret = deal::secret_of(&kem(i as u8), parcel);
        let mut points = label::stream(&sid, i as u8, 5, &secret, shape.values(g));
        sought.extend([flip(&secret), flip(&label::tag_key(&sid, i as u8, 5, &secret)), flip_words(&points)]);
        if parcel.len() > CT_LEN {
            add_values(&mut points, &get_values(&parcel[CT_LEN..], shape.values(g)).unwrap());
        }
        sought.extend([
            flip_words(&points),
            flip_words(&points[last + LOT - 4..]),
            flip_words(&points[last + LOT..]),
        ]);
        sought.extend(
            points[..last + LOT]
                .chunks(LOT)
                .flat_map(|x| [flip_words(&x[SEED..]), flip_words(&x[2 * SEED..])]),
        );
        at += front + parcel.len();
    }
    let (p, verdicts) = step("check", &sought, p, |i, p| p.check(g, &asks[i]).unwrap());
    assert_eq!(verdicts[4][..7], [COMPLAINT, 0, 0, 0, 0, 0, 0]);

    let (counted, ask) = checking.count(g, &verdicts, &[], &[0; 32]).unwrap();
    let (p, echoes) = step("echo of the deal", &sought, p, |_, p| p.echo(g, &ask).unwrap());
    let tags = relay(g, &echoes);
    let (p, spares) = step("spares", &sought, p, |i, p| p.spares(g, &tags[i]).unwrap());
    let (planned, ask) = counted.plan(g, &spares, &[1; 64]).unwrap();
    let (p, echoes) = step("echo of the plan", &sought, p, |_, p| p.echo(g, &ask).unwrap());
    let tags = relay(g, &echoes);
    let (p, shares) = step("open", &sought, p, |i, p| p.open(g, &tags[i]).unwrap());
    let (key, ask) = planned.open(g, &shares, &[2; 64]).unwrap();
    let (mut p, _) = step("vouch", &sought, p, |i, p| match i {
        3 => clean("vouch, unsigned", &sought, || {
            p.vouch_unsigned(g, c.identities[3].public_key(), &ask).unwrap()
        }),
        _ => p.vouch(g, &c.identities[i], &ask, &[6; 32]).unwrap(),
    });

    for v in 0..2u8 {
        let (mut attempt, ask) = key.request(g, v.into(), b"", b"m").unwrap();
        let echo = |_, mut p: range_keys::signer::Signer| {
            let reply = p.echo(g, &ask, v.into(), b"", b"m").unwrap();
            (p, reply)
        };
        let (mut next, echoes) = step("echo of a request", &sought, p, echo);
        let asks: Vec<_> = relay(g, &echoes).iter().map(|tags| [&[v, 0, 0, 0], &tags[..]].concat()).collect();
        let false_tags = [&asks[4][..4], &[0; 7 * 32]].concat();
        assert!(clean("too few tags", &sought, || next[4].open(g, &false_tags)).is_err());
        let (mut next, shares) = step("open a nonce", &sought, next, |i, mut p| {
            let reply = p.open(g, &asks[i]).unwrap();
            (p, reply)
        });
        let ask = [&[v, 0, 0, 0, 1], &key.open(g, &mut attempt, &shares, &[7; 64]).unwrap()[..]].concat();
        let false_opening = [&ask[..5], &[!ask[5]], &ask[6..]].concat();
        assert!(clean("a false opening", &sought, || next[4].answer(g, &false_opening)).is_err());
        (p, _) = step("answer", &sought, next, |_, mut p| {
            let reply = p.answer(g, &ask).unwrap();
            (p, reply)
        });
    }
    assert!(!watch(&sought, STACK, || p[4].forget(1)).1.found, "forget");
    assert!(!watch(&sought, STACK, || drop(p)).1.found, "drop");

    // The controls: a copy in a frame, a call that wipes nothing and a frame that is too deep are seen.
    let copy = || black_box(&mut { *first })[0];
    assert_eq!(watch(&sought, STACK, copy).1, Left { found: true, wiped: false, within: true });
    let deep = || ct::wiping::<STACK, _>(|| black_box(&mut [1u8; STACK + 4096])[0]);
    assert_eq!(watch(&sought, STACK, deep).1, Left { found: false, wiped: true, within: false });
}

#[test]
fn steps_leave_no_secret_on_the_stack() {
    std::thread::Builder::new().stack_size(16 << 20).spawn(run).unwrap().join().unwrap();
}
