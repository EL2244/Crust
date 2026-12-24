//! Varve and Varve keys: a log that shows two branches, beside parties that run in both.
#[path = "../../../varve-keys/tests/common/mod.rs"]
mod common;

use common::{Draft, World, prepare, value};
use harness::seed::Seeds;
use varve::deal::Sharing;
use varve::field::{self, inverse, mul, sub};
use varve::setup::{WIDTH, set_bytes};
use varve::source::Source;
use varve::{Abort, Plan, Table, count, ext, log};
use varve_keys::secret::{self, DIGITS, SQUARES};
use varve_keys::{End, Keys, hash};

type Posts = Vec<Vec<u8>>;
type Branch<M> = Vec<Option<M>>;

/// The last "twice" parties run in both branches. Of the others, the first f run in the second branch alone, and the
/// rest in the first alone.
fn split<M>(f: usize, twice: usize, mut one: Branch<M>, mut two: Branch<M>) -> [Branch<M>; 2] {
    for i in 0..one.len() - twice {
        two[i] = if i < f { one[i].take() } else { None };
    }
    [one, two]
}

/// One round of a branch on these posts. A party that stops drops out.
fn round<M>(
    branch: &mut Branch<M>,
    posts: &Posts,
    call: &impl Fn(usize, &mut M, &[u8]) -> Result<Vec<u8>, Abort>,
) -> Posts {
    let one = |(i, slot): (usize, &mut Option<M>)| {
        let post = slot.as_mut().and_then(|m| call(i, m, &log::deliver(posts, i as u16 + 1)).ok());
        post.unwrap_or_else(|| slot.take().map(|_| Vec::new()).unwrap_or_default())
    };
    branch.iter_mut().enumerate().map(one).collect()
}

/// The posts of a, filled up from b to this many.
fn filled(a: &Posts, b: &Posts, many: usize) -> Posts {
    let mut room = many.saturating_sub(a.iter().filter(|p| !p.is_empty()).count());
    let pick = |(x, y): (&Vec<u8>, &Vec<u8>)| {
        let take = x.is_empty() && !y.is_empty() && room > 0;
        room -= usize::from(take);
        if take { y.clone() } else { x.clone() }
    };
    a.iter().zip(b).map(pick).collect()
}

/// The x with Hankel(g) x = y, for 21 values.
fn undo(g: &[u16], y: &[u16]) -> Option<Vec<u16>> {
    let mut rows: Vec<Vec<u16>> = (0..WIDTH).map(|i| [&g[i..i + WIDTH], &[y[i]]].concat()).collect();
    for c in 0..WIDTH {
        let at = (c..WIDTH).find(|&r| rows[r][c] != 0)?;
        rows.swap(c, at);
        let pivot: Vec<u16> = rows[c].iter().map(|&x| mul(x, inverse(rows[c][c]))).collect();
        for row in rows.iter_mut() {
            *row = row.iter().zip(&pivot).map(|(&x, &p)| sub(x, mul(row[c], p))).collect();
        }
        rows[c] = pivot;
    }
    Some(rows.iter().map(|row| row[WIDTH]).collect())
}

/// One branch does not count the dealing of the last party: the second if "files" is set, and else the first. Two
/// coins then open on one mask, and the two tables give the value of each view before any vote. None if the second
/// branch shows no point of its coin.
fn two_records(n: usize, twice: usize, files: bool) -> Option<bool> {
    use varve::{Member, Step};
    let w = World::new(n, Plan::plain(3), Seeds::Fixed("resets"));
    let s = &w.setup;
    let all = || (0..n).map(|i| Member::at(s, &w.identities[i], i as u16 + 1, &w.fresh[i]));
    let [mut one, mut two] = split(s.f, twice, all().collect(), all().collect());
    let call = |i: usize, m: &mut Member, x: &[u8]| m.round(s, &w.identities[i], x);
    let mut posts = Posts::new();
    for _ in 0..2 {
        posts = filled(&round(&mut one, &posts, &call), &round(&mut two, &posts, &call), n);
        w.lists.lock().unwrap().extend(varve::lab::joins(s, 1, &log::deliver(&posts, 1)));
    }
    let mut fewer = posts.clone();
    fewer[n - 1].clear();
    // The parties that run in both branches say in one of them that they lack the dealing.
    let lack = |i: usize, m: &mut Member, x: &[u8]| match files || i < n - twice {
        true => call(i, m, x),
        false => call(i, m, &log::deliver(&fewer, i as u16 + 1)),
    };
    let said = round(&mut one, &posts, &lack);
    let (shown, many) = if files { (&fewer, s.t) } else { (&posts, n) };
    let other = filled(&round(&mut two, shown, &call), &said, many);
    // A branch runs until it holds a table or all stop, and also sees the posts in "more". It gives its posts by step.
    let silent = vec![vec![Vec::new(); n]; Step::Show as usize + 1];
    let step = |m: &Member| m.posted().0.unwrap() as usize;
    let end = |branch: &mut Branch<Member>, mut posts: Posts, more: &[Posts]| {
        let mut sent = silent.clone();
        while let Some(last) = branch.iter().flatten().find(|m| m.table().is_none()).map(step) {
            posts = round(branch, &filled(&posts, &more[last], n), &call);
            for (i, m) in branch.iter().enumerate().filter_map(|(i, m)| Some((i, m.as_ref()?))) {
                sent[step(m)][i] = posts[i].clone();
            }
        }
        sent
    };
    let first = end(&mut one, said, &silent);
    let second = end(&mut two, other, &first);
    if two.iter().all(Option::is_none) {
        // T - 1 members stop on their echoes. At N = 3f + 1 they stop before on files, of which they make 2f.
        let stop = if files && n == 3 * s.f + 1 { Step::File } else { Step::Echo } as usize;
        let counts: Vec<_> =
            second.iter().map(|posts| posts.iter().filter(|p| !p.is_empty()).count()).collect();
        assert_eq!((counts[stop], counts[stop + 1..].iter().sum()), (s.t - 1, 0), "{n} parties");
        return None;
    }
    let table = |branch: &Branch<Member>| {
        let t = branch[n - 1].as_ref().unwrap().table().as_ref().unwrap();
        Table::from_bytes(s, &t.root(), &t.to_bytes()).unwrap()
    };
    let (a, b) = (table(&one), table(&two));
    let certified = |branch: &mut Branch<Member>, sent: &[Posts]| {
        let shown = log::deliver(&sent[Step::Show as usize], n as u16);
        branch[n - 1].as_mut().unwrap().finish(s, &shown).is_ok()
    };
    assert_eq!((certified(&mut one, &first), certified(&mut two, &second)), (true, s.f + twice >= s.t));
    let (base, mut coin) = (&a.head.dealers[..s.t], a.head.coin.clone());
    field::sub_assign(&mut coin, &b.head.coin);
    let read = |u: usize| {
        let tags = |t: &Table| field::unpack(&t.rows[u - 1].to_bytes(), t.head.leaf_len(s, u)).unwrap();
        let (mut x, y) = (tags(&a)[..WIDTH * s.t].to_vec(), tags(&b));
        field::sub_assign(&mut x, &y);
        let pads: Option<Vec<_>> = x.chunks(WIDTH).map(|d| undo(&coin, d)).collect();
        Some(field::through(base, &pads?, WIDTH, 0))
    };
    Some((1..=3).all(|u| read(u) == Some(value(&w, &a, u, base)) && read(u) == Some(value(&w, &b, u, base))))
}

/// The log forks after round "fork", where the second branch misses the posts of the parties that run in the first
/// alone. After round 4 these are slices, so it has no results, signs void and shows its seeds. The first goes on and
/// certifies a key, whose secret follows from these seeds.
fn go_and_void(n: usize, twice: usize, fork: usize) -> Option<bool> {
    let plan = Plan { views: 2, spare: 0, first: 2, every: 1, count: 1, timely: true };
    let w = World::new(n, plan, Seeds::Fixed("resets"));
    let s = &w.setup;
    let all = || {
        let (table, carries) = prepare(&w, &[]);
        (1..).zip(carries).map(|(j, carry)| varve_keys::Member::new(s, j, &table, carry?).ok()).collect()
    };
    let [mut one, mut two] = split(s.f, twice, all(), all());
    let call = |i: usize, m: &mut varve_keys::Member, x: &[u8]| m.round(s, &w.identities[i], x);
    let mut seen = vec![Posts::new()];
    for k in 0..fork {
        seen.push(filled(&round(&mut one, &seen[k], &call), &round(&mut two, &seen[k], &call), n));
    }
    let theirs = |i: usize| if two[i].is_some() { seen[fork][i].clone() } else { Vec::new() };
    let mut second: Posts = (0..n).map(theirs).collect();
    // Round 6 holds go or void, and round 7 the seeds of a void batch.
    for _ in fork..7 {
        second = round(&mut two, &second, &call);
    }
    let mut posts = seen[fork].clone();
    for _ in fork..10 {
        posts = round(&mut one, &posts, &call);
    }
    let Ok(End::Keys(keys, _)) = one[n - 1].as_mut().unwrap().finish(s, &log::deliver(&posts, n as u16))
    else {
        panic!("the first branch gives no key");
    };
    opens(&w, &seen, &second, &keys)
}

/// Whether the shown seeds of batch 1 and the recorded posts open a message to the key. Only posts are read.
fn opens(w: &World, seen: &[Posts], seeds: &Posts, keys: &Keys) -> Option<bool> {
    let (s, n) = (&w.setup, w.setup.n);
    let (table, mut carries) = prepare(w, &[]);
    let first = carries[0].take()?;
    let (ring, name) = (first.keys(), hash::batch(&table.root(), 1, &set_bytes(&[])));
    let read = |posts: &Posts, context, step: varve_keys::Step, j: u16| {
        let bytes = log::deliver(posts, j);
        (log::read(n, ring, context, step as u8, j, &bytes).unwrap(), bytes)
    };
    let (shown, bytes) = read(seeds, &name, varve_keys::Step::Reveal, 1);
    let source =
        |p: &log::Post| Source::new(bytes[p.body.from..p.body.to].try_into().unwrap(), p.sender, &name);
    let (joins, join_bytes) = read(&seen[1], &name, varve_keys::Step::Join, 1);
    let mut frame = count::frame(n, &name, 0, &joins, &join_bytes);
    let len = (SQUARES + DIGITS).div_ceil(n - s.f);
    frame.sharings.push(Sharing { degree: s.f, len, zero: false });
    frame.sharings.push(Sharing { degree: 2 * s.f, len: SQUARES.div_ceil(n - s.f), zero: true });
    let points = |p: &log::Post| {
        let (dealt, bytes) = read(&seen[2], &frame.run, varve_keys::Step::Deal, p.sender);
        let dk = ext::kem_expanded(&count::kem_seed(&source(p)));
        count::receive(&frame, p.sender, &dk, Vec::new(), &dealt, &bytes).0
    };
    let readers = shown.get(..s.f + 1)?;
    let (held, places): (Vec<_>, Vec<u16>) = readers.iter().map(|p| (points(p), p.sender)).unzip();
    let dealt = |j: u16| match log::by(&shown, j) {
        Some(k) => source(&shown[k]).under(&frame.run).values(4, 0, len).to_vec(),
        None => {
            let rows: Vec<_> =
                held.iter().map(|h| h[j as usize - 1].shares.as_ref().unwrap()[0].to_vec()).collect();
            field::through(&places, &rows, len, 0)
        }
    };
    let rows: Vec<Vec<u16>> = (1..=n as u16).map(dealt).collect();
    let power = |l: usize| (1..=n as u16).map(|j| (0..l).fold(1, |x, _| mul(x, j))).collect::<Vec<_>>();
    let a: Vec<u16> =
        (0..n - s.f).flat_map(|l| field::combine(&power(l), &rows, &field::first(n), 0, len)).collect();
    let squares: Vec<u16> = a.iter().map(|&x| mul(x, x)).collect();
    let both = secret::secret(&a, &squares, &secret::inverse_roots())?;
    let key = keys.keys[0].as_ref()?;
    let sealed = key.seal(s, b"label", &[7; 32], 0, &[9; 32])?;
    Some(key.open(&secret::pack(&both[..1024]))?.unseal(b"label", &sealed) == Some([7; 32]))
}

/// N - 2f parties in both branches open all seeds, or a key, and one party fewer does not.
#[test]
fn the_budget_is_exact_on_a_false_log() {
    for n in 4..=9 {
        let edge = n - 2 * ((n - 1) / 3);
        let plays: [fn(usize, usize) -> Option<bool>; 3] =
            [|n, k| two_records(n, k, true), |n, k| two_records(n, k, false), |n, k| go_and_void(n, k, 4)];
        for play in plays {
            assert_eq!((play(n, edge), play(n, edge - 1)), (Some(true), None), "{n} parties");
        }
        // A fork after the results comes too late, since the second branch then signs go.
        assert_eq!(go_and_void(n, edge, 5), None, "{n} parties");
    }
}

/// The phase ends with a key, and all erase. Then the last "fallen" parties fall, and the first f + 1 start again on
/// their old bytes, beside joins of the fallen ones on new keys. The first twin signs void, and the others sign no
/// second content. With "test" the crate refuses the carry of another run, and without it the host overwrites the run.
fn another_list(n: usize, timely: bool, fallen: usize, test: bool) -> Option<bool> {
    use varve_keys::Step;
    let plan = Plan { views: 2, spare: 0, first: 2, every: 1, count: 1, timely };
    let w = World::new(n, plan, Seeds::Fixed("resets"));
    let (s, id) = (&w.setup, |i: usize| &w.identities[i]);
    let (table, carries) = prepare(&w, &[]);
    let new = |(j, carry)| varve_keys::Member::new(s, j, &table, carry?).ok();
    let mut real: Vec<_> = (1..).zip(carries).filter_map(new).collect();
    let (mut seen, mut contexts) = (vec![Posts::new()], vec![Vec::new()]);
    for k in 0..10 {
        let post = |(i, m): (usize, &mut varve_keys::Member)| {
            m.round(s, id(i), &log::deliver(&seen[k], i as u16 + 1)).unwrap()
        };
        let posts = real.iter_mut().enumerate().map(post).collect();
        seen.push(posts);
        contexts.push(real.iter().map(|m| m.posted().1).collect());
    }
    let Ok(End::Keys(keys, _)) = real[0].finish(s, &log::deliver(&seen[10], 1)) else { panic!("no key") };
    assert!(real.iter().all(|m| m.erased()));

    let fresh = |i: usize| if i < n - fallen { w.fresh[i] } else { [i as u8; 32] };
    let mut again: Vec<_> =
        (0..n).map(|i| varve::Member::at(s, id(i), i as u16 + 1, &fresh(i)).unwrap()).collect();
    let joins: Posts = (0..n).map(|i| again[i].round(s, id(i), &[]).unwrap()).collect();
    let mut carry = |i: usize| {
        again[i].round(s, id(i), &log::deliver(&joins, i as u16 + 1)).unwrap();
        again[i].take_carry().unwrap()
    };
    let forged: Vec<_> = (n - fallen..n).map(|i| (i, count::signer(carry(i).seed()).unwrap().0)).collect();
    let mut twins = Vec::new();
    for i in 0..s.f + 1 {
        let carry = carry(i);
        let run = if test { *carry.run() } else { table.head.run };
        let carry = varve::lab::renamed(carry, s.sid, run);
        twins.push(varve_keys::Member::new(s, i as u16 + 1, &table, carry).ok()?);
    }
    let name = hash::batch(&table.root(), 1, &set_bytes(&[]));
    let draft = |i: usize, k: usize, post: &[u8]| Draft::of(i as u16 + 1, contexts[k][i], post);
    let signed_again = |k: usize| {
        let mut posts = seen[k].clone();
        for (i, key) in &forged {
            let d = draft(*i, k, &seen[k][*i]);
            posts[*i] = log::seal(key, d.sender, &d.context, d.step, &d.body, &d.parts, &[0; 32]).unwrap();
        }
        posts
    };
    let forge = |k: usize, step: Step, body: &[u8]| {
        log::seal(&forged[k].1, forged[k].0 as u16 + 1, &name, step as u8, body, &[], &[0; 32]).unwrap()
    };
    let mut voids = vec![Vec::new(); n];
    (0..fallen).for_each(|k| voids[forged[k].0] = forge(k, Step::Decide, &[]));
    for (i, m) in twins.iter_mut().enumerate() {
        let mut post = m.round(s, id(i), &[]).unwrap();
        let last = if timely && i > 0 { 6 } else { 1 };
        for k in 1..=last {
            let (a, b) = (draft(i, k, &post), draft(i, k, &seen[k][i]));
            assert!((a.step, a.body, a.parts) == (b.step, b.body, b.parts), "a second content");
            if k < last {
                post = m.round(s, id(i), &log::deliver(&signed_again(k), i as u16 + 1)).unwrap();
            }
        }
    }
    let mut bad = signed_again(1);
    bad[n - 1] = forge(fallen - 1, Step::Join, &[1]);
    voids[0] = twins[0].round(s, id(0), &log::deliver(&bad, 1)).unwrap();
    let mut seeds = vec![Vec::new(); n];
    for (i, m) in twins.iter_mut().enumerate() {
        seeds[i] = m.round(s, id(i), &log::deliver(&voids, i as u16 + 1)).ok()?;
    }
    opens(&w, &seen, &seeds, &keys)
}

/// One doubled party and T - 1 late falls open a key if twins read the phase under another join list.
#[test]
fn the_phase_reads_the_list_of_its_table() {
    for n in 4..=9 {
        let t = n - (n - 1) / 3;
        for timely in [false, true] {
            let got = [(t - 1, false), (t - 1, true), (t - 2, false)]
                .map(|(k, test)| another_list(n, timely, k, test));
            assert_eq!(got, [Some(true), None, None], "{n} parties");
        }
    }
}
