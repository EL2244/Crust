//! Seeds that differ by known values at one honest party (proofs/stateless-keygen.md, section 6). Party 3 is corrupt and
//! the coordinator lies. The hidden seed is the same at all honest parties, so one point of the squares gives each a.
use attacks_stateless::committee::Committee;
use attacks_stateless::steps::*;
use attacks_stateless::{report, roomy};
use mldsa::ring::{add, mul, sub};
use nunatak_stateless::engine::{interpolate, point, rand_share, weight};
use nunatak_stateless::keygen::key::{self, VALUES, inverse};
use nunatak_stateless::keygen::seeds::{self, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request};
use nunatak_stateless::oracle::Key;

/// The other three parties give their points and end the run. Party v sent shown = (a + da)^2 - (m + dm) + x (z + dz)
/// on its shares, where it read theirs[l] in the place of seed l. The points of the others fix a^2 - m + x z at v, so
/// the difference gives the share of a at v, and with the share of party 3 each a.
fn read(
    c: &mut Committee,
    a: &PartA,
    list: &Listed,
    v: usize,
    shown: &[u32],
    theirs: &[Key; 4],
) -> Result<String, Refused> {
    let others: [usize; 3] =
        [0, 1, 2, 3].into_iter().filter(|&i| i != v).collect::<Vec<_>>().try_into().expect("three");
    let w = window(c, 0, others);
    let points = each(c, &others, |c, p| accept(c, p, list, a.items(p), w))?;
    let truth = interpolate(&others, &[&points[0].1, &points[1].1, &points[2].1], point(v));
    let first = kd0(c, list);
    let held = seeds::set_seeds(&first, list, 3, &c.insider().bytes(list, &a.items(3), &[]));
    let moved = |name: &[u8]| {
        (0..3).filter(|&l| l != v).fold(vec![0; VALUES], |sum, l| {
            let change = less(&stream(&theirs[l], &first, name), &stream(&held[l], &first, name));
            plus(&sum, &change.iter().map(|&x| mul(x, weight(l, v))).collect::<Vec<u32>>())
        })
    };
    let (da, dm, dz) = (moved(b"trit"), moved(b"square-mask"), moved(b"square-zero"));
    let known = |i: usize| add(sub(mul(da[i], da[i]), dm[i]), mul(point(v), dz[i]));
    let share = |i: usize| mul(sub(sub(shown[i], truth[i]), known(i)), inverse(mul(2, da[i])));
    let at_v: Vec<u32> = (0..VALUES).map(share).collect();
    let own = rand_share(&held, 3, &key::label(&key::first_view(&first, 0), b"trit"), VALUES);
    let end = run(c, a, list, others)?;
    Ok(forgery(end.ready(c), key_of(&interpolate(&[v, 3], &[&at_v, &own], 0))))
}

/// Party 3 hands on its parts, and signs a second table. Party 1 marks a list with it, and is then shown the list with the first table, with
/// the item of party 3 only if handed is true.
fn two_tables(handed: bool) -> Result<String, Refused> {
    let mut c = Committee::new("two tables", Some(3), true);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let mut b = PartA { hellos: a.hellos.clone(), dealings: a.dealings.clone() };
    b.dealings[3] = me.deal(&[7; 64], &a.hellos);
    let (list, second) = (a.list(&[0, 3]), b.list(&[0, 3]));
    squares(&mut c, &a, &a.list(&[0, 1]), [0, 1, 2])?;
    let (accepts, opened) = squares(&mut c, &b, &second, [0, 1, 2])?;
    let commit = Request::Commit { certificate: c.certify(&second, &accepts), opened, windows: Vec::new() };
    assert!(matches!(c.ask(1, &commit), Ok(Reply::Commit { sig: Some(_), .. })));
    let (w, deals) =
        (window(&c, 0, [0, 1, 2]), a.items(1).into_iter().filter(|d| handed || d.0.from != 3).collect());
    let (_, shown) = accept(&mut c, 1, &list, deals, w)?;
    let mut bytes = me.bytes(&list, &a.items(3), &[]);
    (0..3).for_each(|l| bytes.put(3, l, &seeds::contribution(&[7; 64], l)));
    let theirs = seeds::set_seeds(&kd0(&c, &list), &list, 3, &bytes);
    read(&mut c, &a, &list, 1, &shown, &theirs)
}

#[test]
fn a_mark_on_a_second_table() {
    roomy(|| {
        report("no item of the dealer", &outcome(two_tables(false)), "party 1 answers List with Missing");
        report("with the item of the dealer", &outcome(two_tables(true)), "forgery false");
    })
}

/// The listed dealer 0 loses its disk after the end and draws anew. These holders forward to it. A forward of party 1
/// leaves out its contribution to set 1, and the new one goes to party 3 in a deal. After its repair party 0 is asked
/// for its points of the squares.
fn new_seed(holders: &[usize]) -> Result<String, Refused> {
    let mut c = Committee::new("a newer seed", Some(3), true);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let list = a.list(&[0, 1]);
    let end = run(&mut c, &a, &list, [0, 1, 2])?;
    c.draw(0, 1);
    let request = Request::Forward { list: list.clone(), hello: hello(&mut c, 0) };
    let forwards = each(&mut c, holders, |c, h| match c.ask(h, &request) {
        Ok(Reply::Forward(f)) => Ok(f),
        other => Err(refused("Forward", h, other)),
    })?;
    match c.ask(0, &end.repair(Vec::new(), forwards.clone())) {
        Ok(Reply::Final { .. }) => {}
        other => return Err(refused("Repair", 0, other)),
    }
    let windows = vec![window(&c, 0, [0, 1, 2])];
    let shown = match c.ask(0, &Request::List { list: list.clone(), deals: Vec::new(), forwards, windows }) {
        Ok(Reply::Accept { mut points, .. }) => points.remove(0),
        other => return Err(refused("List", 0, other)),
    };
    let dealt = deal(&mut c, 0, &a.hellos[3..]);
    let mut bytes = me.bytes(&list, &a.items(3), &[]);
    bytes.put(0, 1, &contribution_in(&me.open(&dealt.header, &dealt.items[0]).expect("its item"), 0, 3, 1));
    let theirs = seeds::set_seeds(&kd0(&c, &list), &list, 3, &bytes);
    read(&mut c, &a, &list, 0, &shown, &theirs)
}

#[test]
fn a_byte_from_a_newer_seed() {
    roomy(|| {
        report("one holder forwards", &outcome(new_seed(&[1])), "party 0 answers Repair with Missing");
        report("two holders forward", &outcome(new_seed(&[1, 2])), "forgery false");
    })
}

/// Party 1 is shown the dealers 0 and 3 in this order, and the others in the order 0, 3. The seed of set 2 hashes the
/// contributions of both, and the hidden seed that of dealer 0 alone. In the order 0, 3 the same requests pass, and
/// leave nothing to read.
fn order(dealers: [usize; 2]) -> Result<String, Refused> {
    let mut c = Committee::new("the order of dealers", Some(3), true);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let (list, turned, w) = (a.list(&[0, 3]), a.list(&dealers), window(&c, 0, [0, 1, 2]));
    let (_, shown) = accept(&mut c, 1, &turned, a.items(1), w)?;
    let theirs = seeds::set_seeds(&kd0(&c, &list), &turned, 3, &me.bytes(&list, &a.items(3), &[]));
    read(&mut c, &a, &list, 1, &shown, &theirs)
}

#[test]
fn dealers_in_another_order() {
    roomy(|| {
        report("the order 3, 0", &outcome(order([3, 0])), "party 1 answers List with Order");
        report("the order 0, 3", &outcome(order([0, 3])), "forgery false");
    })
}
