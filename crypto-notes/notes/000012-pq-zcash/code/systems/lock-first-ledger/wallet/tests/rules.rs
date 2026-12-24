//! Honest transactions meet both relations, and each attack fails at the check that is meant to stop it.
use base::{failed, set_hints, without, Dg};
use lock_first_wallet::hash::{h, tag, Dom};
use lock_first_wallet::{device::*, host::*, sample::*, statement::*, *};
use prover::circuit::{Cx, Mode, Shape};
use prover::{field::kmul, prove::*, verify::verify};

type Pair = (HostWitness, DeviceWitness);

/// Names of the failed checks of both parts.
fn check((w, dev): &Pair) -> Vec<&'static str> {
    failed();
    let mut c = Cx::native();
    host(&mut c, &host_public(&w.statement.digest(), &w.aux), w);
    let mut d = Cx::native();
    device(&mut d, &w.aux.digest(), dev);
    let mut names = failed();
    names.dedup();
    assert_eq!(names.is_empty(), c.ok && d.ok);
    names
}

/// The attack fails only at this check, and passes when the check is deleted.
fn stopped_by(name: &'static str, p: &Pair) {
    assert_eq!(check(p), [name]);
    assert!(without(&[name], || check(p)).is_empty());
}

fn ledger(epochs: usize) -> (Ledger, Opening) {
    let mut l = Ledger::new(1);
    let n = l.new_note(70, 100, 0, false);
    (0..epochs).for_each(|_| l.close_epoch(&[]));
    (l, n)
}
const CAPPED: Source = Source::Note { exact: false };

fn spend(l: &mut Ledger, y: u64, n: Opening, s: Source) -> Pair {
    let v = n.value;
    l.transaction(AUDIT, y, [Use::Spend(n, s), Use::Dummy], [Some(v), Some(0)], 0, None)
}

/// Denial data that name the first value of a forged entry on note n, filed at epoch y.
fn forged(l: &mut Ledger, n: &Opening, y: u64, late: u64) -> (Denial, Opening, u64) {
    let entry = [nullifier(&n.key(), y), l.rng.dg()];
    (Denial { present: 1, epoch: y, entry, sd: l.rng.dg(), slot: 1, tag: [5, 6], second: 0, late }, n.clone(), y)
}

#[test]
fn honest() {
    assert!(check(&payment(3)).is_empty());
    // a deposit with two dummies, in each mode
    for mode in [EXACT, DEADLINE, AUDIT] {
        let (mut l, _) = ledger(1);
        assert!(check(&l.transaction(mode, 1, [Use::Dummy, Use::Dummy], [Some(u64::MAX), Some(0)], 0, None)) == ["R5.balance"]);
        assert!(check(&l.transaction(mode, 1, [Use::Dummy, Use::Dummy], [Some(4), Some(5)], -9, None)).is_empty());
    }
    // a checkpoint slot followed by a spend covers twice the lookups
    let (mut l, n) = ledger(28);
    let uses = [Use::Checkpoint(n.clone(), CAPPED, 14), Use::Spend(n.clone(), Source::Previous { start: 14 })];
    assert!(check(&l.transaction(AUDIT, 29, uses, [Some(70), Some(0)], 0, None)).is_empty());
    // a checkpoint that is published, and then spent from
    let t = l.transaction(EXACT, 29, [Use::Checkpoint(n.clone(), CAPPED, 14), Use::Dummy], [None, Some(0)], 0, None);
    assert!(check(&t).is_empty());
    let pos = l.append(&t.0.statement.outputs[0], 0, 29, true);
    let source = Source::Leaf { start: 14, salt: t.0.slots[0].emit_salt, cap: 0, pos, exact: true };
    assert!(check(&spend(&mut l, 29, n, source)).is_empty());
}

#[test]
fn denial_and_jump() {
    let mut l = Ledger::new(2);
    let n = l.new_note(70, 100, 0, false);
    l.close_epoch(&[]);
    l.close_epoch(&[nullifier(&n.key(), 1)]);
    l.close_epoch(&[]);
    stopped_by("R3.gap", &spend(&mut l, 4, n.clone(), CAPPED));
    let jump = |l: &mut Ledger, late| {
        let d = forged(l, &n, 1, late);
        let mut t = l.transaction(EXACT, 4, [Use::Checkpoint(n.clone(), CAPPED, 1), Use::Dummy], [None, Some(0)], 0, Some(d));
        let s = &mut t.0.slots[0];
        (s.jump, s.emit) = (1, 2);
        t.0.statement.outputs[0] = checkpoint(&n.key(), 2, &s.emit_salt);
        t
    };
    assert!(check(&jump(&mut l, 1)).is_empty());
    stopped_by("R6.jump", &jump(&mut l, 0));
    let mut t = jump(&mut l, 1);
    t.0.slots[0].jump = 0;
    stopped_by("R4.emit", &t);
    // a jump that lands too far, one that skips another note's entry, and one whose lookups stop short
    let mut t = jump(&mut l, 1);
    t.0.slots[0].emit = 3;
    t.0.statement.outputs[0] = checkpoint(&n.key(), 3, &t.0.slots[0].emit_salt);
    stopped_by("R6.jump", &t);
    let mut t = jump(&mut l, 1);
    t.0.statement.denial.entry = [[7; 4], nullifier(&n.key(), 1)];
    t.0.statement.denial.second = 1;
    stopped_by("R6.jump", &t);
    let mut t = jump(&mut l, 1);
    t.0.slots[0].lookups[0].used = 0;
    stopped_by("R6.jump", &t);

    // a denial of an entry with the right tag, and of a value that the opening does not explain
    let mut d = forged(&mut l, &n, 3, 0);
    d.0.tag = tag(&l.account.tk, &d.0.sd, d.0.slot, &n.leaf());
    stopped_by("R6.tag", &l.transaction(EXACT, 4, [Use::Dummy, Use::Dummy], [Some(0), Some(0)], 0, Some(d)));
    let mut d = forged(&mut l, &n, 3, 0);
    d.0.second = 1;
    stopped_by("R6.value", &l.transaction(EXACT, 4, [Use::Dummy, Use::Dummy], [Some(0), Some(0)], 0, Some(d)));
}

#[test]
fn sources() {
    let (mut l, n) = ledger(2);
    let mut other = n.clone();
    other.value = 71;
    stopped_by("R2.path", &spend(&mut l, 1, other, CAPPED));
    stopped_by("R2.path", &spend(&mut l, 1, n.clone(), Source::Note { exact: true }));
    let over = l.new_note(101, 100, 0, false);
    stopped_by("R2.cap", &spend(&mut l, 1, over, CAPPED));
    // an exact leaf whose lookups start after its birth
    let e = l.new_note(5, 0, 0, true);
    let mut t = spend(&mut l, 1, e, Source::Note { exact: true });
    t.0.slots[0].start = 7;
    stopped_by("R2.birth", &t);
    // junk checkpoints: one for the future, one above its cap
    for (start, cap, name) in [(9, 100, "R2.start"), (1, 69, "R2.cap")] {
        let salt = l.rng.dg();
        let pos = l.append(&checkpoint(&n.key(), start, &salt), cap, 1, false);
        stopped_by(name, &spend(&mut l, 2, n.clone(), Source::Leaf { start, salt, cap, pos, exact: false }));
    }
    stopped_by("R2.previous", &spend(&mut l, 1, n.clone(), Source::Previous { start: 0 }));
    let uses = [Use::Dummy, Use::Spend(n.clone(), Source::Previous { start: 0 })];
    stopped_by("R2.previous", &l.transaction(AUDIT, 1, uses, [Some(70), Some(0)], 0, None));
    let uses = [Use::Checkpoint(n.clone(), CAPPED, 1), Use::Spend(n.clone(), Source::Previous { start: 2 })];
    stopped_by("R2.previous", &l.transaction(AUDIT, 3, uses, [Some(70), Some(0)], 0, None));
    // a spend that leans on the checkpoint of another note
    let mut other = n.clone();
    other.value = 71;
    let uses = [Use::Checkpoint(n.clone(), CAPPED, 1), Use::Spend(other.clone(), Source::Previous { start: 1 })];
    stopped_by("R2.previous", &l.transaction(AUDIT, 2, uses, [Some(71), Some(0)], 0, None));
    // a slot that is both a spend and a checkpoint would not count as real
    let mut t = spend(&mut l, 1, other, CAPPED);
    t.0.slots[0].checkpoint = 1;
    stopped_by("kind", &t);
}

#[test]
fn lookups_entries_and_balance() {
    let (mut l, n) = ledger(3);
    stopped_by("R4.reach", &spend(&mut l, 5, n.clone(), CAPPED));
    let mut t = spend(&mut l, 4, n.clone(), CAPPED);
    t.0.slots[0].lookups[1].lo = [0; 4];
    t.0.slots[0].lookups[1].hi = [!0; 4];
    stopped_by("R3.path", &t);
    let mut t = spend(&mut l, 4, n.clone(), CAPPED);
    t.0.statement.entries[0][1] = [7; 4];
    stopped_by("R4.entry", &t);
    let mut t = spend(&mut l, 4, n.clone(), CAPPED);
    t.0.statement.tags[0][1] ^= 1;
    fill_aux(&mut t.0, &mut t.1);
    stopped_by("R4.tag", &t);
    let mut t = spend(&mut l, 4, n.clone(), CAPPED);
    t.0.statement.outputs[1] = [7; 4];
    stopped_by("R5.output", &t);
    stopped_by("R5.emitted", &l.transaction(AUDIT, 4, [Use::Spend(n.clone(), CAPPED), Use::Dummy], [None, Some(70)], 0, None));
    // sums that agree only modulo 2^64
    stopped_by("R5.balance", &l.transaction(AUDIT, 4, [Use::Spend(n.clone(), CAPPED), Use::Dummy], [Some(u64::MAX), Some(71)], 0, None));
    // a spend without the keys: the device opens the link as a dummy, or under other keys
    let mut t = spend(&mut l, 4, n.clone(), CAPPED);
    t.1.links[0].real = 0;
    stopped_by("device.link", &t);
    fill_aux(&mut t.0, &mut t.1);
    stopped_by("host.link", &t);
}

/// One part alone fails only at this check, and passes when the check is deleted.
fn part_stopped_by(name: &'static str, part: impl Fn(&mut Cx)) {
    let run = || {
        failed();
        part(&mut Cx::native());
        let mut names = failed();
        names.dedup();
        names
    };
    assert_eq!(run(), [name]);
    assert!(without(&[name], run).is_empty());
}
/// What a selection returns when its bit is k.
fn mix(k: u64, x: &Dg, y: &Dg) -> Dg {
    std::array::from_fn(|i| x[i] ^ kmul(k, x[i] ^ y[i]))
}

#[test]
fn both_ends_of_a_gap() {
    let mut l = Ledger::new(4);
    let n = l.new_note(70, 100, 0, false);
    let nf = nullifier(&n.key(), 0);
    l.close_epoch(&[nf, [0; 4], [!0; 4]]);
    let below = spend(&mut l, 2, n.clone(), CAPPED);
    stopped_by("R3.gap", &below);
    let mut above = below.clone();
    let g = l.gaps[0].iter().find(|g| g.lo == nf).unwrap();
    let path = l.tree.path(&h(Dom::Gap, &[&[0][..], &g.lo, &g.hi, &[g.ends]].concat()));
    above.0.slots[0].lookups[0] = Lookup { path, ..g.clone() };
    stopped_by("R3.gap", &above);
    // two flags that pack to zero, one of them not a bit, would drop an end
    set_hints(vec![("ends", vec![2, 1])]);
    stopped_by("ends.bit", &below);
    let half = (0..63).fold((2, 1), |(s, p), _| (kmul(s, s), kmul(p, kmul(s, s)))).1;
    assert_eq!(kmul(half, 2), 1);
    set_hints(vec![("ends", vec![1, half])]);
    stopped_by("ends.bit", &above);
}

#[test]
fn entries_outputs_and_flows() {
    let (mut l, n) = ledger(3);
    let mut t = spend(&mut l, 4, n.clone(), CAPPED);
    t.0.statement.entries[0][0] = [7; 4];
    stopped_by("R4.entry", &t);
    // a dummy slot that shows another note's entry
    let mut t = l.transaction(EXACT, 4, [Use::Dummy, Use::Dummy], [Some(0), Some(0)], 0, None);
    t.0.statement.entries[1] = [nullifier(&n.key(), 4), nullifier(&n.key(), 5)];
    stopped_by("R4.entry", &t);
    // an output that takes its string from slot 1
    let from_second = |l: &mut Ledger, uses| {
        let mut t = l.transaction(EXACT, 4, uses, [None, Some(0)], 0, None);
        let s = &t.0.slots[1];
        (t.0.outputs[0].slot, t.0.statement.outputs[0]) = (1, checkpoint(&s.note.key(), s.emit, &s.emit_salt));
        t
    };
    assert!(check(&from_second(&mut l, [Use::Dummy, Use::Checkpoint(n.clone(), CAPPED, 3)])).is_empty());
    stopped_by("R5.emitted", &from_second(&mut l, [Use::Checkpoint(n.clone(), CAPPED, 3), Use::Dummy]));
    // a checkpoint slot brings no value, and the outflow counts
    stopped_by("R5.balance", &l.transaction(EXACT, 4, [Use::Checkpoint(n.clone(), CAPPED, 3), Use::Dummy], [None, Some(70)], 0, None));
    stopped_by("R5.balance", &l.transaction(AUDIT, 4, [Use::Spend(n.clone(), CAPPED), Use::Dummy], [Some(70), Some(0)], 1, None));
    // an epoch beyond 2^32, and two sources at once
    let salt = l.rng.dg();
    let pos = l.append(&checkpoint(&n.key(), 1 << 32, &salt), 0, 3, true);
    stopped_by("epoch.range", &spend(&mut l, 4, n.clone(), Source::Leaf { start: 1 << 32, salt, cap: 0, pos, exact: true }));
    let uses = [Use::Checkpoint(n.clone(), CAPPED, 1), Use::Spend(n.clone(), Source::Previous { start: 1 })];
    let mut t = l.transaction(AUDIT, 2, uses, [Some(70), Some(0)], 0, None);
    t.0.slots[1].from_checkpoint = 1;
    stopped_by("source", &t);
}

#[test]
fn denials_need_data_and_keys() {
    let mut l = Ledger::new(5);
    let n = l.new_note(70, 100, 0, false);
    l.close_epoch(&[]);
    l.close_epoch(&[nullifier(&n.key(), 1)]);
    // a jump with the fields of a denial but no denial
    let mut d = forged(&mut l, &n, 1, 1);
    d.0.present = 0;
    stopped_by("R6.jump", &l.transaction(EXACT, 3, [Use::Checkpoint(n.clone(), CAPPED, 2), Use::Dummy], [None, Some(0)], 0, Some(d)));
    // a denial without the keys
    let d = forged(&mut l, &n, 3, 0);
    let honest = l.transaction(EXACT, 4, [Use::Dummy, Use::Dummy], [Some(0), Some(0)], 0, Some(d));
    assert!(check(&honest).is_empty());
    let mut t = honest.clone();
    t.1.links[SLOTS].sk = [7; 4];
    stopped_by("device.link", &t);
    fill_aux(&mut t.0, &mut t.1);
    stopped_by("host.link", &t);
    let mut t = honest.clone();
    t.1.links[SLOTS].real = 0;
    fill_aux(&mut t.0, &mut t.1);
    stopped_by("host.link", &t);
    // a slot number that reaches into the rest of the tweak
    let mut t = honest.clone();
    t.0.statement.denial.slot = 256;
    fill_aux(&mut t.0, &mut t.1);
    stopped_by("slot.sum", &t);
    set_hints(vec![("slot.sum", vec![256, 0, 0, 0, 0, 0, 0, 0])]);
    stopped_by("slot.bit", &t);
}

#[test]
fn the_mode_decides_the_tag() {
    let (mut l, n) = ledger(1);
    let mut t = spend(&mut l, 1, n.clone(), CAPPED);
    t.0.statement.mode = 3;
    fill_aux(&mut t.0, &mut t.1);
    stopped_by("mode.range", &t);
    let mut t = spend(&mut l, 1, n, CAPPED);
    t.0.statement.tags[0][0] ^= 1;
    fill_aux(&mut t.0, &mut t.1);
    stopped_by("R4.tag", &t);
    for (digits, name) in [([0, 0], "mode.sum"), ([2, 0], "mode.bit")] {
        set_hints(vec![("mode.sum", digits.to_vec())]);
        stopped_by(name, &t);
    }
}

#[test]
fn flags_are_bits() {
    let (mut l, n) = ledger(1);
    let host_part = |w: HostWitness| move |c: &mut Cx| host(c, &host_public(&w.statement.digest(), &w.aux), &w);
    // a spend flag of 2 would double the value under a fresh nullifier
    let mut w = l.transaction(AUDIT, 1, [Use::Spend(n.clone(), CAPPED), Use::Dummy], [Some(140), Some(0)], 0, None).0;
    let s = &mut w.slots[0];
    let shown = mix(2, &h(Dom::Dummy, &s.dummy_seed), &n.key());
    (s.spend, w.statement.entries[0]) = (2, [nullifier(&shown, 1), nullifier(&shown, 2)]);
    w.aux.links[0] = mix(2, &h(Dom::NoLink, &s.r), &w.aux.links[0]);
    part_stopped_by("kind.bit", host_part(w));
    let mut w = l.transaction(EXACT, 1, [Use::Checkpoint(n.clone(), CAPPED, 1), Use::Dummy], [None, Some(0)], 0, None).0;
    let o = &mut w.outputs[0];
    (o.emitted, w.statement.outputs[0]) = (2, mix(2, &commitment(&o.rcm, &o.pk, 0), &w.statement.outputs[0]));
    part_stopped_by("output.bit", host_part(w));
    let mut w = spend(&mut l, 1, n.clone(), CAPPED).0;
    w.slots[1].exact = 2;
    part_stopped_by("bit", host_part(w));
    let mut dev = spend(&mut l, 1, n, CAPPED).1;
    dev.links[0].real = 2;
    dev.aux.links[0] = mix(2, &h(Dom::NoLink, &dev.links[0].r), &dev.aux.links[0]);
    part_stopped_by("link.bit", |c| device(c, &dev.aux.digest(), &dev));
}

#[test]
fn public_words() {
    let ((w, dev), (other, _)) = (payment(3), payment(4));
    part_stopped_by("public", |c| host(c, &host_public(&other.statement.digest(), &w.aux), &w));
    part_stopped_by("public", |c| host(c, &host_public(&w.statement.digest(), &other.aux), &w));
    part_stopped_by("public", |c| device(c, &other.aux.digest(), &dev));
}

/// Whether the proof from this witness verifies under its own public words, and under altered ones.
fn proved(shape: &str, build: impl Fn(&mut Cx)) -> [bool; 2] {
    let sh = Shape::parse(shape);
    let table = |mode| {
        let mut c = Cx::new(mode, &sh);
        build(&mut c);
        c.finish()
    };
    let (circuit, w) = (table(Mode::Setup).1.unwrap(), table(Mode::Witness).0);
    let (x, mut y) = (w.x, w.x);
    y[1] ^= 1;
    let p = prove_dbg(&circuit, &circuit.vk, w, &[1, 0, 0, 0], false, &mut Dbg::default()).unwrap();
    [verify(&circuit, &x, &p).0, verify(&circuit, &y, &p).0]
}

#[test]
fn proofs() {
    let both = |(w, dev): &Pair| {
        let a = proved(HOST_SHAPE, |c| host(c, &host_public(&w.statement.digest(), &w.aux), w));
        [a, proved(DEVICE_SHAPE, |c| device(c, &w.aux.digest(), dev))]
    };
    let mut t = payment(3);
    assert_eq!(both(&t), [[true, false]; 2]);
    (t.0.statement.flow_out, t.0.statement.tags[1][0]) = (6, 0);
    fill_aux(&mut t.0, &mut t.1);
    assert_eq!(both(&t), [[false; 2]; 2]);
}

#[test]
fn edges() {
    let (mut l, n) = ledger(3);
    // a spend that leans on a dummy slot with the same note
    let mut t = spend(&mut l, 4, n.clone(), CAPPED);
    let mut u = l.transaction(EXACT, 4, [Use::Dummy, Use::Spend(n.clone(), Source::Previous { start: 3 })], [Some(70), Some(0)], 0, None);
    (u.0.slots[0].note, u.0.slots[0].emit) = (n.clone(), 3);
    stopped_by("R2.previous", &u);
    // every commitment counts, and no emitted string does
    t.0.outputs[1].value = 5;
    t.0.outputs[1].slot = 1;
    t.0.statement.outputs[1] = commitment(&t.0.outputs[1].rcm, &t.0.outputs[1].pk, 5);
    stopped_by("R5.balance", &t);
    let mut t = l.transaction(EXACT, 4, [Use::Checkpoint(n.clone(), CAPPED, 3), Use::Dummy], [None, Some(0)], 0, None);
    t.0.outputs[0].value = 5;
    assert!(check(&t).is_empty());
    // epochs that would wrap
    stopped_by("epoch.range", &l.transaction(EXACT, 1 << 32, [Use::Dummy, Use::Dummy], [Some(0), Some(0)], 0, None));
    for field in 0..2 {
        let mut t = l.transaction(EXACT, 4, [Use::Dummy, Use::Dummy], [Some(0), Some(0)], 0, None);
        *[&mut t.0.statement.denial.epoch, &mut t.0.slots[0].emit][field] = !0;
        stopped_by("epoch.range", &t);
    }
    // a tag that is wrong in one word can be denied
    for word in 0..2 {
        let mut d = forged(&mut l, &n, 3, 0);
        d.0.tag = tag(&l.account.tk, &d.0.sd, d.0.slot, &n.leaf());
        d.0.tag[word] ^= 1;
        assert!(check(&l.transaction(EXACT, 4, [Use::Dummy, Use::Dummy], [Some(0), Some(0)], 0, Some(d))).is_empty());
    }
    // listed values that lie next to the nullifier
    let mut l = Ledger::new(6);
    let n = l.new_note(70, 100, 0, false);
    let [a, b, c, d] = nullifier(&n.key(), 0);
    l.close_epoch(&[[a - 1, b, c, d], [a + 1, b, c, d]]);
    assert!(check(&spend(&mut l, 2, n, CAPPED)).is_empty());
}
