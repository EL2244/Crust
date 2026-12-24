//! Tests of the adder, altered closes, and the attacks of Section F.3 on the scheme and on its variants.
use crate::{adder::adder, field::*, keccak::h, proof::*, scheme::*, World};

/// Whether the adder's constraints all vanish on terms and a target of the given width.
fn adder_accepts(terms: &[u64], target: u64, width: usize) -> bool {
    let bits = |x: u64| (0..width).map(|b| (x >> b & 1) as u128).collect::<Vec<_>>();
    let terms: Vec<_> = terms.iter().map(|&x| bits(x)).collect();
    let mut batch = Batch::new(&[1]); // at most 64 constraints, so each keeps its own bit of the result
    adder(&terms.iter().map(|x| &x[..]).collect::<Vec<_>>(), &bits(target), &mut batch);
    batch.finish() == 0
}

pub fn adder_tests() {
    for (width, most) in [(1, 16), (2, 9), (3, 5), (4, 4), (5, 3)] {
        let (mask, mut cases, mut wrong) = ((1u64 << width) - 1, 0, 0);
        for n in 1..=most {
            for x in 0..1u64 << (width * (n + 1)) {
                let w: Vec<u64> = (0..=n).map(|j| x >> (width * j) & mask).collect();
                let right = w[1..].iter().sum::<u64>() & mask == w[0];
                cases += 1;
                wrong += (adder_accepts(&w[1..], w[0], width) != right) as u32;
            }
        }
        println!("adder, all inputs of {width} bits and 1 to {most} terms: {wrong} wrong verdicts of {cases}");
    }
    let (mut good, mut bad, mut cases) = (0, 0, 0);
    for n in 1..=32 {
        for t in 0..12u8 {
            let mut a: Vec<u64> = h(12, "a", &[&[n as u8, t]], 8 * n).chunks(8).map(u64le).collect();
            if t < 2 {
                a.fill((t as u64).wrapping_neg())
            }
            let sum = a.iter().fold(0u64, |x, y| x.wrapping_add(*y));
            good += adder_accepts(&a, sum, 64) as u32;
            for c in (0..64).flat_map(|j| [1, 3, !0, n as u64 | 1].map(|c| c << j)) {
                bad += adder_accepts(&a, sum.wrapping_add(c), 64) as u32;
                cases += 1;
            }
        }
    }
    println!("adder, 64 bits and 1 to 32 terms: true sum accepted {good} of 384, wrong sum accepted {bad} of {cases}");
}

fn altered_closes(p: &Params) {
    let w = World::new(p, 3, 1);
    let answers: Vec<_> = (0..3).map(|i| w.answer(p, &w.flow, i, BUILD).unwrap()).collect();
    let sg = close(p, &w.roster, &flow_digest(p, &table(p, &w.flow)), w.total, b"m", &answers);
    println!("honest close accepted: {}", ver(p, &w.roster, w.total, b"m", &sg));
    println!("its digest: {:016x}", u64le(&h(24, "close", &[&sg], 8)));
    println!("second answer equals the first: {}", w.answer(p, &w.flow, 1, BUILD).unwrap() == answers[1]);
    println!("other total accepted: {}", ver(p, &w.roster, w.total + 1, b"m", &sg));
    println!("total plus 2^64 accepted: {}", ver(p, &w.roster, w.total + (1 << 64), b"m", &sg));
    println!("other message accepted: {}", ver(p, &w.roster, w.total, b"n", &sg));
    let swapped = [w.roster[1].clone(), w.roster[0].clone(), w.roster[2].clone()];
    println!("unsorted roster accepted: {}", ver(p, &swapped, w.total, b"m", &sg));
    println!("one byte more accepted: {}", ver(p, &w.roster, w.total, b"m", &[&sg[..], &[0]].concat()));
    println!("one byte less accepted: {}", ver(p, &w.roster, w.total, b"m", &sg[..sg.len() - 1]));
    // every eighth byte of the first body's public fields, and a spread of bytes over the rest
    let places: Vec<usize> = (0..400).step_by(8).chain((400..sg.len()).step_by(131)).chain([sg.len() - 1]).collect();
    let passed = places.iter().filter(|&&i| {
        let mut x = sg.clone();
        x[i] ^= 1 << (i % 8);
        ver(p, &w.roster, w.total, b"m", &x)
    });
    println!("one bit flipped, {} places, accepted: {}", places.len(), passed.count());
    let mut forged = w.flow.clone();
    forged[1][0][CT] ^= 1;
    println!("party answers a flow with an altered post in its name: {}", w.answer(p, &forged, 1, BUILD).is_some());
    let mut keys = w.keys.clone();
    keys[2][CT] ^= 1;
    println!(
        "party posts to a key that alpha does not name: {}",
        flow1(p, &w.parties[0], &w.roster, &keys, 0).is_some()
    );
}

/// Two corrupt parties agree on a false s, and each proves its own number correct.
fn false_slope(p: &Params) {
    let w = World::new(p, 2, 2);
    let (lab, digest) = (p.lab(&w.roster), flow_digest(p, &table(p, &w.flow)));
    let pd = [0, 1].map(|i| pads(p, w.parties[i].s2, &w.roster, &lab, i));
    let (a, b) = (pd[0][1], pd[1][0]);
    let line = (a.0 ^ b.0 ^ 1 << 40, a.1 ^ b.1);
    let total = (w.total as u64).wrapping_add(a.0).wrapping_sub(b.0 ^ line.0) as i64 as i128;
    let ctx = p.ctx(&lab, &digest, total, b"m");
    let bodies = [0, 1].map(|i| body(p, &w.parties[i], &w.roster, &lab, &ctx, i, &[line; 2], &pd[i], BUILD).unwrap());
    let sg = [digest.clone(), bodies[0].to_bytes(0, false), bodies[1].to_bytes(1, false)].concat();
    println!("false s, total off by 2^40: {}", (total - w.total).abs() == 1 << 40);
    println!("  accepted without the check on edges: {}", check(p, &w.roster, total, b"m", &digest, &bodies, false));
    println!("  accepted with it: {}", check(p, &w.roster, total, b"m", &digest, &bodies, true));
    println!("  accepted as a closing proof: {}", ver(p, &w.roster, total, b"m", &sg));
    let late = (line.0, line.1 ^ mul(p.challenge(&lab, 0, 1, line.0, line.1), 1 << 40));
    let bodies = [0, 1].map(|i| body(p, &w.parties[i], &w.roster, &lab, &ctx, i, &[late; 2], &pd[i], BUILD).unwrap());
    println!("  accepted with N' fitted to an earlier x: {}", check(p, &w.roster, total, b"m", &digest, &bodies, true));
    let mut other = pd[0].clone();
    other[1].0 ^= 1;
    let made = body(p, &w.parties[0], &w.roster, &lab, &ctx, 0, &[line; 2], &other, BUILD);
    println!("proof made with a pad that the seed does not give: {}", made.is_some());
}

/// Bodies of colluding parties in the given order, which skip the refusals. Party 0 runs with first and run.
fn bodies(p: &Params, first: &Params, parties: &[Party], total: i128, run: Run) -> (Vec<Vec<u8>>, Vec<Body>) {
    let roster: Vec<_> = parties.iter().map(|s| s.cv.clone()).collect();
    let lab = p.lab(&roster);
    let ctx = p.ctx(&lab, &[0; 32], total, b"m");
    let with = |i: usize| if i == 0 { (first, run) } else { (p, BUILD) };
    let pd: Vec<_> = (0..roster.len()).map(|i| pads(with(i).0, parties[i].s2, &roster, &lab, i)).collect();
    let make = |i: usize| {
        let lines: Vec<Pad> = (0..roster.len()).map(|j| (pd[i][j].0 ^ pd[j][i].0, pd[i][j].1 ^ pd[j][i].1)).collect();
        body(with(i).0, &parties[i], &roster, &lab, &ctx, i, &lines, &pd[i], with(i).1).unwrap()
    };
    let bs = (0..roster.len()).map(make).collect();
    (roster, bs)
}

/// Whether Ver accepts the close of these parties.
fn accepted(p: &Params, first: &Params, parties: &[Party], total: i128, run: Run) -> bool {
    let (roster, bs) = bodies(p, first, parties, total, run);
    let sg: Vec<u8> = bs.iter().enumerate().flat_map(|(i, b)| b.to_bytes(i, false)).collect();
    ver(p, &roster, total, b"m", &[&[0; 32], &sg[..]].concat())
}

/// Party 0 proves a statement that breaks one group of constraints.
fn false_statements(p: &Params) {
    let force = Run { cheat: Cheat::Force, ..BUILD };
    let k = p.v.d + 2;
    let w = World::new(p, k, 5);
    println!("{k} parties, made directly, accepted: {}", accepted(p, p, &w.parties, w.total, BUILD));
    let raise = |b: &mut Body, _: &mut [u8]| b.z = b.z.wrapping_add(1);
    println!("  z + 1: {}", accepted(p, p, &w.parties, w.total + 1, Run { alter: Some(&raise), ..force }));
    let at = (p.witness_bits(k) - 52) / 8 - 8 * p.partial_sums(k);
    let partial = |b: &mut Body, x: &mut [u8]| {
        b.z = b.z.wrapping_add(1);
        let s = u64le(&x[at..]).wrapping_add(1);
        x[at..at + 8].copy_from_slice(&s.to_le_bytes());
    };
    println!(
        "  partial sum and z + 1: {}",
        accepted(p, p, &w.parties, w.total + 1, Run { alter: Some(&partial), ..force })
    );
    let mut richer = w.parties.clone();
    richer[0].v += 1;
    println!("  value and z + 1: {}", accepted(p, p, &richer, w.total + 1, force));
    let w = World::new(p, 9, 6);
    let (steps, mut passed) = (p.generator_steps(8), 0);
    for n in 0..steps[0] {
        // the advert with the faulty c is made until it comes first in the roster
        let faulty = Params { fault: Some((1, n)), ..p.clone() };
        let mut x = w.parties.clone();
        x[0] = (0..).map(|idx| advert(&faulty, &[9; 32], idx, x[0].v)).find(|a| a.cv < x[1].cv).unwrap();
        assert!(!early(p, &x[0].cv, x[0].s, x[0].s2, x[0].v));
        passed += accepted(p, &faulty, &x, w.total, force) as u32;
    }
    for n in 0..steps[1] {
        passed += accepted(p, &Params { fault: Some((2, n)), ..p.clone() }, &w.parties, w.total, force) as u32;
    }
    println!("9 parties, one false step of G, {} places, accepted: {passed}", steps[0] + steps[1]);
}

/// True proofs, made for a context that Ver must refuse.
fn false_contexts(p: &Params) {
    let w = World::new(p, 2, 7);
    let x = &w.parties;
    println!("proved for another total, accepted: {}", accepted(p, p, x, w.total + 1, BUILD));
    for (sign, name) in [(1, "plus"), (-1, "minus")] {
        println!("proved for the total {name} 2^64, accepted: {}", accepted(p, p, x, w.total + (sign << 64), BUILD));
    }
    let swapped = [x[1].clone(), x[0].clone()];
    println!("proved for an unsorted roster, accepted: {}", accepted(p, p, &swapped, w.total, BUILD));
    let twice = [x[0].clone(), x[0].clone()];
    println!("proved for a repeated advert, accepted: {}", accepted(p, p, &twice, 2 * x[0].v as i128, BUILD));
    println!("proved for a roster of one, accepted: {}", accepted(p, p, &x[..1], x[0].v as i128, BUILD));
    let list = |k: u16, n: usize| (0..k).map(|i| [&i.to_be_bytes()[..], &vec![0; n - 2]].concat()).collect::<Vec<_>>();
    println!(
        "rosters of 4096 and 4097 adverts, and of adverts one byte longer, pass: {} {} {}",
        p.roster_ok(&list(4096, 128)),
        p.roster_ok(&list(4097, 128)),
        p.roster_ok(&list(2, 129))
    );
    // Party 1 takes any s. Party 0 takes its own pad for s, so that x drops out and N' can meet the check on the edge.
    let lab = p.lab(&w.roster);
    let pd = [0, 1].map(|i| pads(p, x[i].s2, &w.roster, &lab, i));
    let (a, b) = (pd[0][1], pd[1][0]);
    let second = (a.0 ^ b.0 ^ 1 << 40, 0);
    let y = b.1 ^ mul(p.challenge(&lab, 0, 1, second.0, second.1), b.0 as u128);
    let total = (w.total as u64).wrapping_add(a.0).wrapping_sub(b.0 ^ second.0) as i64 as i128;
    let ctx = p.ctx(&lab, &[0; 32], total, b"m");
    let lines = [(a.0, a.1 ^ y), second];
    let bs = [0, 1].map(|i| body(p, &x[i], &w.roster, &lab, &ctx, i, &[lines[i]; 2], &pd[i], BUILD).unwrap());
    println!("two pairs (s, N') on one edge, accepted: {}", check(p, &w.roster, total, b"m", &[0; 32], &bs, true));
}

/// x_0 x_1 = c on a witness of 12 bits.
struct Product(u128);
impl Relation for Product {
    fn witness_bits(&self) -> usize {
        12
    }
    fn constraints(&self) -> usize {
        1
    }
    fn extend(&self, q: &[u128], one: u128) -> Vec<u128> {
        vec![q[0], q[1], one * self.0]
    }
    fn eval(&self, e: &[u128], b: &mut Batch) {
        b.push(mul(e[0], e[1]) ^ e[2])
    }
}

/// The late proof alone.
fn false_proofs(p: &Params) {
    let (v, salt, one) = (&p.v, [3; 32], Product(1));
    let make = |v: &ProofParams, w: u8, root, cheat| prove(v, &one, &[w, 0], b"st", &salt, root, cheat).unwrap();
    let ok = |v: &ProofParams, pf: &[u8]| verify(v, &one, pf, b"st", &salt);
    let nodes = |pf: &[u8]| opened_nodes(v, u128le(&pf[pf.len() - 20..])).len();
    let pf = (1..).map(|root| make(v, 3, root, Cheat::No)).find(|pf| nodes(pf) < v.max_nodes).unwrap();
    println!("proof of a product accepted: {}", ok(v, &pf));
    println!("  other relation: {}", verify(v, &Product(0), &pf, b"st", &salt));
    println!("  other statement: {}", verify(v, &one, &pf, b"su", &salt));
    println!("  other salt: {}", verify(v, &one, &pf, b"st", &[4; 32]));
    println!("  one byte more: {}", ok(v, &[&pf[..], &[0]].concat()));
    let n = pf.len() - 20;
    println!("  one byte more before D: {}", ok(v, &[&pf[..n], &[0], &pf[n..]].concat()));
    let passed = (0..pf.len()).step_by(16).chain(pf.len() - 20..pf.len()).chain([(v.tau - 1) * (16 * v.d + 4) + 1]);
    let (mut places, mut n) = (0, 0);
    for i in passed {
        let mut x = pf.clone();
        x[i] ^= 0x80;
        places += 1;
        n += ok(v, &x) as u32;
    }
    println!("  one bit flipped, {places} places, the padding and an unused bit of c_1 among them: {n}");
    println!("  no witness: {}", ok(v, &make(v, 1, 1, Cheat::Force)));
    println!("  no witness, and D chosen freely: {}", ok(v, &make(v, 1, 1, Cheat::Pick)));
    println!("  no witness, and a_1 chosen after D: {}", ok(v, &make(v, 1, 1, Cheat::Late)));
    println!("  trees that disagree on an unused bit: {}", ok(v, &make(v, 3, 1, Cheat::Split)));
    println!("  one zero bit too few: {}", {
        let weak = ProofParams { w: v.w - 1, ..*v };
        (1..=16).all(|root| ok(v, &make(&weak, 3, root, Cheat::No)))
    });
    let toy = ProofParams { tau: 2, depth: 4, w: 0, max_nodes: 8, ..*v };
    println!("  with two trees of 16 leaves: {}", ok(&toy, &make(&toy, 3, 1, Cheat::No)));
    println!("  with these, no witness and Delta = 0: {}", ok(&toy, &make(&toy, 1, 1, Cheat::Zero)));
}

/// Requests that party 0 must refuse.
fn refusals(p: &Params) {
    let w = World::new(p, 3, 8);
    let (tb, col) = (table(p, &w.flow), w.flow.iter().map(|r| r[0].clone()).collect::<Vec<_>>());
    let answers = |tb: &[u8], col: &[Vec<u8>]| {
        resp(p, &w.seeds[0], 0, w.parties[0].v, &w.roster, &w.keys, 0, tb, col, w.total, b"m", BUILD).is_some()
    };
    println!("party answers the true request: {}", answers(&tb, &col));
    let mut x = col.clone();
    x[1][CT] ^= 1;
    println!("  a post that the table does not hold: {}", answers(&tb, &x));
    let mut flow = w.flow.clone();
    flow[1][0].push(0);
    x[1] = flow[1][0].clone();
    println!("  a post one byte longer: {}", answers(&table(p, &flow), &x));
    println!("  a longer table: {}", answers(&[&tb[..], &[0; 32]].concat(), &col));
    println!("  one post more: {}", answers(&tb, &[&col[..], &col[1..2]].concat()));
    let swap = |a: &[Vec<u8>]| [a[0].clone(), a[2].clone(), a[1].clone()];
    let posts = |ro: &[Vec<u8>], keys: &[Vec<u8>], i| flow1(p, &w.parties[0], ro, keys, i).is_some();
    println!("party posts on an unsorted roster: {}", posts(&swap(&w.roster), &swap(&w.keys), 0));
    println!("  at another party's position: {}", posts(&w.roster, &w.keys, 1));
    println!("  with one key more: {}", posts(&w.roster, &[&w.keys[..], &w.keys[..1]].concat(), 0));
}

/// The finisher forges the post from party 1 to party 0, and asks party 0 twice.
fn filler(p: &Params) {
    let w = World::new(p, 2, 3);
    let lab = p.lab(&w.roster);
    let (ct, kk) = enc(&w.keys[0][..CT], &[7; 32]).unwrap();
    let known = (5, 6);
    let mut flow = w.flow.clone();
    flow[1][0] = seal(p, &ct, &p.kdf(&kk, &ct, &w.roster[1], &w.roster[0]), &lab, known);
    println!("forged post: the partner answers, and so releases its share: {}", w.answer(p, &flow, 1, BUILD).is_some());
    let answer = w.answer(p, &flow, 0, BUILD).unwrap();
    let declined = w.answer(p, &flow, 0, Run { filler: true, ..BUILD }).unwrap();
    let opened: Vec<u8> = answer.ct.iter().zip(&declined.ct).map(|(a, b)| a ^ b).collect();
    let b = Body::from_bytes(p, &[&answer.iv[..], &opened].concat(), 0, 2, true);
    let v = b.z.wrapping_sub(b.ed[1].0 ^ known.0) as i64;
    println!("  a filler under the lock reveals the value: {}", v == w.parties[0].v);
}

/// Two runs on one request, the second of which skips the least counter.
fn two_counters(p: &Params) {
    let w = World::new(p, 2, 4);
    let lab = p.lab(&w.roster);
    let ctx = p.ctx(&lab, &flow_digest(p, &table(p, &w.flow)), w.total, b"m");
    let pd = [0, 1].map(|i| pads(p, w.parties[i].s2, &w.roster, &lab, i));
    let line = (pd[0][1].0 ^ pd[1][0].0, pd[0][1].1 ^ pd[1][0].1);
    for (what, name) in [("the same root", BUILD.name), ("fresh randomness", &b"build 1, 16 fresh bytes"[..])] {
        let runs = [BUILD, Run { name, cheat: Cheat::Skip(1), ..BUILD }];
        let [a, b] = runs.map(|r| body(p, &w.parties[0], &w.roster, &lab, &ctx, 0, &[line; 2], &pd[0], r).unwrap());
        let found = witness_from_two(&p.v, p.witness_bits(2), &a.pf, &b.pf, &p.salt(&ctx, 0, &a.iv));
        let keys = found.map(|x| (u128le(&x), u128le(&x[16..])));
        println!(
            "skipped counter with {what} reveals s_1 and s_2: {}",
            keys == Some((w.parties[0].s, w.parties[0].s2))
        );
    }
}

pub fn run(p: &Params) {
    println!("{}", p.name);
    altered_closes(p);
    false_slope(p);
    false_statements(p);
    false_contexts(p);
    false_proofs(p);
    refusals(p);
    filler(p);
    two_counters(p);
}
