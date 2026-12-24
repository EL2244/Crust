use super::*;
use crate::fq;
use crate::keys::{Long, Terms};
use crate::program::{Family, Op, Parties, Program, QUOTIENT_BITS, SUMS};

/// All parties of a run of the link, with dealt points in place of seeds.
struct Sim {
    plan: Plan,
    f: usize,
    stores: Vec<Store>,
    states: Vec<State>,
    coins: Stream,
}

/// Where a cheating dealer, party 0, departs.
#[derive(Clone, Copy, PartialEq)]
enum Lie {
    None,
    Tie,
    Pair,
    Note(usize),
    Quotient,
    Part(usize),
    FittedNote,
    Tree(bool),
    ShortTie,
    ShortNote(usize),
    ShortFitted,
    ShortQuotient,
}

impl Sim {
    fn word(&mut self) -> u64 {
        let mut b = [0; 8];
        self.coins.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    /// Shares values on random polynomials of degree f, and tells them to the parties that know the wire.
    fn share(&mut self, w: Wire, values: &Data) {
        let (n, node) = (self.stores.len(), self.plan.nodes[w.0].clone());
        let e = Small::of(n);
        let mut points: Vec<Data> = Vec::new();
        match values {
            Data::Words(v) => {
                let tail = if node.count % 64 == 0 { !0 } else { (1u64 << (node.count % 64)) - 1 };
                let mut all = vec![vec![0u64; e.m * v.len()]; n];
                for i in 0..v.len() {
                    let keep = if i + 1 == v.len() { tail } else { !0 };
                    let terms: Vec<u64> = (0..e.m * self.f).map(|_| self.word() & keep).collect();
                    for j in 0..n {
                        all[j][i] = v[i];
                        for (at, term) in terms.iter().enumerate() {
                            let x = (0..at / e.m + 1).fold(1 << (at % e.m), |y, _| e.mul(y, j as u8 + 1));
                            (0..e.m)
                                .filter(|c| x >> c & 1 == 1)
                                .for_each(|c| all[j][c * v.len() + i] ^= term);
                        }
                    }
                }
                points.extend(all.into_iter().map(Data::Words));
            }
            Data::Residues(v) if node.ring == Ring::Short => {
                let mut terms = vec![0; self.f * v.len()];
                fp::residues(&mut self.coins, &mut terms);
                let at =
                    |i: usize, x| (0..self.f).fold(0, |y, d| fp::mul(fp::add(y, terms[self.f * i + d]), x));
                let of = |j| (0..v.len()).map(|i| fp::add(v[i], at(i, j as u32 + 1))).collect();
                points.extend((0..n).map(|j| Data::Residues(of(j))));
            }
            Data::Residues(v) => {
                let terms: Vec<u32> = (0..self.f * v.len()).map(|_| hash::below_q(&mut self.coins)).collect();
                let at = |i: usize, x| {
                    (0..self.f).fold(0, |y, d| ring::mul(ring::add(y, terms[self.f * i + d]), x))
                };
                let of = |j| (0..v.len()).map(|i| ring::add(v[i], at(i, j as u32 + 1))).collect();
                points.extend((0..n).map(|j| Data::Residues(of(j))));
            }
            Data::K(v) => {
                let terms: Vec<K> = (0..self.f * v.len()).map(|_| K::draw(&mut self.coins)).collect();
                let at = |i: usize, x: K| {
                    (0..self.f).fold(K::ZERO, |y, d| y.plus(&terms[self.f * i + d]).times(&x))
                };
                let of = |j| (0..v.len()).map(|i| v[i].plus(&at(i, K::embed(e, j as u8 + 1)))).collect();
                points.extend((0..n).map(|j| Data::K(of(j))));
            }
            _ => unreachable!(),
        }
        for (j, p) in points.into_iter().enumerate() {
            self.stores[j].points[w.0] = p;
            if node.known >> j & 1 == 1 {
                self.stores[j].values[w.0] = copy(values);
            }
        }
    }

    fn publish(&mut self, p: Place, data: &Data) {
        let public = self.plan.steps[p.0].public.unwrap();
        self.stores.iter_mut().for_each(|s| s.publics[public.0] = copy(data));
    }

    /// The value of lane i of a wire over K, from the points of all parties.
    fn open(&self, of: impl Fn(&Store) -> K) -> K {
        let (n, e) = (self.stores.len(), Small::of(self.stores.len()));
        (0..n).fold(K::ZERO, |s, j| {
            s.plus(&of(&self.stores[j]).times(&K::embed(e, e.lagrange((1 << n) - 1, j))))
        })
    }
}

fn copy(d: &Data) -> Data {
    match d {
        Data::Words(x) => Data::Words(x.clone()),
        Data::Residues(x) => Data::Residues(x.clone()),
        Data::K(x) => Data::K(x.clone()),
        _ => Data::None,
    }
}

fn planes(values: &[u32], bit: usize) -> Data {
    let mut out = vec![0u64; values.len().div_ceil(64)];
    values.iter().enumerate().for_each(|(i, v)| out[i / 64] |= ((v >> bit) as u64 & 1) << (i % 64));
    Data::Words(out)
}

/// Parties 0 and 1 deal count residues each. Parties 0 to f also hold short numbers in one sum, under given factors
/// (a shift by one lane, times 5) and under direct ones. Party 0 and the last one deal residues modulo p, on sides in two
/// parts and with the factors 1 and 7. It gives whether the products, the last claims and both gaps hold.
fn run(n: usize, f: usize, count: usize, lie: Lie, without: u64) -> [bool; 3] {
    let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: 1 };
    let all = (1 << n) - 1;
    let mut p =
        Program::new(&terms, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: true });
    let gamma =
        |bits: &[Wire]| bits.iter().enumerate().map(|(i, b)| (*b, gamma_weight(i))).collect::<Vec<_>>();
    let dealt: Vec<(Wire, Vec<Wire>)> = (0..2)
        .map(|d| {
            let xi = p.source(Family::Known(d, 0), Ring::Residue, count);
            let bits: Vec<Wire> = (0..23).map(|_| p.input(d, Ring::Bit, count, 1)).collect();
            let tie = p.tie(xi);
            p.numbers(d, &gamma(&bits), Factors::Direct(tie, 1));
            (xi, bits)
        })
        .collect();
    let side = p.given(Ring::Residue, count, 2, 0);
    let (tie, given, short) = (p.tie(side), p.factors(count, 0), [1, 2, 4, 8, 16, 32, 8, 72, 0, 144]);
    let held: Vec<Vec<Wire>> = (0..f + 1)
        .map(|j| {
            let bits: Vec<Wire> =
                short.iter().map(|_| p.source(Family::Known(j, 0), Ring::Bit, count)).collect();
            let weighed: Vec<_> = bits.iter().copied().zip(short).collect();
            p.numbers(j, &weighed, given);
            p.numbers(j, &weighed[..4], Factors::Direct(tie, 77));
            bits
        })
        .collect();
    let shorts: Vec<_> = [(0, 1), (n - 1, 7)]
        .map(|(d, factor)| {
            let xi = [count, 3].map(|len| p.source(Family::Known(d, 0), Ring::Short, len));
            let bits: Vec<_> = (0..10).map(|i| (p.input(d, Ring::Bit, count + 3, 1), 1 << i)).collect();
            let tie = p.tie_parts(&xi);
            p.numbers(d, &bits, Factors::Direct(tie, factor));
            (d, factor, xi, bits, tie)
        })
        .into();
    let plan = p.finish().unwrap();
    let none = |k: usize| (0..k).map(|_| Data::None).collect::<Vec<_>>();
    let (wires_, publics, steps) = (plan.nodes.len(), plan.publics.len(), plan.steps.len());
    let store = |_| Store {
        points: none(wires_),
        values: none(wires_),
        publics: none(publics),
        handed: none(steps),
        stars: Vec::new(),
    };
    let coins = hash::oracle("seed-engine/test", &[&[n as u8]]);
    let mut s = Sim { f, stores: (0..n).map(store).collect(), states: Vec::new(), coins, plan: plan.clone() };
    for (i, node) in plan.nodes.iter().enumerate().filter(|(_, node)| matches!(node.op, Op::Drawn(..))) {
        let values = match node.ring {
            Ring::Bit => planes(&(0..node.count).map(|_| s.word() as u32).collect::<Vec<_>>(), 0),
            Ring::Residue => Data::Residues((0..node.count).map(|_| hash::below_q(&mut s.coins)).collect()),
            Ring::K => Data::K((0..node.count).map(|_| K::draw(&mut s.coins)).collect()),
            Ring::Short => Data::Residues((0..node.count).map(|_| P::draw(&mut s.coins).0[0]).collect()),
            _ => continue,
        };
        s.share(Wire(i), &values);
    }
    for (d, (xi, bits)) in dealt.iter().enumerate() {
        let mut xi = s.stores[d].value(*xi).residues().to_vec();
        if lie == Lie::Pair || (d == 0 && matches!(lie, Lie::Tie | Lie::FittedNote | Lie::Tree(_))) {
            xi[count - 1] = ring::add(xi[count - 1], if d == 0 { 1000 } else { Q - 1000 });
        }
        let b: Vec<u32> = xi.iter().map(|x| preimage(*x)).collect();
        bits.iter().enumerate().for_each(|(i, w)| s.share(*w, &planes(&b, i)));
    }
    for (d, factor, xi, bits, _) in &shorts {
        let xi = xi.iter().flat_map(|&w| s.stores[*d].value(w).residues().to_vec());
        // Small residues take their second names.
        let mut v: Vec<u32> = xi.map(|x| fp::mul(x, fp::inverse(*factor))).collect();
        v.iter_mut().filter(|x| **x < 3).for_each(|x| *x += fp::MOD);
        if *d == 0 && matches!(lie, Lie::ShortTie | Lie::ShortFitted) {
            v[count + 1] = fp::add(fp::reduce(v[count + 1]), 5);
        }
        bits.iter().enumerate().for_each(|(i, w)| s.share(w.0, &planes(&v, i)));
    }
    let number = |j: usize, l: usize, k: usize| -> u32 {
        (0..k)
            .map(|i| short[i] * (s.stores[j].value(held[j][i]).words()[l / 64] >> (l % 64) & 1) as u32)
            .sum()
    };
    let total =
        |l| (0..f + 1).map(|j| 5 * number(j, (l + 1) % count, 10) + 77 * number(j, l, 4)).sum::<u32>();
    let total = Data::Residues((0..count).map(total).collect());
    s.share(side, &total);
    let (link, rid, g) = (link(&plan), [3; 64], [4; 64]);
    for j in 0..n {
        let state = State::start(&plan, j, &mut s.stores[j], without);
        s.states.push(state);
    }
    let enter = |s: &mut Sim, owner: usize, w: Wire| {
        let values = copy(s.stores[owner].value(w));
        s.share(w, &values);
    };
    let sums: Vec<_> = link.dealers.iter().flat_map(|d| d.sums.iter().map(|x| (d.owner, *x))).collect();
    assert_eq!(sums.len(), f + 3);
    sums.iter().for_each(|(owner, x)| enter(&mut s, *owner, x.nu_bits));
    let (first, second) = (Data::K(vec![K::draw(&mut s.coins)]), Data::K(vec![K::draw(&mut s.coins)]));
    s.publish(link.coins[0], &first);
    for j in 0..n {
        s.states[j].weigh(&plan, &rid, &s.stores[j]);
        assert_eq!(s.states[j].sums(&plan, j, &mut s.stores[j]), Err(Abort::Order));
        let shift = |w: &Vec<u32>| (0..count).map(|l| ring::mul(5, w[(l + count - 1) % count])).collect();
        s.states[j].factors[0] = s.states[j].weights[tie.0].iter().map(shift).collect();
        s.states[j].sums(&plan, j, &mut s.stores[j]).unwrap();
    }
    for (owner, d) in sums {
        let mut e = s.stores[owner].handed[d.gaps.0].residues().to_vec();
        if (owner, d.modulus) == (0, 1) {
            match lie {
                Lie::ShortNote(t) => e[t] = fp::add(e[t], 1),
                Lie::ShortFitted => (0..SHORT_SUMS).for_each(|t| {
                    e[t] = fp::sub(e[t], fp::mul(5, s.states[0].weights[shorts[0].4.0][t][count + 1]));
                }),
                Lie::ShortQuotient => {
                    let mut k = s.stores[0].value(d.quotients).words().to_vec();
                    k[9] ^= 1 << 43;
                    s.stores[0].values[d.quotients.0] = Data::Words(k);
                }
                _ => {}
            }
        }
        if (owner, d.modulus) == (0, 0) {
            match lie {
                Lie::Note(t) => e[t] = ring::add(e[t], 1),
                Lie::FittedNote | Lie::Tree(_) => (0..SUMS).for_each(|t| {
                    e[t] = ring::sub(e[t], ring::mul(1000, s.states[0].weights[0][t][count - 1]));
                }),
                Lie::Quotient => {
                    let mut k = s.stores[0].value(d.quotients).words().to_vec();
                    k[6] ^= 4;
                    s.stores[0].values[d.quotients.0] = Data::Words(k);
                }
                _ => {}
            }
        }
        s.publish(d.gaps, &Data::Residues(e));
        enter(&mut s, owner, d.quotients);
    }
    s.publish(link.coins[1], &second);
    if let Lie::Tree(fit) = lie {
        s.states[0].lie = Some(fit);
    }
    for j in 0..n {
        s.states[j].prove(&plan, j, &rid, &g, &mut s.stores[j]);
    }
    for d in &link.dealers {
        let (mask, out) = wires(&plan, d.list);
        let mut values = s.stores[d.owner].value(out).k().to_vec();
        if let (Lie::Part(at), 0) = (lie, d.owner) {
            let at = at % values.len();
            values[at] = values[at].plus(&K::ONE);
        }
        let listed = values.iter().zip(s.stores[d.owner].value(mask).k()).map(|(v, m)| v.plus(m)).collect();
        s.publish(d.list, &Data::K(listed));
        s.share(out, &Data::K(values));
    }
    let (mut gap, mut short_gap) = (F::ZERO, P::ZERO);
    for j in 0..n {
        s.states[j].rows(&plan, &mut s.stores[j]);
        gap = gap.plus(&s.states[j].gap(&plan, &s.stores[j], 0, 1).f()[0].scale(fq::lagrange(all, j)));
        let part = s.states[j].gap(&plan, &s.stores[j], 1, 1).p()[0];
        short_gap = short_gap.plus(&part.scale(fp::lagrange_at(all, j, 0)));
    }
    let (mut products, mut last) = (true, true);
    for d in &link.dealers {
        for i in 0..d.depth {
            let row = |s: &Store| {
                s.point(d.left).k()[i].times(&s.point(d.right).k()[i]).plus(&s.point(d.claims).k()[i])
            };
            products &= s.open(row) == K::ZERO;
        }
        last &= s.open(|s| s.point(d.last).k()[0]) == K::ZERO;
    }
    [products, last, gap == F::ZERO && short_gap == P::ZERO]
}

#[test]
fn true_ties_leave_zeros() {
    for (n, f, count) in [(3, 1, 1), (3, 1, 200), (5, 2, 64), (7, 2, 333), (17, 8, 70), (3, 1, 9000)] {
        assert_eq!(run(n, f, count, Lie::None, 0), [true; 3]);
    }
}

#[test]
fn each_lie_leaves_a_row_or_the_gap() {
    assert_eq!(run(3, 1, 100, Lie::None, 0), [true; 3]);
    assert_eq!(run(3, 1, 100, Lie::Tie, 0), [true, true, false]);
    for t in 0..SUMS {
        assert_eq!(run(3, 1, 100, Lie::Note(t), 0), [false, true, false]);
    }
    assert_eq!(run(3, 1, 100, Lie::FittedNote, 0), [false, true, true]);
    assert_eq!(run(3, 1, 100, Lie::Quotient, 0), [false, true, true]);
    for at in [0, 1, 2, 3, 4, 5, 77, 154, 155] {
        assert_ne!(run(3, 1, 100, Lie::Part(at), 0), [true; 3]);
    }
}

#[test]
fn each_lie_modulo_p_leaves_a_row_or_the_gap() {
    assert_eq!(run(3, 1, 100, Lie::ShortTie, 0), [true, true, false]);
    for t in 0..SHORT_SUMS {
        assert_eq!(run(3, 1, 100, Lie::ShortNote(t), 0), [false, true, false]);
    }
    assert_eq!(run(3, 1, 100, Lie::ShortFitted, 0), [false, true, true]);
    assert_eq!(run(3, 1, 100, Lie::ShortQuotient, 0), [false, true, true]);
}

/// The most numbers at the greatest values and factors leave a quotient of 31 bits.
#[test]
fn quotients_modulo_p_fit() {
    let most = crate::program::MOST_NUMBERS as u64 * 1023 * 1020;
    assert!(
        most / 1021 + 1 < 1 << crate::program::SHORT_QUOTIENT_BITS && 1021u64.wrapping_mul(P_INVERSE) == 1
    );
}

#[test]
fn a_lie_reaches_the_last_claim_unless_a_coin_is_known_ahead() {
    assert_eq!(run(3, 1, 100, Lie::Tree(false), 0), [true, false, true]);
    assert_eq!(run(3, 1, 100, Lie::Tree(true), 0), [true, false, true]);
    assert_eq!(run(3, 1, 100, Lie::Tree(true), rule::TREE_COINS), [true; 3]);
}

#[test]
fn a_zero_coordinate_is_borne() {
    let leaves: Vec<K> = (0..11).map(|i| K([i + 2, i, 1, 5])).chain([K::ONE; 4]).collect();
    assert_eq!(
        tree::round(leaves.clone(), [K::ZERO, K([9, 9, 9, 9])]),
        tree::round(leaves, [K::ONE, K([9, 9, 9, 9])])
    );
}

#[test]
fn ties_of_two_dealers_cancel_without_a_weight_for_each() {
    assert_eq!(run(5, 2, 100, Lie::Pair, 0), [true, true, false]);
    assert_eq!(run(5, 2, 100, Lie::Pair, rule::TIE_WEIGHTS), [true; 3]);
}

#[test]
fn preimages_and_chains_hold() {
    for x in (0..Q).step_by(341).chain([1022, 1023, Q - 2, Q - 1]) {
        let b = preimage(x);
        assert!(b >> 23 == 0 && b - (b >> 10) == x && (x == Q - 1 || b + 1 - ((b + 1) >> 10) > x));
    }
    assert_eq!((Q as u64).wrapping_mul(Q_INVERSE), 1);
    let weights = [1, 0, 1023, 9, 72, 13, 4092, 0x7f_ffff];
    let chain = Chain::new(&weights);
    let mut rows = chain.room();
    rows[0][5] = K([7, 1, 2, 9]);
    chain.run(&mut rows);
    for (w, row) in weights.iter().zip(&chain.rows) {
        let got = row.map_or(K::ZERO, |r| rows[r][5]);
        assert_eq!(got, K([7, 1, 2, 9]).power(&[*w as u64, 0, 0, 0]).plus(&K::ONE));
    }
}

/// The powers of the second coin and two coins of the tree, from the text of Algorithm 3.
#[test]
fn coins_follow_the_specification() {
    let (terms, all) = (Terms { n: 3, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 }, 7);
    let mut p =
        Program::new(&terms, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: true });
    let (x, side) = (p.source(Family::Known(0, 0), Ring::Bit, 8), p.source(Family::All, Ring::Residue, 8));
    let tie = p.tie(side);
    p.numbers(0, &[(x, 1)], Factors::Direct(tie, 1));
    let plan = p.finish().unwrap();
    let publics = plan.publics.iter().map(|_| Data::K(vec![K([5, 6, 7, 8])])).collect();
    let store =
        Store { points: Vec::new(), values: Vec::new(), publics, handed: Vec::new(), stars: Vec::new() };
    let (rid, g, mut reply) = ([3; 64], [4; 64], Vec::new());
    K([5, 6, 7, 8]).encode(&mut reply);
    let (powers, mut s) =
        (State::expand(&plan, &rid, &g, &store), hash::oracle("seed-engine/coin", &[&rid, &[2], &reply]));
    for t in 0..SUMS {
        let base = K::node(2).power(&K::draw(&mut s).0);
        assert_eq!(powers.inverses[0][t].times(&base), K::ONE);
        let leaf = |row: &[Row], lane: usize| row[lane / LANES][lane % LANES].plus(&K::ONE);
        assert_eq!(leaf(&powers.fixed[0][0], 23 * t + 11).times(&base.power(&[2046, 0, 0, 0])), K::ONE);
        let last = base.power(&[Q as u64, 0, 0, 0]).power(&[1 << 42, 0, 0, 0]);
        assert_eq!(leaf(&powers.fixed[0][1], QUOTIENT_BITS * t + 42).times(&last), K::ONE);
    }
    let (mut coins, mut h) = (tree::Coins::new(&g, 2, true), g);
    for i in 1..3u64 {
        let (part, mut bytes) = ([K([i, 1, 2, 3]), K([4, 5, 6, i])], Vec::new());
        part.iter().for_each(|x| x.encode(&mut bytes));
        let mut s = hash::oracle("seed-engine/link", &[&g, &[2], &[i as u8, 0], &h, &bytes]);
        s.squeeze(&mut h);
        assert_eq!(coins.next(&part), K::draw(&mut s));
    }
}

/// The weights by BelowQ on the pages of the text, past the end of three buffers.
#[test]
fn weights_follow_the_pages() {
    let (coin, mut key) = (|| hash::oracle("seed-engine/test", &[]), [0; 64]);
    coin().squeeze(&mut key);
    let mut bytes = vec![0; 100 * 1088];
    for (p, page) in bytes.chunks_mut(1088).enumerate() {
        hash::oracle("seed-engine/long", &[&key, &(p as u128).to_le_bytes()]).squeeze(page);
    }
    let strings = bytes.as_chunks::<3>().0.iter().map(|b| u32::from_le_bytes([b[0], b[1], b[2] & 127, 0]));
    let (want, mut weights): (Vec<u32>, _) =
        (strings.filter(|&x| x < Q).collect(), Weights::new(&mut coin()));
    const { assert!(30_000 > 16 * Weights::BLOCKS) }
    assert_eq!([weights.values(7, false), weights.values(29_993, false)].concat(), want[..30_000]);
    let strings = bytes.as_chunks::<2>().0.iter().map(|b| u16::from_le_bytes(*b) as u32 & 1023);
    let (want, mut weights): (Vec<u32>, _) =
        (strings.filter(|&x| x < 1021).collect(), Weights::new(&mut coin()));
    assert_eq!([weights.values(7, true), weights.values(44_993, true)].concat(), want[..45_000]);
}

/// Ties that stand at the start still wait for the inputs of the N_t.
#[test]
fn the_first_coin_opens_after_round_one() {
    let (terms, all) = (Terms { n: 3, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 }, 7);
    let mut p =
        Program::new(&terms, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: true });
    let (x, side) = (p.source(Family::Known(0, 0), Ring::Bit, 8), p.source(Family::All, Ring::Residue, 8));
    let tie = p.tie(side);
    p.numbers(0, &[(x, 1)], Factors::Direct(tie, 1));
    let plan = p.finish().unwrap();
    let link = link(&plan);
    assert_eq!((plan.ready(link.dealers[0].sums[0].nu_bits), plan.round(link.coins[0])), (1, 2));
    assert_eq!((plan.round(link.dealers[0].sums[0].gaps), plan.round(link.coins[1])), (3, 4));
}
