//! Roots, pieces, estimates, shares, rests and seeds, beside plain programs that follow the specification.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;

use glaze_helped::key::Store;
use glaze_helped::pieces::{self, Held, Laws};
use glaze_helped::rows::Kind::{Ramp, Teams, Triangle};
use glaze_helped::rows::{Plan, ROWS, Row, find};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::keccak::{Stream, Xof};
use mldsa::ring;
use pingo::ramp::subsets;
use std::collections::{HashMap, HashSet};

fn held(s: &Store) -> Held<'_> {
    Held { sid: &s.group().sid, salt: &s.group().salt, groups: s.held().0, seeds: s.held().1 }
}

/// The sets that can be active, by the table of kinds.
fn active(row: &Row, lists: &[u64], set: u64) -> bool {
    let meets = |m: usize| (set & lists[m]).count_ones();
    let last = lists.len().wrapping_sub(1);
    match row.kind {
        Ramp => set.count_ones() as usize == row.base.active,
        Teams => (0..lists.len()).all(|m| meets(m) == 1),
        Triangle => (0..last).all(|m| meets(m) == 1) && meets(last) == 2,
    }
}

#[test]
fn the_sets_that_can_be_active_are_those_of_the_table() {
    for row in ROWS.iter().filter(|r| r.base.n <= 19) {
        let (plan, lists, n) = (keys::plan(row), keys::lists(row), row.base.n);
        let count = (0..1u64 << n).filter(|&s| plan.can_be_active(s)).count();
        assert!((0..1u64 << n).all(|s| plan.can_be_active(s) == active(row, &lists, s)));
        let want = [pingo::params::choose(n, row.base.active), 3 << 8, 3 << (row.base.f - 1)];
        assert_eq!(count, want[row.kind as usize]);
        let (set, top) = (plan.rests(0).unwrap()[0], 1 << n);
        assert!(!plan.can_be_active(set | top) && !plan.can_be_active(set ^ 1 | top));
    }
}

/// Each set that can be active, or at 25 holders each tenth one.
fn sets(plan: &Plan) -> Vec<u64> {
    let all =
        subsets(plan.row().base.n, plan.row().base.active).into_iter().filter(|&s| plan.can_be_active(s));
    all.step_by(if plan.row().base.n > 19 { 10 } else { 1 }).collect()
}

/// The shares of each set that can be active sum to L times the sum of all pieces, the carried sums to this sum, and
/// each rest is one that key generation checks.
#[test]
fn shares_sum_to_the_key_and_the_check_covers_each_rest() {
    for row in ROWS.iter().filter(|r| r.base.t < 17 || r.kind == Ramp) {
        let plan = keys::plan(row);
        let ((stores, total), all, laws) =
            (keys::deal(&plan, &[1; 64]).unwrap(), sets(&plan), Laws::new(row));
        let (mut sums, mut carried) = (vec![vec![0i64; 2816]; all.len()], vec![0i64; 2816]);
        for (i, store) in stores.iter().enumerate() {
            let mine: Vec<_> = (0..all.len()).filter(|&a| (all[a] >> i) & 1 == 1).collect();
            let drawn =
                laws.draw(&plan, held(store), i, &mine.iter().map(|&a| all[a]).collect::<Vec<_>>()).unwrap();
            let listed = plan.rests(i).unwrap();
            assert!(listed.iter().all(|&s| plan.can_be_active(s) && (s >> i) & 1 == 1));
            let checked = laws.draw(&plan, held(store), i, &listed).unwrap();
            let rests: HashSet<_> = checked.shares.iter().map(|s| &s.1).collect();
            assert!(drawn.good && rests.len() == listed.len());
            for (both, &a) in drawn.shares.iter().zip(&mine) {
                assert!(rests.contains(&both.1));
                assert!(row.estimates[0].size > 0 || both.0 == both.1);
                sums[a].iter_mut().zip(both.0.as_flattened()).for_each(|(x, y)| *x += y);
            }
            carried.iter_mut().zip(drawn.carried.iter()).for_each(|(x, y)| *x += y);
        }
        let want: Vec<i64> = total.iter().map(|x| x * row.lcm()).collect();
        assert!(carried == total && sums.iter().all(|s| *s == want), "{row:?}");
    }
}

/// On a generated key, the shares of each turn less the fraction have t less a short vector as their image.
#[test]
fn generated_shares_fit_the_public_key() {
    let rows = [(Ramp, false, 7, 4), (Ramp, false, 9, 7), (Triangle, false, 7, 4), (Triangle, true, 7, 4)];
    for (kind, stock, n, a) in rows.into_iter().chain([(Ramp, false, 9, 9), (Teams, false, 19, 9)]) {
        let plan = keys::plan(&find(kind, stock, n, a).unwrap());
        let made = keys::generated(&mut Meter::new(n), &plan, Seeds::Fixed("fit"));
        let (g, (set, named)) = (&made.group, keys::sets(&plan, 1));
        let own = keys::keys(&made.stores, &set, &named);
        assert!(g.fraction.as_flattened().iter().all(|&x| x == 0) == stock);
        for turn in 0..plan.row().turns() {
            let mut sum = vec![[0; 256]; 11];
            for p in g.actives(turn) {
                let share = &own[p].turns()[turn].as_ref().unwrap().share;
                (0..5).for_each(|j| ring::add_assign(&mut sum[j], &share[j]));
            }
            assert_eq!(own.iter().filter(|k| k.turns()[turn].is_some()).count(), a);
            (0..5).for_each(|j| ring::sub_assign(&mut sum[j], &g.fraction[j]));
            let image = pingo::keygen::image_of(&g.public.rho, &sum);
            for (j, i) in (0..1536).map(|c| (c / 256, c % 256)) {
                let t = ring::reduce_signed(((g.public.t1[j][i] as i64) << 13) + g.public.t0[j][i]);
                assert!(ring::centre(ring::sub(t, image[j][i])).abs() < 120);
            }
        }
    }
}

/// In each turn a signer keeps the share and the shape of the rest that belong to the active set of this turn.
#[test]
fn each_turn_keeps_its_own_share_and_rest() {
    for (kind, stock, n, a) in [(Ramp, false, 7, 4), (Ramp, false, 9, 7), (Triangle, true, 7, 4)] {
        let row = find(kind, stock, n, a).unwrap();
        let plan = keys::plan(&row);
        let (stores, (set, named)) = (keys::deal(&plan, &[8; 64]).unwrap().0, keys::sets(&plan, 1));
        for k in keys::keys(&stores, &set, &named) {
            for (turn, kept) in k.turns().iter().enumerate().filter_map(|(t, x)| Some((t, x.as_ref()?))) {
                let active = k.group().actives(turn).iter().map(|&p| 1 << k.order()[p]).sum();
                let drawn =
                    Laws::new(&row).draw(&plan, held(&stores[k.party()]), k.party(), &[active]).unwrap();
                let (share, rest) = &*drawn.shares[0];
                let shape = pingo::shape::shape(&k.group().d, rest, row.scale()).unwrap();
                assert!(
                    kept.shape.rest == *rest
                        && kept.shape.kappa == shape.kappa
                        && kept.shape.phi == shape.phi
                );
                let scaled = kept.share.as_flattened().iter().map(|&x| ring::mul(x, row.scale() as u32));
                assert!(scaled.eq(share[..5].as_flattened().iter().map(|&x| ring::reduce_signed(x))));
            }
        }
    }
}

/// All seeds of a key, from the stores of some parties.
fn known(stores: &[&Store]) -> HashMap<u64, [u8; 32]> {
    let each = |s: &&Store| s.held().0.to_vec().into_iter().zip(s.held().1.as_chunks().0.to_vec());
    stores.iter().flat_map(each).collect()
}

/// Root(G), if all its seeds are known.
fn root(plan: &Plan, sid: &[u8], seeds: &HashMap<u64, [u8; 32]>, group: u64) -> Option<[u8; 64]> {
    let mut x = Xof::labelled(b"pingo/key-root").with(sid).with(&group.to_le_bytes());
    for g in subsets(plan.row().base.n, plan.level()).into_iter().filter(|g| g & group == group) {
        x.absorb(seeds.get(&g)?);
    }
    Some(x.digest64())
}

fn sample(variances: [u64; 2], mut s: Stream) -> Vec<i64> {
    let shape = gauss::Shape::new((variances[0], 1), (variances[1], 1), 5, 6);
    let (mut blocks, mut out) = (vec![[0; 136]; 320], [[0; 256]; 11]);
    blocks.iter_mut().for_each(|b| s.squeeze(b));
    let (one, two) = out.split_at_mut(5);
    assert!(shape.sample(&blocks, one, two));
    out.as_flattened().iter().map(|&x| x as i64).collect()
}

/// The piece of these holders, or with a label and variances the noise of a group.
fn drawn(s: &Store, seeds: &HashMap<u64, [u8; 32]>, group: u64, noise: Option<[u64; 2]>) -> Option<Vec<i64>> {
    let (g, row) = (s.group(), s.group().plan.row());
    let root = root(&g.plan, &g.sid, seeds, group)?;
    let on = |label: &[u8], set: u64| {
        Xof::labelled(label).with(&g.salt).with(&set.to_le_bytes()).with(&root).finish()
    };
    let mut piece = on(b"pingo/key-piece", g.plan.all() ^ group);
    Some(match noise {
        Some(variances) => sample(variances, on(b"pingo/key-noise", group)),
        None if !row.stock => sample(row.piece, piece),
        None => {
            let halves = std::iter::repeat_with(|| piece.byte()).flat_map(|b| [b & 15, b >> 4]);
            halves.filter(|&h| h < 9).map(|h| 4 - h as i64).take(2816).collect()
        }
    })
}

/// Share and rest by the lines of section 4, with each estimate formed as the sum of its pieces and its noise.
#[test]
fn shares_and_rests_are_those_of_a_plain_program() {
    let rows = [
        (Ramp, false, 9, 5),
        (Ramp, false, 9, 7),
        (Ramp, false, 7, 4),
        (Ramp, false, 11, 9),
        (Ramp, false, 9, 9),
    ];
    let more = [(Triangle, false, 7, 4), (Triangle, true, 7, 4), (Teams, false, 19, 9)];
    for (kind, stock, n, a) in rows.into_iter().chain(more) {
        let row = find(kind, stock, n, a).unwrap();
        let plan = keys::plan(&row);
        let stores = keys::deal(&plan, &[4; 64]).unwrap().0;
        for i in [1, n - 1] {
            let (s, seeds) = (&stores[i], known(&[&stores[i]]));
            let mine = plan.pieces().unwrap().into_iter().filter(|p| (p.0 >> i) & 1 == 1);
            let pieces: Vec<_> = mine.map(|p| (p.0, drawn(s, &seeds, p.0, None).unwrap())).collect();
            let mut estimates = Vec::new();
            for e in row.estimates.iter().filter(|e| e.size > 0) {
                for group in subsets(n, e.size).into_iter().filter(|g| (g >> i) & 1 == 1) {
                    let mut sum = drawn(s, &seeds, group, Some(e.noise)).unwrap();
                    for (_, x) in pieces.iter().filter(|p| p.0 & group == group) {
                        sum.iter_mut().zip(x).for_each(|(y, x)| *y += x);
                    }
                    estimates.push((group, e.beta, sum));
                }
            }
            let listed = plan.rests(i).unwrap();
            let listed = [listed[0], listed[listed.len() / 2], listed[listed.len() - 1]];
            for (set, got) in
                listed.iter().zip(&Laws::new(&row).draw(&plan, held(s), i, &listed).unwrap().shares)
            {
                let count = |g: u64| (g & set).count_ones() as usize;
                let share =
                    |c: usize| pieces.iter().map(|p| row.lcm() / count(p.0) as i64 * p.1[c]).sum::<i64>();
                let seen = |c: usize| estimates.iter().map(|e| e.1[count(e.0) - 1] * e.2[c]).sum::<i64>();
                let rest = |c: usize| share(c) - ((row.lcm() * seen(c) + (1 << 19)) >> 20);
                assert!(
                    (0..2816)
                        .all(|c| got.0[c / 256][c % 256] == share(c) && got.1[c / 256][c % 256] == rest(c))
                );
            }
        }
    }
}

/// A stock piece is uniform on -4 to 4, and Gaussian pieces have their variances.
#[test]
fn pieces_have_their_laws() {
    for row in ROWS.iter().filter(|r| r.base.n <= 9) {
        let plan = keys::plan(row);
        let stores = keys::deal(&plan, &[5; 64]).unwrap().0;
        let (laws, mut x, mut all) = (Laws::new(row), [[0; 256]; 11], Vec::new());
        for (holders, carrier) in plan.pieces().unwrap() {
            assert!(laws.piece(&plan, held(&stores[carrier]), holders, &mut x));
            all.push(x);
        }
        assert_eq!(all.iter().collect::<HashSet<_>>().len(), all.len());
        for (part, range) in [(0, 0..5), (1, 5..11)] {
            let values: Vec<f64> =
                all.iter().flat_map(|p| p[range.clone()].as_flattened()).map(|&v| v as f64).collect();
            let variance = values.iter().map(|v| v * v).sum::<f64>() / values.len() as f64;
            let want = if row.stock { 20.0 / 3.0 } else { row.piece[part] as f64 };
            assert!((variance / want - 1.0).abs() < 0.08, "{row:?} {variance}");
            assert!(
                !row.stock
                    || (-4..5).all(|v| values.contains(&(v as f64))) && values.iter().all(|v| v.abs() <= 4.0)
            );
        }
    }
}

/// At 3 of 5 the level is g', and seeds, shares and rests are those of the base's ramp.
#[test]
fn three_of_five_has_the_key_of_the_base() {
    let row = find(Ramp, false, 5, 3).unwrap();
    let (plan, base) = (keys::plan(&row), pingo::ramp::Ramp::new(&row.base).unwrap());
    assert!(
        pingo::params::row(5, 5, 3) == Some(row.base) && plan.seeded().unwrap() == base.holders().unwrap()
    );
    assert_eq!(row.scale(), base.scale());
    for (i, s) in keys::deal(&plan, &[6; 64]).unwrap().0.iter().enumerate() {
        let (h, listed) = (held(s), plan.rests(i).unwrap());
        let (noises, good) = pingo::key::noises_of(&base, [h.sid, h.salt], i, h.groups, h.seeds).unwrap();
        let (mut pieces, mut sums) = (vec![[0; 256]; 66], vec![0; 6 * base.width()]);
        assert!(
            good && base.pieces(h.sid, h.salt, h.groups, h.seeds, &mut base.lanes().unwrap(), &mut pieces)
        );
        base.add_pieces(&listed, h.groups, &pieces, &mut sums);
        let own = Laws::new(&row).draw(&plan, h, i, &listed).unwrap();
        for (a, sums) in sums.chunks(base.width()).enumerate() {
            assert!(*base.finish(i, listed[a], sums, &noises) == *own.shares[a]);
        }
    }
}

/// Set seeds, pair keys (with holders outside the signer set too) and own seeds are sigma of their groups, so all
/// members hold one seed, and all groups have different ones.
#[test]
fn seeds_of_signing_come_from_the_roots() {
    let even = |(kind, stock, n, a)| {
        let plan = keys::plan(&find(kind, stock, n, a).unwrap());
        let (set, named) = keys::sets(&plan, 1);
        (plan, set, named)
    };
    let rows = [(Ramp, false, 9, 7), (Triangle, true, 7, 4), (Teams, false, 19, 9), (Teams, false, 25, 6)];
    for (plan, set, named) in rows.map(even).into_iter().chain([keys::uneven()]) {
        let (stores, n) = (keys::deal(&plan, &[2; 64]).unwrap().0, plan.row().base.n);
        let g = stores[0].group();
        let (own, mut seen) = (keys::keys(&stores, &set, &named), HashMap::new());
        for k in &own {
            let (s, i) = (k.seeds(), k.party());
            assert!((s.t, s.f, s.me, k.links().len()) == (set.len(), plan.row().base.f, k.place(), n));
            for (m, &group) in s.groups.iter().enumerate() {
                let outside = (0..set.len()).filter(|p| (s.sets[m] >> p) & 1 == 0);
                assert_eq!(group, outside.map(|p| 1 << k.order()[p]).sum::<u64>());
            }
            let pairs = (0..n).map(|j| 1 << i | 1 << j).zip(k.links());
            let all = s.groups.iter().copied().zip(&s.seeds).chain(pairs);
            all.for_each(|(group, seed)| assert_eq!(*seen.entry(group).or_insert(seed), seed));
        }
        assert_eq!(seen.values().collect::<HashSet<_>>().len(), seen.len());
        let (i, seeds) = (own[1].party(), known(&[&stores[own[1].party()]]));
        let mine = seen.iter().filter(|(group, _)| (*group >> i) & 1 == 1);
        for (&group, &seed) in mine.filter(|(group, _)| group.count_ones() < 3 || *group % 13 == 0) {
            let sigma = Xof::labelled(b"pingo/key-sigma").with(&g.kid).with(&group.to_le_bytes());
            assert_eq!(*seed, sigma.with(&root(&plan, &g.sid, &seeds, group).unwrap()).digest32());
        }
    }
}

/// The level lies between the sizes of all groups in use and N - f, each carrier holds its piece, and each set of f
/// parties misses at least as many pieces as the proof hides.
#[test]
fn f_parties_miss_enough_pieces() {
    for row in ROWS.iter().filter(|r| r.base.n <= 19) {
        let (plan, b) = (keys::plan(row), row.base);
        let (g, pieces) = (plan.level(), plan.pieces().unwrap());
        assert!(2 <= g && g <= b.n - b.f && b.t - b.f <= g && plan.widest() <= g);
        assert!(pieces.iter().all(|p| (p.0 >> p.1) & 1 == 1 && p.0.count_ones() as usize <= plan.widest()));
        let least = [pingo::params::choose(b.n - b.f, plan.widest()), b.active - b.f, 1][row.kind as usize];
        let hidden = |c: &u64| pieces.iter().filter(|p| p.0 & c == 0).count();
        assert_eq!(subsets(b.n, b.f).iter().map(hidden).min(), Some(least), "{row:?}");
    }
}

/// Each root in use reads a seed that f other parties lack, if its group misses them. All seeds that these parties
/// lack change: set seeds, pair keys, the own seed and the roots of pieces and noises change just if their group misses
/// the f parties. A root on no seed would stay.
#[test]
fn each_root_reads_a_hidden_seed() {
    let even = |kind, stock, n, a| {
        let plan = keys::plan(&find(kind, stock, n, a).unwrap());
        (keys::sets(&plan, 0), plan)
    };
    let (plan, set, named) = keys::uneven();
    let cases =
        [even(Ramp, false, 9, 5), even(Ramp, false, 9, 9), even(Triangle, true, 7, 4), ((set, named), plan)];
    for ((set, named), plan) in cases {
        let (stores, b) = (keys::deal(&plan, &[9; 64]).unwrap().0, plan.row().base);
        let (i, inside) = (set[1], set.iter().map(|&j| 1u64 << j).sum::<u64>());
        let (g, (groups, seeds)) = (stores[i].group(), stores[i].held());
        let first =
            |from: u64| keys::members(from & !(1 << i))[..b.f].iter().map(|&j| 1u64 << j).sum::<u64>();
        // The first other signers, the last holders, and the holders outside the signer set if they number f.
        let (last, outside) = (plan.all() ^ (plan.all() >> b.f), plan.all() ^ inside);
        for c in [first(inside), last, outside].into_iter().filter(|c| c.count_ones() as usize == b.f) {
            let flip = |(m, x): (usize, &u8)| x ^ u8::from(groups[m / 32] & c == 0);
            let other: Vec<u8> = seeds.iter().enumerate().map(flip).collect();
            let moved = Store::dealt(g.clone(), i, other.clone()).unwrap();
            let (one, two) = (stores[i].key(&set, &named).unwrap(), moved.key(&set, &named).unwrap());
            let sets = (0..one.seeds().groups.len())
                .map(|m| (one.seeds().groups[m], one.seeds().seeds[m] != two.seeds().seeds[m]));
            let pairs = (0..b.n).map(|j| (1 << i | 1 << j, one.links()[j] != two.links()[j]));
            let noisy = plan.row().estimates.iter().filter(|e| e.size > 0).flat_map(|e| subsets(b.n, e.size));
            let drawn =
                plan.pieces().unwrap().into_iter().map(|p| p.0).chain(noisy).filter(|x| (x >> i) & 1 == 1);
            let roots = drawn.map(|x| {
                (x, pieces::root(&g.sid, x, groups, seeds) != pieces::root(&g.sid, x, groups, &other))
            });
            let all: Vec<_> = sets.chain(pairs).chain(roots).collect();
            assert!(all.iter().all(|&(x, moves)| moves == (x & c == 0)) && all.iter().any(|x| x.1), "{c:b}");
        }
    }
}

/// Outside the model: f + 1 stores among 2f + 1 give the key, also on a ramp for more active signers, and so does one
/// store from each team. From f stores, or with one team left out, a piece stays hidden.
#[test]
fn f_plus_one_stores_give_the_key() {
    let cases: [(_, _, _, _, &[usize]); 4] = [
        (Ramp, false, 9, 7, &[0, 2, 3, 7, 8]),
        (Ramp, false, 9, 9, &[1, 2, 4, 5, 6]),
        (Triangle, true, 7, 4, &[0, 1, 2, 3]),
        (Teams, false, 19, 9, &[0, 3, 4, 7, 8, 11, 12, 15, 17]),
    ];
    for (kind, stock, n, a, read) in cases {
        let plan = keys::plan(&find(kind, stock, n, a).unwrap());
        let made = keys::generated(&mut Meter::new(n), &plan, Seeds::Fixed("stores"));
        let key = |parties: &[usize]| {
            let seeds = known(&parties.iter().map(|&i| &made.stores[i]).collect::<Vec<_>>());
            let mut sum = vec![0i64; 2816];
            for (holders, _) in plan.pieces().unwrap() {
                let piece = drawn(&made.stores[0], &seeds, holders, None)?;
                sum.iter_mut().zip(piece).for_each(|(x, y)| *x += y);
            }
            let whole = |p: &[i64]| core::array::from_fn(|i| p[i] >> if stock { 0 } else { 10 });
            let secret: Vec<[i64; 256]> = sum.chunks(256).map(whole).collect();
            Some(glaze::fips::Public::of_key(pingo::params::FORMAT, made.group.public.rho, &secret).pk)
        };
        assert_eq!((key(read), key(&read[1..])), (Some(made.group.public.pk.clone()), None));
    }
}
