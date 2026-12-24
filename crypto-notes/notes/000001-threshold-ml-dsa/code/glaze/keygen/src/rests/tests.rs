use super::*;
use crate::Alone;
use crate::list;
use crate::list::List;
use glaze::draw::Draw;

/// Changes a low bit (2) or a high bit (5) of the first share, or the lowest bit of the last Y (3), once, in the sums of
/// one worker.
pub fn slipped(class: &Class, mut parts: Vec<(Long, Totals)>) -> Vec<(Long, Totals)> {
    if let Some(end) = parts[0].0.len().checked_sub(1) {
        parts[0].0[0][0] += class.slips(2) as i64;
        parts[0].0[end][255] += class.slips(3) as i64;
        parts[0].0[0][1] += (class.slips(5) as i64) << 40;
    }
    parts
}

/// Changes a piece that the party deals, once: before the common sums read its batch (9), or after (0).
pub fn slip_piece(source: &Source, a: usize, batch: &[u32], drawn: &mut [gauss::Poly], at: u8) {
    let (class, i) = (&source.class, source.i);
    let dealt = |others: &u32| sets::dealer(class.n(), sets::with(i, *others)) == i;
    if let (true, Some(x)) = (a + 1 == class.m(), batch.iter().position(dealt)) {
        drawn[x * class.polys()][0] += class.slips(at);
    }
}

struct Three;

impl Workers for Three {
    fn count(&self) -> usize {
        3
    }

    fn run(&self, jobs: Vec<Job<'_>>) {
        std::thread::scope(|s| jobs.into_iter().for_each(|job| drop(s.spawn(job))));
    }
}

/// A worker that drops its last job.
struct Idle;

impl Workers for Idle {
    fn count(&self) -> usize {
        2
    }

    fn run(&self, mut jobs: Vec<Job<'_>>) {
        jobs.pop();
        Alone.run(jobs);
    }
}

/// A worker that names a count, and runs in turn just so many jobs as the second number says.
struct Named(usize, usize);

impl Workers for Named {
    fn count(&self) -> usize {
        self.0
    }

    fn run(&self, jobs: Vec<Job<'_>>) {
        assert_eq!(jobs.len(), self.1);
        Alone.run(jobs);
    }
}

fn class(rows: &[u8]) -> Class {
    Class::new(&List::new(&list::row(rows[0]).unwrap(), rows, &[]).unwrap()).unwrap()
}

fn seeds(class: &Class, name: u8) -> Vec<u8> {
    let mut out = vec![0; 32 * sets::choose(class.n() - 1, class.m() - 1)];
    Draw::new("test", &[&[name]]).fill(&mut out);
    out
}

/// The signer sets of one size that hold i, in the order of their idle sets.
fn by_idle(class: &Class, i: usize, size: usize) -> Vec<u32> {
    let n = class.n() - 1;
    sets::subsets(n, class.n() - size).iter().map(|&idle| sets::with(i, !idle & ((1 << n) - 1))).collect()
}

/// Share, rest and dealt sum as the specification writes them: each estimate whole, in 128 bits.
fn written(source: &Source, bytes: &[u8], set: u32) -> [Vec<Int>; 3] {
    let (c, i) = (&source.class, source.i);
    let (m, polys, d, size) = (c.m(), c.polys(), c.scale() as i128, sets::size(set));
    let draw = |a: usize| {
        let all = sets::subsets(c.n() - 1, a);
        let mut out = vec![[0; 256]; polys * all.len()];
        assert!(source.draw(bytes, a, &all, &mut source.scratch().unwrap(), &mut out));
        all.iter().map(|&s| sets::with(i, s)).zip(out.chunks(polys).map(|v| v.concat())).collect::<Vec<_>>()
    };
    let (pieces, key) = (draw(m - 1), (c.rows[0].t, c.n(), size));
    let given = crate::tables::weights(key.0, key.1, key.2).unwrap();
    let kinds = (1..m).flat_map(|s| (0..s).map(move |a| (s, a))).filter(|&(s, a)| s - 1 - a <= c.n() - size);
    let beta: Vec<_> = kinds.zip(&given).collect();
    let (mut share, mut known, mut dealt) =
        (vec![0; 256 * polys], vec![0; 256 * polys], vec![0; 256 * polys]);
    for (h, p) in &pieces {
        for x in 0..256 * polys {
            share[x] += d / sets::size(h & set) as i128 * p[x] as i128;
            dealt[x] += if sets::dealer(c.n(), *h) == i { p[x] as i128 } else { 0 };
        }
    }
    for (g, noise) in (0..m - 1).flat_map(draw) {
        let weight =
            *beta.iter().find(|b| b.0 == (sets::size(g), sets::size(g & set) - 1)).unwrap().1 as i128;
        for x in 0..256 * polys {
            let held: i128 = pieces.iter().filter(|(h, _)| h & g == g).map(|(_, p)| p[x] as i128).sum();
            known[x] += weight * (held + noise[x] as i128);
        }
    }
    let rest: Vec<i128> = share.iter().zip(&known).map(|(s, k)| s - ((d * k + (1 << 29)) >> 30)).collect();
    [share, rest, dealt].map(|v| v.chunks(256).map(|p| core::array::from_fn(|x| p[x] as i64)).collect())
}

#[test]
fn the_first_program_gives_the_written_share_and_rest() {
    for (rows, i) in [(1, 0), (1, 6), (2, 4), (3, 9), (4, 5)] {
        let c = class(&[rows]);
        let bytes = seeds(&c, rows);
        let source = Source::new(&c, &[1; 64], &[2; 64], i);
        let all = by_idle(&c, i, c.sizes[0]);
        let asked = [all[0], all[all.len() / 2], all[all.len() - 1]];
        for workers in [&Alone as &dyn Workers, &Three] {
            let made = direct(&source, &bytes, &asked, workers).unwrap();
            for (x, &set) in asked.iter().enumerate() {
                let want = written(&source, &bytes, set);
                assert!(made.share(x) == want[0] && made.rest(x) == want[1]);
                assert!(made.totals.carried[..c.polys()] == want[2]);
                // Control: the rest of another set differs.
                assert!(made.rest((x + 1) % 3) != want[1]);
            }
        }
        assert_eq!(direct(&source, &bytes, &asked, &Idle).err(), Some(Abort::Refused));
        assert_eq!(
            direct(&source, &bytes, &[asked[0] & (asked[0] - 1) | 1 << i, 1 << i], &Alone).err(),
            Some(Abort::Refused)
        );
    }
}

/// Whether the second program gives the rests of the first, on every step-th set of each size.
fn agree(c: &Class, i: usize, bytes: &[u8], step: usize, workers: &dyn Workers) -> bool {
    let source = Source::new(c, &[1; 64], &[2; 64], i);
    let (all, mut got, mut equal) = (all(&source, bytes, workers).unwrap(), vec![[0; 256]; c.polys()], true);
    let pick = |(x, &size): (usize, &usize)| {
        let sets = by_idle(c, i, size);
        assert_eq!(sets.len(), all.slices[0][x].len());
        (0..sets.len()).step_by(step).chain([sets.len() - 1]).map(|h| (x, h, sets[h])).collect::<Vec<_>>()
    };
    let picked: Vec<_> = c.sizes.iter().enumerate().flat_map(pick).collect();
    let made = direct(&source, bytes, &picked.iter().map(|p| p.2).collect::<Vec<_>>(), workers).unwrap();
    for (at, &(x, h, _)) in picked.iter().enumerate() {
        all.rest(x, h, &mut got);
        equal &= made.rest(at) == got;
    }
    equal && made.totals.carried == all.totals.carried && made.totals.common == all.totals.common
}

/// The vector files pin the rests of the first program, and this test ties those of the second to them.
#[test]
fn vector_both_programs_give_the_same_rests() {
    for (row, i) in [(1, 0), (1, 3), (2, 8), (3, 0), (4, 11), (5, 6)] {
        let c = class(&[row]);
        assert!(agree(&c, i, &seeds(&c, row), 1, &Three));
    }
    let c = class(&[1]);
    assert!(agree(&c, 2, &seeds(&c, 0), 1, &Alone));
    let bytes = seeds(&c, 0);
    assert!(all(&Source::new(&c, &[1; 64], &[2; 64], 0), &bytes, &Idle).err() == Some(Abort::Refused));
}

#[test]
fn both_programs_agree_on_four_sizes_at_thirteen_of_nineteen() {
    let c = class(&[7, 8, 9, 10]);
    assert!(agree(&c, 7, &seeds(&c, 1), 1500, &Three));
}

#[test]
fn both_checks_read_each_size() {
    let mut c = class(&[9, 10]);
    let bytes = seeds(&c, 2);
    let made = all(&Source::new(&c, &[1; 64], &[2; 64], 3), &bytes, &Three).unwrap();
    let asked = [0xffff, 0x7ffff];
    let some = direct(&Source::new(&c, &[1; 64], &[2; 64], 3), &bytes, &asked, &Three).unwrap();
    assert!(made.check(&c, &Three).is_ok() && check(&c, &asked, &some, &Three).is_ok());
    for row in 0..2 {
        c.rows[row].b /= 2;
        assert_eq!(made.check(&c, &Three).err(), Some(Abort::Own));
        assert_eq!(check(&c, &asked, &some, &Three).err(), Some(Abort::Own));
        c.rows[row].b *= 2;
    }
    // Rows that do not line up with the sizes: each row is still read at its own size.
    c.rows.insert(0, c.rows[0]);
    c.rows.swap(1, 2);
    assert!(made.check(&c, &Three).is_ok() && check(&c, &asked, &some, &Three).is_ok());
    c.rows.rotate_right(1);
    for row in 0..3 {
        c.rows[row].b /= 2;
        assert_eq!(made.check(&c, &Three).err(), Some(Abort::Own));
        assert_eq!(check(&c, &asked, &some, &Three).err(), Some(Abort::Own));
        c.rows[row].b *= 2;
    }
}

/// One pass on values at the end of their range, against direct sums on some sets, with a changed term as a control.
#[test]
fn a_pass_at_seventeen_of_twenty_five_is_exact_on_the_largest_values() {
    let c = class(&[12, 13, 15, 16]);
    let levels: Vec<Vec<u32>> = (0..9).map(|a| sets::subsets(24, a)).collect();
    let (flat, mut tables) = (levels.concat(), Tables::new(&c, &levels));
    let mix = |x: usize, at: usize| ((x * SIDE + at) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 63;
    let most = |s: u32| crate::class::tests::most(c.levels[sets::size(s)][0]) as i16;
    // Lanes 0 and 1 hold one sign throughout, and the others mix signs.
    let value =
        |x: usize, at: usize| most(flat[x]) * if at == 0 || at > 1 && mix(x, at) == 1 { 1 } else { -1 };
    let drawn: Vec<[i16; SIDE]> = (0..flat.len()).map(|x| core::array::from_fn(|at| value(x, at))).collect();
    for control in [false, true] {
        let got = tables.pass(&drawn, &[0], &mut tables.memory().unwrap()).unwrap();
        for (x, &size) in c.sizes.iter().enumerate() {
            let (w, idle) = (c.table(size), &levels[25 - size]);
            for h in [0, idle.len() / 3, idle.len() - 1] {
                let mut y = [0i128; SIDE];
                for (s, v) in flat.iter().zip(&drawn) {
                    let weight = w[sets::size(*s)][sets::size(s & idle[h])] as i128;
                    (0..SIDE).for_each(|at| y[at] += weight * v[at] as i128);
                }
                assert_eq!(y.map(|y| -(((1 << 29) - y) >> 30) as i32) == got[x][h], !control);
            }
        }
        tables.terms.iter_mut().for_each(|t| t.1[7][0] = t.1[7][0].wrapping_add(1 << 20));
    }
}

/// Under the least B at which all rests pass, less one step, only the longest fails, and both programs see it, in the
/// first set, in the last and on the second of two rows.
#[test]
fn each_set_and_each_row_is_checked() {
    let (mut c, mut seen) = (class(&[1, 101]), [[false; 2]; 2]);
    let (asked, usual) = (by_idle(&c, 1, 5), [c.rows[0].b, c.rows[1].b]);
    for name in 0..80 {
        let bytes = seeds(&c, name);
        let made = direct(&Source::new(&c, &[1; 64], &[2; 64], 1), &bytes, &asked, &Alone).unwrap();
        for row in 0..2 {
            c.rows[1 - row].b = usual[1 - row] + 60;
            let mut least = |x: usize| {
                let (mut fails, mut fits) = (usual[row] - 68, usual[row] + 60);
                while fits - fails > 2 {
                    let b = (fails + fits) / 2;
                    c.rows[row].b = b;
                    *(if passes(&c, 5, made.rest(x)) { &mut fits } else { &mut fails }) = b;
                }
                fits
            };
            let need: Vec<i64> = (0..asked.len()).map(&mut least).collect();
            let most = *need.iter().max().unwrap();
            for (end, x) in [0, asked.len() - 1].into_iter().enumerate() {
                if need[x] == most && need.iter().filter(|&&b| b == most).count() == 1 && !seen[row][end] {
                    for (b, passes) in [(most, true), (most - 2, false)] {
                        c.rows[row].b = b;
                        let source = Source::new(&c, &[1; 64], &[2; 64], 1);
                        assert_eq!(check(&c, &asked, &made, &Three).is_ok(), passes);
                        assert_eq!(all(&source, &bytes, &Alone).unwrap().check(&c, &Three).is_ok(), passes);
                    }
                    seen[row][end] = true;
                }
            }
        }
        if seen == [[true; 2]; 2] {
            return;
        }
    }
    panic!("no key has its longest rest at each end");
}

/// Whatever count the workers name, a step cuts its work into 1 to 256 parts, a pass over the draws into at most one
/// for eight pieces, and the values stay.
#[test]
fn the_count_of_parts_is_bounded() {
    let c = class(&[3]);
    let (bytes, asked) = (seeds(&c, 0), &by_idle(&c, 2, 7)[..2]);
    let source = Source::new(&c, &[1; 64], &[2; 64], 2);
    let (first, second) =
        (once(&source, &bytes, asked, &Alone).unwrap(), all(&source, &bytes, &Alone).unwrap());
    // A party at 7 of 10 has 84 pieces.
    for (count, pass, rest) in
        [(0, 1, 1), (11, 11, 11), (12, 11, 12), (256, 11, 256), (257, 11, 256), (usize::MAX, 11, 256)]
    {
        let (pass, rest) = (Named(count, pass), Named(count, rest));
        assert!(once(&source, &bytes, asked, &pass).unwrap().sums == first.sums);
        assert!(all(&source, &bytes, &pass).unwrap().slices == second.slices);
        assert_eq!((check(&c, asked, &first, &rest), second.check(&c, &rest)), (Ok(()), Ok(())));
        #[cfg(feature = "joined")]
        assert!(wide::all(&source, &bytes, &pass).unwrap().slices == second.slices);
    }
    assert_eq!([1, 4, 7, 26].map(|row| pass_count(&class(&[row]), usize::MAX)), [2, 42, 256, 256]);
}

#[test]
fn room_refuses_what_the_allocator_refuses() {
    assert!(room(usize::MAX / 4, 0i16).err() == Some(Abort::Refused) && room(4, 0i16).is_ok());
}

#[cfg(feature = "joined")]
mod grid;
#[cfg(feature = "joined")]
mod joined;
