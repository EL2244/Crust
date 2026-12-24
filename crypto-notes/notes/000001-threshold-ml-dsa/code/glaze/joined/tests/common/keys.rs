//! Dealt keys and groups for tests and the demo.
use glaze::centred::Passed;
use glaze::dealer::Member;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::params::Format;
use glaze_joined::form::Form;
use glaze_joined::grid;
use glaze_joined::install;
use glaze_joined::keys;
use glaze_joined::keys::Entry;
use glaze_joined::keys::Group;
use glaze_joined::keys::Key;
use glaze_joined::keys::List;
use glaze_joined::rows;
use glaze_joined::rows::Row;
use rime_wider::big;
use std::sync::Arc;

/// A true file for the seed of A that has 32 bytes of value 1.
pub const REDUCED: &[u8] = include_bytes!("../../../../../specs/reference/glaze-centred-reduced.bin");

/// The variances of Table 3a of proofs/glaze.md, in thousandths of rho^2: the piece's, and the noise of each group size.
fn budget(t: usize, n: usize) -> Option<(u64, &'static [u64])> {
    match (t, n) {
        (7, 10) => Some((5026, &[20_090, 15_130, 19_520])),
        (13, 19) => Some((10_170, &[56_250, 73_440, 300_400, 244_000, 184_300, 65_510])),
        (17, 25) => {
            Some((13_630, &[87_200, 144_800, 927_600, 986_800, 1_347_000, 917_800, 433_200, 115_500]))
        }
        _ => None,
    }
}

/// The numbers of rime-wider's big deal for the class of a row.
fn spec(row: &Row) -> Result<big::Spec, String> {
    let (class, steps) = (row.core, 2 * grid::bits(row));
    let square = |w: i64| (((w * w) as u64) << steps, 1_000_000u64);
    let (alpha, noise) = budget(class.t, class.n).ok_or("no budget")?;
    Ok(big::Spec {
        set: if class.format == Format::MlDsa87 { 87 } else { 65 },
        t: class.t as u16,
        n: class.n as u16,
        rho2: [square(class.widths[0]), square(class.widths[1])],
        alpha: (alpha, 1000),
        noise: noise.iter().map(|&v| (v, 1000)).collect(),
        recentre: class.recentred().then_some((100, 1)),
    })
}

/// How many rests of a key fail the check at each of these rows of one class and size, over all sets of that size.
pub fn failed_rests(rows: &[Row], seed: &[u8; 64]) -> Vec<usize> {
    let (spec, class) = (spec(&rows[0]).expect("a budget"), rows[0].core);
    let sets = (0u64..1 << class.n).filter(|s| s.count_ones() as usize == class.signers);
    let members = |s: u64| (0..class.n as u16).filter(move |i| (s >> i) & 1 == 1).map(move |i| (i + 1, s));
    let asked: Vec<(u16, u64)> = sets.flat_map(members).collect();
    let mut failed = vec![0; rows.len()];
    for part in asked.chunks(1024) {
        for (_, _, _, x, scale) in big::deal(&spec, seed, part).expect("a deal").rests {
            let rest = glaze::key::Rest { x, scale };
            let fails = |row: &Row| glaze::key::design(&row.core, &rows::follows(row).check, &rest).is_err();
            rows.iter().zip(failed.iter_mut()).for_each(|(row, count)| *count += fails(row) as usize);
        }
    }
    failed
}

/// The big deal of rime-wider, and for each row the members among its first T' parties.
fn big_members(
    rows: &[Row],
    seed: &[u8; 64],
    threads: usize,
) -> Result<(big::Dealt, Vec<Vec<Member>>), String> {
    let (first, spec) = (rows[0].core, spec(&rows[0])?);
    let mask = |r: &Row| (1u64 << r.core.signers) - 1;
    let mut asked: Vec<(u16, u64)> =
        rows.iter().flat_map(|r| (0..r.core.signers as u16).map(move |i| (i + 1, mask(r)))).collect();
    asked.sort();
    asked.dedup();
    let parts: Vec<_> = std::thread::scope(|scope| {
        let (spec, asked) = (&spec, &asked);
        let part = |from| scope.spawn(move || big::partial(spec, seed, asked, from, threads));
        let handles: Vec<_> = (0..threads).map(part).collect();
        handles.into_iter().map(|h| h.join().expect("a thread of the dealing")).collect()
    });
    let parts: Vec<_> = parts.into_iter().collect::<Result<_, _>>().map_err(|e| format!("partial {e:?}"))?;
    let dealt = big::finish(&spec, seed, &asked, parts).map_err(|e| format!("finish {e:?}"))?;
    let pair = |i: usize, j: usize| {
        let (a, b) = (i.min(j) as u64, i.max(j) as u64);
        Draw::new("glaze-joined/test-pairs", &[seed, &a.to_le_bytes(), &b.to_le_bytes()]).key()
    };
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let mut members = Vec::with_capacity(row.core.signers);
        for id in 0..row.core.signers {
            let mine = |r: &&(u16, u64, _, _, i64)| r.0 == id as u16 + 1 && r.1 == mask(row);
            let (_, _, share, rest, scale) = dealt.rests.iter().find(mine).ok_or("a rest is missing")?;
            let pairs = (0..first.n).map(|j| pair(id, j)).collect();
            members.push(Member {
                id,
                share: share.clone(),
                rest: rest.clone(),
                scale: scale << grid::bits(row),
                pairs,
            });
        }
        out.push(members);
    }
    Ok((dealt, out))
}

/// A dealt key with a list of rows, whose listed sets are the first T' parties for each size.
pub struct Listed {
    pub list: List,
    format: Format,
    rho: [u8; 32],
    key: Vec<[i64; 256]>,
    centre: Option<Vec<[i64; 256]>>,
    pub members: Vec<Vec<Member>>,
}

impl Listed {
    /// Deals the key, and checks each listed set at each row of its size.
    pub fn deal(numbers: &[u8], seed: &[u8; 32], threads: usize) -> Result<Listed, String> {
        Listed::deal_in(Form::PLAIN, numbers, seed, threads)
    }

    /// The same for a list of this form.
    pub fn deal_in(form: Form, numbers: &[u8], seed: &[u8; 32], threads: usize) -> Result<Listed, String> {
        let rows: Vec<Row> =
            numbers.iter().map(|&x| rows::formed(x, form).ok_or("no row")).collect::<Result<_, _>>()?;
        let mut sets: Vec<u32> = rows.iter().map(|r| (1 << r.core.signers) - 1).collect();
        sets.sort();
        sets.dedup();
        let list = List::formed(form, numbers, &sets).ok_or("no list")?;
        let (rho, centre, members) = if rows[0].core.t == rows[0].core.n {
            let dealt = if *seed == [0; 32] { keys::deal_on_zeros(&list) } else { keys::deal(&list, seed) };
            let (public, all) = dealt.map_err(|e| format!("{e:?}"))?;
            let member = |e: &Entry| Member {
                id: e.id,
                share: e.share.clone(),
                rest: e.rest.clone(),
                scale: e.scale,
                pairs: e.pairs.clone(),
            };
            (public.rho, None, all.iter().map(|row| row.iter().map(member).collect()).collect())
        } else {
            let mut wide = [0; 64];
            list.seed(seed, &mut wide);
            let (dealt, members) = big_members(&rows, &wide, threads)?;
            (dealt.rho, Some(dealt.u0.clone()).filter(|u| !u.is_empty()), members)
        };
        let first: &Vec<Member> = &members[0];
        let (bits, polys) = (grid::bits(&rows[0]), first[0].share.len());
        let sum =
            |j: usize, i: usize| first.iter().map(|m| m.share[j][i]).sum::<i64>() / (first[0].scale >> bits);
        let near = |j: usize, i: usize| centre.as_ref().map_or(0, |u| u[j][i]);
        // On the grid the centre takes the fraction of the key.
        let less = |j: usize, i: usize| near(j, i) + ((sum(j, i) - near(j, i)) & ((1 << bits) - 1));
        let key = (0..polys).map(|j| core::array::from_fn(|i| (sum(j, i) - less(j, i)) >> bits)).collect();
        let moved = (0..polys).map(|j| core::array::from_fn(|i| less(j, i))).collect();
        let centre = if bits > 0 { Some(moved) } else { centre };
        let listed = Listed { list, format: rows[0].core.format, rho, key, centre, members };
        numbers.iter().try_for_each(|&x| listed.entries(x).map(drop))?;
        Ok(listed)
    }

    /// The first of four deals from this seed that passes its check.
    pub fn passing(numbers: &[u8], seed: u8, threads: usize) -> Listed {
        Listed::passing_in(Form::PLAIN, numbers, seed, threads)
    }

    /// The same for a list of this form.
    pub fn passing_in(form: Form, numbers: &[u8], seed: u8, threads: usize) -> Listed {
        let seed = |s: u8| core::array::from_fn(|i| if i == 0 { s } else { seed });
        let deal = |s: u8| Listed::deal_in(form, numbers, &seed(s), threads);
        (0..4).find_map(|s| deal(s).ok()).expect("a key passes its check")
    }

    /// The same key under the matrix of the file REDUCED, so that a test needs no maker. No real key chooses its seed.
    pub fn under_reduced(self) -> Listed {
        Listed { rho: [1; 32], ..self }
    }

    pub fn public(&self) -> Public {
        Public::of_key(self.format, self.rho, &self.key)
    }

    pub fn centre(&self) -> Option<Vec<[i64; 256]>> {
        self.centre.clone()
    }

    pub fn entries(&self, number: u8) -> Result<Vec<Entry>, String> {
        let at = self.list.rows().iter().position(|&x| x == number).ok_or("not listed")?;
        keys::entries(&self.list, number, &self.public(), self.centre.as_deref(), &self.members[at])
            .map_err(|e| format!("{e:?}"))
    }

    /// The keys that the parties load for a row.
    pub fn keys(&self, number: u8) -> Vec<Key> {
        let g = glaze::session::key_name(&self.public());
        let load = |e| keys::load(&g, &self.list, e).expect("an entry loads");
        self.entries(number).expect("entries").into_iter().map(load).collect()
    }

    /// The group of a row under this file. The test of the file runs unless a pass is given.
    pub fn group(&self, number: u8, file: &[u8], kept: Option<Passed>) -> Result<Group, String> {
        let installed = install::install(&self.public(), &self.list, number, file, kept);
        let installed = installed.map_err(|e| format!("{e:?}"))?;
        keys::group(self.public(), self.centre(), installed).map_err(|e| format!("{e:?}"))
    }

    /// A pass that was not run, for tests that do not wait for the trials.
    pub fn assumed(&self, number: u8, file: &[u8]) -> Option<Passed> {
        let row = rows::formed(number, self.list.form())?;
        let bd = install::kept_digest(&row, &glaze::centred::digest(&self.rho, file));
        Some(Passed { row: number, bd, pd: [0; 64] })
    }
}

/// A key of a row under the file REDUCED, with no test of the file: the group and the keys of the first T' parties.
pub fn quick(number: u8, seed: u8, threads: usize) -> (Arc<Group>, Vec<Key>) {
    quick_in(Form::PLAIN, number, seed, threads)
}

/// The same in a form.
pub fn quick_in(form: Form, number: u8, seed: u8, threads: usize) -> (Arc<Group>, Vec<Key>) {
    let key = Listed::passing_in(form, &[number], seed, threads).under_reduced();
    let group = key.group(number, REDUCED, key.assumed(number, REDUCED)).expect("a group");
    (Arc::new(group), key.keys(number))
}
