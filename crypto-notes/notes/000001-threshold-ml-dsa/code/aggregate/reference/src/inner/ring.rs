//! The ring check, section 5. The verifier reads, draws and checks paths; section 6's table does the arithmetic.
use super::opening::{Sample, sample};
use super::rounds::{Checked, Run, require};
use crate::constants::{Inner, dom_key_rows};
use crate::inner_hash::{SaltWords, hash};

/// The clear items, in order, each as the words that half 0 and half 1 see.
pub type Items = Vec<[Vec<u64>; 2]>;

/// ChalF: a draw gives its nine words to both halves.
fn draw(run: &mut Run, items: &mut Items) -> Checked<()> {
    let f = run.tr.chal_f()?;
    items.push([f.to_vec(), f.to_vec()]);
    Ok(())
}

/// Both(a, b): a values for half 0, a Boundary, then b values for half 1, whose others are zero.
fn both(run: &mut Run, items: &mut Items, a: usize, b: usize) -> Checked<()> {
    let first = items.len();
    for _ in 0..a {
        items.push([run.tr.read_f()?.to_vec(), vec![0; 5]]);
    }
    run.tr.boundary();
    for i in 0..b {
        items[first + i][1] = run.tr.read_f()?.to_vec();
    }
    Ok(())
}

/// Takes the opening of position (k, y) of the key table (section 3), checks its path to com, and gives its row.
fn open_key_row<'a>(
    run: &mut Run<'a>,
    p: &Inner,
    salt: &SaltWords,
    com: &[u64],
    k: u64,
    y: u64,
) -> Checked<&'a [u64]> {
    let (cap, dom) = (p.par[4], dom_key_rows(p.nu));
    let rr = 13 - cap;
    let mut index = ((y >> rr) << (9 + rr)) | (k << rr) | (y & ((1 << rr) - 1));
    let row = run.tr.hint(218 + power_columns(p))?;
    let mut d = hash(salt, row, dom, 1);
    let mut height = 22;
    while height > cap {
        let step = if height - cap == 1 { 1 } else { 2 };
        let siblings = run.tr.hint(7 * ((1 << step) - 1))?;
        let at = 7 * (index & ((1 << step) - 1)) as usize;
        d = hash(salt, &[&siblings[..at], &d, &siblings[at..]].concat(), dom + 1, 1);
        index >>= step;
        height -= step;
    }
    let at = 1 + 7 * index as usize;
    require(com[at..at + 7] == d, "a path of the key table")?;
    Ok(row)
}

/// np: the number of power columns of the key table.
pub fn power_columns(p: &Inner) -> usize {
    14 + 2 * ((1 << (p.nu / 2)) - 1)
}

/// Section 5, from wr to (fs, us): the clear items and the sample of O2.
pub fn ring_check(
    run: &mut Run,
    p: &Inner,
    salt: &SaltWords,
    com: &[u64],
    s: u64,
) -> Checked<(Items, Sample)> {
    let (nu, t, cap) = (p.nu as usize, p.par[2], p.par[4]);
    let mut items = Items::new();
    for i in (0..=nu).rev() {
        let bit = vec![(s >> i) & 1, 0, 0, 0, 0];
        items.push([bit.clone(), bit]);
    }
    run.tr.grind(18)?;
    for _ in 0..1 + nu {
        draw(run, &mut items)?; // wr, then tf
    }
    both(run, &mut items, 256, 256)?; // quot
    run.tr.grind(21)?;
    draw(run, &mut items)?; // r
    for _ in 0..nu {
        both(run, &mut items, 3, 2)?;
        run.tr.grind(13)?;
        draw(run, &mut items)?; // xs
    }
    both(run, &mut items, 18, 11)?;
    run.tr.grind(16)?;
    draw(run, &mut items)?; // phi
    let o2 = sample(run, p, 0)?;
    run.tr.grind(p.par[3] as u32)?;
    let mut queries = Vec::new();
    for f in (0..=cap).rev() {
        for y in 0..((t >> f) & 1) << f {
            let wd = run.tr.chal_w()?;
            queries.push(((wd >> 16) % 512, (y << (13 - f)) | (wd & ((1 << (13 - f)) - 1))));
        }
    }
    draw(run, &mut items)?; // mq
    let first = (292 + power_columns(p)) / 2;
    for q in 0..queries.len() {
        let row = open_key_row(run, p, salt, com, queries[q].0, queries[q].1)?;
        let mut second = row[first..].to_vec();
        second.resize(first, 0);
        items.push([row[..first].to_vec(), second]);
    }
    for _ in 0..6 + nu {
        both(run, &mut items, 2, 2)?;
        run.tr.grind(13)?;
        draw(run, &mut items)?; // xl, then xk
    }
    both(run, &mut items, 2, 2)?; // fs, us
    Ok((items, o2))
}
