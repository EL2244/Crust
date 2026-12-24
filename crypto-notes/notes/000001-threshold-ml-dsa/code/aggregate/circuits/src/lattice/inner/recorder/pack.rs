//! First-fit packing of runs of rows or cells into a map of the places taken.

/// pack_aligned with no alignment of its own.
pub(super) fn pack_into(used: &mut Vec<bool>, runs: &[Vec<Option<usize>>]) -> Vec<(usize, usize)> {
    pack_aligned(used, runs, &[])
}
/// Places the runs, longest first, each at the first free start that is a multiple of its length's power of
/// two (at most eight), or of aligns[i] if that is larger. A run's empty entries take no place. It returns
/// (item, place) pairs.
pub(super) fn pack_aligned(
    used: &mut Vec<bool>,
    runs: &[Vec<Option<usize>>],
    aligns: &[usize],
) -> Vec<(usize, usize)> {
    let mut order: Vec<usize> = (0..runs.len()).collect();
    order.sort_by_key(|&i| (std::cmp::Reverse(runs[i].len()), i));
    let mut out = vec![];
    for i in order {
        let (len, al) = (
            runs[i].len(),
            runs[i].len().next_power_of_two().min(8).max(aligns.get(i).copied().unwrap_or(0)),
        );
        let mut s = 0usize;
        loop {
            if used.len() < s + len.max(al) {
                used.resize(s + len.max(al), false)
            }
            if (0..len).all(|j| runs[i][j].is_none() || !used[s + j]) {
                break;
            }
            s += al
        }
        for (j, x) in runs[i].iter().enumerate() {
            if let Some(r) = x {
                used[s + j] = true;
                out.push((*r, s + j))
            }
        }
    }
    out
}
