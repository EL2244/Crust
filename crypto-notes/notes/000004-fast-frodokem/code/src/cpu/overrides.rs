//! In the crate's own tests and in builds for benchmarks (`--cfg fastfrodo_bench`), an environment
//! variable that hides features from detection.

/// Names, each with the bits that it clears.
pub(super) type DisableTable<const N: usize> = &'static [(&'static str, [u32; N])];

/// The variable: a list of names, separated by commas.
#[cfg(any(test, fastfrodo_bench))]
pub(crate) const ENV_VAR: &str = "FASTFRODO_CPU_DISABLE";

#[cfg(not(any(test, fastfrodo_bench)))]
pub(super) const fn masked<const N: usize>(words: [u32; N], _table: DisableTable<N>) -> [u32; N] {
    words
}

#[cfg(any(test, fastfrodo_bench))]
pub(super) fn masked<const N: usize>(mut words: [u32; N], table: DisableTable<N>) -> [u32; N] {
    let list = std::env::var(ENV_VAR).unwrap_or_default();
    for name in list.split(',').map(str::trim).filter(|name| !name.is_empty()) {
        let row = table.iter().find(|row| row.0 == name);
        let (_, bits) = row.unwrap_or_else(|| panic!("{ENV_VAR} names the unknown feature {name:?}"));
        words.iter_mut().zip(bits).for_each(|(word, bits)| *word &= !bits);
    }
    words
}
