//! Sizes that the documents quote, such as the length of a stream.
//!
//! Without the `tally` feature, which only dev-dependencies enable, all of this compiles to nothing.

/// Records `value` under `name`, where this thread keeps the largest one.
#[inline(always)]
#[cfg_attr(not(feature = "tally"), expect(unused_variables))]
pub fn note(name: &'static str, value: u64) {
    #[cfg(feature = "tally")]
    // A value that is dropped as its thread ends can outlive the record.
    let _ = LARGEST.try_with(|largest| {
        let mut largest = largest.borrow_mut();
        let entry = largest.entry(name).or_default();
        *entry = value.max(*entry);
    });
}

/// The largest value under each name on this thread since the last call.
#[cfg(feature = "tally")]
pub fn take() -> std::collections::BTreeMap<&'static str, u64> {
    LARGEST.take()
}

#[cfg(feature = "tally")]
thread_local! {
    static LARGEST: std::cell::RefCell<std::collections::BTreeMap<&'static str, u64>> = Default::default();
}
