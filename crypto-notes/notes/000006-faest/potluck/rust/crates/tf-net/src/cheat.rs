//! Hooks that let a test turn an honest party into a cheater.
//!
//! Altering a message on the wire leaves the sender's own state intact, so its later messages give
//! it away. A real cheater stays consistent with its lie and does not stop when one of its own
//! checks fails. Protocol code therefore marks the values a cheater would alter with [`point`] and
//! makes its checks through [`ensure`](crate::ensure). It marks with [`pad`] what serves privacy alone.
//!
//! Without the `cheat` feature, which only dev-dependencies enable, all of this compiles to nothing.

/// Marks a value that this party has just computed and is about to both send and rely on.
#[inline(always)]
#[cfg_attr(not(feature = "cheat"), expect(unused_variables))]
pub fn point(site: &'static str, value: &mut [u8]) {
    #[cfg(feature = "cheat")]
    SCRIPT.with_borrow_mut(|script| script.iter_mut().for_each(|script| script.point(site, value)));
}

/// [`point`] for words.
#[inline(always)]
pub fn point_words(site: &'static str, value: &mut [u64]) {
    point(site, tf_core::bits::bytes_mut(value));
}

/// [`point`] for field elements.
#[inline(always)]
pub fn point_elements(site: &'static str, value: &mut [tf_core::Gf128]) {
    point(site, element_bytes(value));
}

/// Marks random bytes whose only purpose is to hide something. They are set to zero if
/// `TF_SKIP_CHECK` holds `name`. All holders of the same bytes must mark them, so that results stay right.
#[inline(always)]
#[cfg_attr(not(feature = "cheat"), expect(unused_variables))]
pub fn pad(value: &mut [u8], name: &'static str) {
    #[cfg(feature = "cheat")]
    if is_skipped(name) {
        value.fill(0);
    }
}

/// [`pad`] for words.
#[inline(always)]
pub fn pad_words(value: &mut [u64], name: &'static str) {
    pad(tf_core::bits::bytes_mut(value), name);
}

/// [`pad`] for field elements.
#[inline(always)]
pub fn pad_elements(value: &mut [tf_core::Gf128], name: &'static str) {
    pad(element_bytes(value), name);
}

#[inline(always)]
fn element_bytes(value: &mut [tf_core::Gf128]) -> &mut [u8] {
    // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
    unsafe { std::slice::from_raw_parts_mut(value.as_mut_ptr().cast(), size_of_val(value)) }
}

/// Whether this party carries on after a check.
#[inline(always)]
#[cfg_attr(not(feature = "cheat"), expect(unused_variables))]
pub(crate) fn verdict(check: &'static str, passed: bool) -> bool {
    #[cfg(feature = "cheat")]
    let passed = is_skipped(check)
        || SCRIPT.with_borrow_mut(|s| s.as_mut().map_or(passed, |s| s.verdict(check, passed)));
    passed
}

/// `TF_SKIP_CHECK` names checks and pads, separated by `;`, that all parties skip, to show that the tests notice.
#[cfg(feature = "cheat")]
fn is_skipped(check: &str) -> bool {
    static SKIPPED: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| std::env::var("TF_SKIP_CHECK").unwrap_or_default());
    SKIPPED.split(';').any(|name| name == check)
}

/// How a party behaves at the hooks.
#[cfg(feature = "cheat")]
pub trait Script {
    /// May alter the value at a [`point`].
    fn point(&mut self, site: &'static str, value: &mut [u8]);

    /// Decides whether to carry on after a check.
    fn verdict(&mut self, check: &'static str, passed: bool) -> bool;
}

/// Makes the party on this thread follow `script` from now on.
#[cfg(feature = "cheat")]
pub fn follow(script: impl Script + 'static) {
    SCRIPT.set(Some(Box::new(script)));
}

#[cfg(feature = "cheat")]
thread_local! {
    static SCRIPT: std::cell::RefCell<Option<Box<dyn Script>>> = const { std::cell::RefCell::new(None) };
}
