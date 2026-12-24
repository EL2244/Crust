//! Loading for the tree, the form near category 3 and the form for unregistered keys.

use crate::forms::any_keys;
use crate::forms::level3 as high;
use crate::header::Header;
use crate::header::Version;
use crate::pins::ANY_KEYS;
use crate::pins::LEVEL3_PINS;
use crate::pins::SystemPin;
use crate::pins::TREE_MIDDLE;
use crate::pins::TREE_OUTER;
use crate::pins::pin::Pin;
use crate::systems::ED;
use crate::systems::Source;
use crate::systems::all_ready;
use crate::systems::classes_of;
use crate::systems::key::kind_words;
use crate::systems::label_with_class;
use crate::systems::list_of;
use crate::systems::pinned::Decoded;
use crate::systems::pinned::decode_with_list;
use crate::systems::pinned::label_of;
use crate::systems::pinned::list_test;
use crate::systems::pinned::listed;
use crate::systems::serves;
use crate::systems::sibling;
use crate::systems::system::System;
use alloc::vec::Vec;

/// A form with a header, or the form with none.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Form {
    Listed(Version),
    AnyKeys,
}
fn pins_of(form: Form) -> &'static [SystemPin] {
    match form {
        Form::Listed(Version::Tree) => &TREE_OUTER,
        Form::Listed(Version::Level3) => &LEVEL3_PINS,
        Form::AnyKeys => &ANY_KEYS,
        Form::Listed(_) => &[],
    }
}
/// The decoded systems of one form. A caller loads them once and passes them to each check.
pub struct Systems {
    form: Form,
    there: Vec<Option<Decoded<ED>>>,
    /// The middle system of the tree, with its pin.
    below: Option<(&'static Pin, System<ED>)>,
}
pub(super) fn decoded(form: Form, p: &SystemPin, with: Option<&System<ED>>) -> Option<Decoded<ED>> {
    let (label, list) = (label_with_class(p), list_of(with));
    match form {
        Form::AnyKeys => {
            let pre = crate::words(p.pin.prefix()).ok()?;
            let (kp, kinds, terms) = listed(&p.pin, &pre, label, list)?;
            let sys = System::with_accumulator(
                &kind_words(&pre, &kp.kinds),
                terms,
                with,
                any_keys::columns_class(p.pin.ln()),
            )
            .ok()?;
            list_test(&sys.terms, &p.pin)?;
            any_keys::test(p, &sys)?;
            Some((sys, kinds))
        }
        Form::Listed(Version::Tree) => {
            let there =
                decode_with_list(&p.pin, label, list, |kinds, terms| System::with_own(kinds, terms, with))?;
            there.0.own.as_ref()?.test(p.pin.key(), &there.0.terms)?;
            Some(there)
        }
        Form::Listed(_) => {
            let there =
                decode_with_list(&p.pin, label, list, |kinds, terms| high::build(kinds, terms, with))?;
            high::test(p, &there.0)?;
            Some(there)
        }
    }
}
/// Decodes the systems with these system bytes.
pub(crate) fn load(form: Form, wanted: &[u8]) -> Systems {
    let pins = pins_of(form);
    let mut there: Vec<Option<Decoded<ED>>> = Vec::with_capacity(pins.len());
    for (i, p) in pins.iter().enumerate() {
        let with = there.get(sibling(pins, &there, i)).and_then(|t| t.as_ref());
        let t = if wanted.contains(&p.class) { decoded(form, p, with.map(|t| &t.0)) } else { None };
        there.push(t)
    }
    Systems { form, there, below: None }
}
/// Decodes the systems that serve the header.
pub(crate) fn load_for(version: Version, c: &Header) -> Systems {
    let form = Form::Listed(version);
    let mut loaded = load(form, &classes_of(pins_of(form), c));
    if let Some(a) = TREE_MIDDLE.iter().find(|a| version == Version::Tree && serves(c, a)) {
        let table = decode_with_list(a, label_of(a), None, |_, terms| Ok(System::table_alone(terms)));
        loaded.below = table.map(|t| (a, t.0))
    }
    loaded
}
/// Decodes each system of the form for unregistered keys.
pub(crate) fn load_any() -> Systems {
    load(Form::AnyKeys, &ANY_KEYS.iter().map(|p| p.class).collect::<Vec<_>>())
}
impl Systems {
    /// Whether these systems can check each aggregate under the header.
    pub fn serves(&self, c: &Header) -> bool {
        let middle = c.version() != Version::Tree || self.below(c).is_some();
        self.form == Form::Listed(c.version()) && all_ready(self, c) && middle
    }
    /// Whether each system of the form is loaded.
    pub fn whole(&self) -> bool {
        self.there.iter().all(Option::is_some)
    }
    /// The middle system under the header.
    pub(crate) fn below(&self, c: &Header) -> Option<(&Pin, &System<ED>)> {
        self.below.as_ref().filter(|b| serves(c, b.0)).map(|b| (b.0, &b.1))
    }
}
#[cfg(test)]
impl Systems {
    pub(crate) fn drop_middle(&mut self) {
        self.below = None
    }
}
impl Source for Systems {
    fn pins(&self) -> &[SystemPin] {
        pins_of(self.form)
    }
    fn ready(&self, i: usize) -> Option<&Decoded<ED>> {
        self.there.get(i)?.as_ref()
    }
    fn pins_below(&self) -> &[Pin] {
        if self.form == Form::Listed(Version::Tree) { &TREE_MIDDLE } else { &[] }
    }
}
