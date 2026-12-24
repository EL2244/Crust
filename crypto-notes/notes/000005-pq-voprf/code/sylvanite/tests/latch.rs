//! The latch alone, compiled from its source.
extern crate alloc;
use std::cell::Cell;
use sylvanite::Error;

#[path = "../src/latch.rs"]
#[allow(dead_code)]
mod latch;

thread_local!(static ERASED: Cell<bool> = const { Cell::new(false) });

struct Reply;

impl zeroize::Zeroize for Reply {
    fn zeroize(&mut self) {
        ERASED.set(true)
    }
}

/// The key changes during a call and changes back: the reply is erased, and nothing runs again. Nothing runs on a changed key.
#[test]
fn withheld_and_closed() {
    let (latch, key) = (latch::Latch::new(), Cell::new(0));
    let run = |f: &dyn Fn()| latch.run(&key, |k| [k.get(); 8], || Ok((f(), Reply).1)).err();
    assert_eq!((run(&|| ()), ERASED.get()), (None, false));
    assert_eq!((run(&|| key.set(1)), ERASED.get()), (Some(Error::Fault), true));
    key.set(0);
    assert_eq!(run(&|| panic!("ran")), Some(Error::Fault));
    assert_eq!(latch::Latch::new().run(&(), |_| [1; 8], || -> Result<u8, _> { panic!("ran") }), Err(Error::Fault));
}
