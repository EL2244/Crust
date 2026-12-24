//! Objects that the host names by number. Slots are reused and numbers are not, so a stale number of the same table reaches nothing.

use alloc::boxed::Box;
use alloc::vec::Vec;

/// The most objects that are stored at one time.
pub const SLOTS: u64 = 0x1_0000;
/// The most objects that are ever stored. Numbers stay below 2^52, which JavaScript represents exactly.
pub const SERIALS: u64 = 0x10_0000_0000;

/// Object number `serial * SLOTS + slot` is in that slot. Each object has its own allocation, which the
/// allocator erases when the object is dropped.
pub struct Table<T> {
    serial: u64,
    numbers: Vec<u64>,
    items: Vec<Option<Box<T>>>,
}

/// The first empty slot, or the number of slots.
fn first_free<T>(items: &[Option<Box<T>>]) -> usize {
    let mut i = 0;
    while i < items.len() && items[i].is_some() {
        i += 1;
    }
    i
}

impl<T> Table<T> {
    pub fn new() -> Table<T> {
        Table { serial: 0, numbers: Vec::new(), items: Vec::new() }
    }

    /// Stores x under a new number.
    pub fn add(&mut self, x: T) -> Option<u64> {
        let slot = first_free(&self.items);
        if SLOTS <= slot as u64 || SERIALS <= self.serial {
            return None;
        }
        let h = self.serial * SLOTS + slot as u64;
        self.serial += 1;
        if slot == self.items.len() {
            self.numbers.push(h);
            self.items.push(Some(Box::new(x)));
        } else {
            self.numbers[slot] = h;
            self.items[slot] = Some(Box::new(x));
        }
        Some(h)
    }

    /// The slot that was last given the number h.
    fn slot(&self, h: u64) -> Option<usize> {
        let i = (h % SLOTS) as usize;
        if i < self.numbers.len() && self.numbers[i] == h { Some(i) } else { None }
    }

    pub fn get(&self, h: u64) -> Option<&T> {
        let Some(i) = self.slot(h) else { return None };
        match &self.items[i] {
            Some(x) => Some(x),
            None => None,
        }
    }

    /// Removes the object.
    pub fn take(&mut self, h: u64) -> Option<Box<T>> {
        let Some(i) = self.slot(h) else { return None };
        core::mem::replace(&mut self.items[i], None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_stay_below_two_to_the_52() {
        let mut t = Table { serial: (1 << 36) - 1, ..Table::new() };
        assert_eq!(t.add(()), Some((1 << 52) - (1 << 16)));
        assert_eq!(t.add(()), None);
    }
}
