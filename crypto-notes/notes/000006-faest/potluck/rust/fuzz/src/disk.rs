//! A store on disk against a map, through restarts and damage to its file.

use crate::{Input, directory, repair, unlocked};
use std::collections::BTreeMap;
use std::path::Path;
use tf_threshold::{SecretBytes, Sid, Store};

/// A file of slots, each of which ends with a checksum.
pub trait Disk: std::ops::Deref<Target: Store> + Sized {
    const SLOT: usize;
    fn open(path: &Path) -> tf_net::Result<Self>;
    fn held(&self) -> Vec<Sid>;
    fn discard(&self, sid: Sid);
    fn checksum(body: &[u8]) -> [u8; 32];
}

pub fn run<D: Disk>(input: &mut Input) {
    let path = directory().join("store");
    let open = || unlocked(|| D::open(&path));
    std::fs::write(&path, []).unwrap();
    let (mut store, mut model) = (open().unwrap(), BTreeMap::new());
    for _ in 0..input.byte() % 16 {
        let (sid, digest) = ([1 + input.byte() % 4; 32], [input.byte() % 3; 32]);
        match input.byte() % 4 {
            0 => {
                let secret = vec![input.byte() | 1; 1 + input.below(413)];
                let inserted = store.insert(&[(sid, SecretBytes::from(secret.clone()))]).is_ok();
                assert_eq!(inserted, !model.contains_key(&sid));
                model.entry(sid).or_insert((secret, None));
            }
            1 => {
                let bound = model.get_mut(&sid).map(|(_, bound)| *bound.get_or_insert(digest));
                assert_eq!(store.bind(sid, digest).is_ok(), bound == Some(digest));
            }
            2 => {
                store.discard(sid);
                model.remove(&sid);
            }
            _ => {
                assert!(D::open(&path).is_err(), "the file is locked");
                drop(store);
                store = open().unwrap();
            }
        }
        assert_eq!(store.read(sid).ok().as_deref(), model.get(&sid).map(|(secret, _)| &secret[..]));
    }
    drop(store);

    let (valid, forged) = (std::fs::read(&path).unwrap(), input.flag());
    let mut file = input.edit(&valid);
    if forged {
        file.chunks_exact_mut(D::SLOT).skip(1).for_each(|slot| repair(slot, D::checksum));
    }
    std::fs::write(&path, &file).unwrap();
    let Ok(store) = open() else { return assert!(file != valid || forged) };
    // After opening, what is left is the header, the records and zeros.
    let (held, slots) = (store.held(), std::fs::read(&path).unwrap());
    assert_eq!(
        slots.chunks(D::SLOT).filter(|slot| slot.iter().any(|&byte| byte != 0)).count(),
        1 + held.len()
    );
    assert!(forged || file != valid || held.len() == model.len());
    for sid in held {
        let (secret, free) = (store.read(sid).unwrap(), store.bind(sid, [9; 32]).is_ok());
        // The record is what its slot says: sid, flag, digest, length, secret.
        let slot = slots
            .chunks(D::SLOT)
            .skip(1)
            .find(|slot| slot.starts_with(&sid) && !slot.ends_with(&[0; 32]))
            .unwrap();
        assert_eq!(*secret, slot[67..][..u16::from_le_bytes([slot[65], slot[66]]).into()]);
        assert_eq!(free, slot[32] == 0 || slot[33..65] == [9; 32]);
        // Damage can lose a record, but it cannot change one or free one. A copy of the header reads as
        // an empty record, which the protocols refuse as malformed.
        let header = (vec![], None);
        let (old, bound) = if forged || sid == store.owner().unwrap() { &header } else { &model[&sid] };
        assert!(forged || (*secret == **old && free == bound.is_none()));
    }
}
