//! The rules of this crate on plain values, with no input or output. The pair calls them.

use std::collections::BTreeSet;

/// A validator's place in a scheme, with a key or with none.
#[derive(Clone, Copy)]
pub enum Role {
    Signer(u32),
    Member(u32),
}

impl Role {
    fn index(self) -> u32 {
        match self {
            Role::Signer(index) | Role::Member(index) => index,
        }
    }
}

/// Whether the two halves of a pair give the validator one place, where both know it.
pub fn one_place(main: Option<Role>, side: Option<Role>) -> bool {
    match (main, side) {
        (Some(a), Some(b)) => a.index() == b.index(),
        _ => true,
    }
}

/// A validator has the role of a signer if it can sign both halves, or if it keeps the role and both halves know it.
pub fn role(main: Option<Role>, side: Option<Role>, keeps: bool) -> Option<Role> {
    match (main, side) {
        (Some(Role::Signer(index)), Some(Role::Signer(_))) => Some(Role::Signer(index)),
        (Some(known), Some(_)) if keeps => Some(Role::Signer(known.index())),
        (Some(known), _) | (None, Some(known)) => Some(Role::Member(known.index())),
        (None, None) => None,
    }
}

fn add_all(set: &mut BTreeSet<u32>, who: &[u32]) {
    for i in 0..who.len() {
        set.insert(who[i]);
    }
}

/// The signers that passed in one half, and those that failed.
pub struct Verdicts {
    pub passed: Vec<u32>,
    pub failed: Vec<u32>,
}

/// Whether the vote of each signer is accepted, and the signers to name in ascending order. A vote is
/// accepted if both halves passed, and its signer is named if either half failed or a vote did not
/// split. The test for acceptance also covers a half that leaves a vote with no verdict.
pub fn judge(signers: &[u32], main: &Verdicts, side: &Verdicts, malformed: &[u32]) -> (Vec<bool>, Vec<u32>) {
    let (mut main_ok, mut side_ok, mut invalid) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    add_all(&mut main_ok, &main.passed);
    add_all(&mut side_ok, &side.passed);
    add_all(&mut invalid, &main.failed);
    add_all(&mut invalid, &side.failed);
    add_all(&mut invalid, malformed);
    let mut accepted = Vec::new();
    for i in 0..signers.len() {
        let signer = signers[i];
        accepted.push(main_ok.contains(&signer) && side_ok.contains(&signer) && !invalid.contains(&signer));
    }
    let mut named = Vec::new();
    while let Some(signer) = invalid.pop_first() {
        named.push(signer);
    }
    (accepted, named)
}
