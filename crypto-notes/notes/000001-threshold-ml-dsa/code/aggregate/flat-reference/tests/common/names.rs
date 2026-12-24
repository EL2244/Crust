//! How the other verifier names and orders the checks.
use super::Kind;
use aggregate_flat_reference::Check::{self, *};
use aggregate_flat_reference::class::Form;

/// The name that the files give a check.
pub fn name(check: Check, kind: Kind) -> &'static str {
    let outer = matches!(kind, Kind::Held(Form::Whole1 { .. }));
    let registered = matches!(kind, Kind::Registered(_));
    match check {
        NonceBlock => "the block of nonces",
        FirstNonce if outer => "the first nonce",
        SecondNonce => "the second nonce",
        RingNonce => "a nonce of the ring rounds",
        EtaNonce | LinkNonce if outer => "a nonce of the links",
        ZerocheckNonce => "the nonce of the zerocheck",
        SkipNonce => "the nonce of the skip",
        OpeningNonce if outer => "a nonce of the opening",
        FirstNonce | KeyNonce | EtaNonce | RoundNonce | OpeningNonce => "grinding",
        RowsF => {
            if registered {
                "the folds' sum over F"
            } else {
                "the rows' sum over F"
            }
        }
        RowsFPrime => {
            if registered {
                "the folds' sum over F'"
            } else {
                "the rows' sum over F'"
            }
        }
        Layer => "a layer of the product tree",
        BottomSplit => "the split into table and data",
        BottomUpper => "the upper layer on the bits",
        BottomLower => "the lower layer on the bits",
        Nibble => "the four leaves of a nibble",
        Leaves => "the leaves",
        KeyRoot => "the key table's root",
        Sides => "the split into three sides",
        Carried => "carried claims",
        Zerocheck => "zerocheck final",
        Closing => "closing rounds",
        Tables => "slot table",
        Slices => {
            if outer {
                "the slices"
            } else {
                "ring switch"
            }
        }
        MergedSlices => "alignment",
        Root => {
            if outer {
                "the paths of the opening"
            } else {
                "root"
            }
        }
        Last => {
            if outer {
                "the end of the opening"
            } else {
                "last evaluation"
            }
        }
        _ => "no row names this check",
    }
}

/// The first failed check in each of the other verifier's two orders, as its rows show them. It makes the checks
/// of LATE after all others, and no row places the last two. In its second order Leaves comes right after the rounds
/// of the product trees.
pub fn firsts(failed: &[Check]) -> [Check; 2] {
    const LATE: [Check; 7] = [RoundNonce, RowsF, RowsFPrime, Leaves, Twist, PowerBits, PowerLeaves];
    let usual = *failed.iter().find(|c| !LATE.contains(c)).unwrap_or(&failed[0]);
    let after = [LinkNonce, Carried, MergedSlices].contains(&usual) || LATE.contains(&usual);
    [usual, if after && failed.contains(&Leaves) { Leaves } else { usual }]
}
