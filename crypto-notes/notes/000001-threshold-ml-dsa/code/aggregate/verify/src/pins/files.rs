//! The files of the pinned systems. The small and the fast set of a circuit share a term list and pieces.

const F6B_C61_KINDS: &[u8] = include_bytes!("../../tables/6b-c61.kinds");
const F6B_C61_PIECES: &[u8] = include_bytes!("../../tables/6b-c61.pieces");
const F6B_C61_TRC: &[u8] = include_bytes!("../../tables/6b-c61.trc");
const F6B_C63_KINDS: &[u8] = include_bytes!("../../tables/6b-c63.kinds");
const F6B_C93_KINDS: &[u8] = include_bytes!("../../tables/6b-c93.kinds");
const F6B_C93_PIECES: &[u8] = include_bytes!("../../tables/6b-c93.pieces");
const F6B_C93_TRC: &[u8] = include_bytes!("../../tables/6b-c93.trc");
const F6B_C95_KINDS: &[u8] = include_bytes!("../../tables/6b-c95.kinds");
const F6F_A_LC10_KINDS: &[u8] = include_bytes!("../../tables/6f-a-lc10.kinds");
const F6F_A_LC10_PIECES: &[u8] = include_bytes!("../../tables/6f-a-lc10.pieces");
const F6F_A_LC10_TRC: &[u8] = include_bytes!("../../tables/6f-a-lc10.trc");
const F6F_A_LC14_KINDS: &[u8] = include_bytes!("../../tables/6f-a-lc14.kinds");
const F6F_A_LC14_PIECES: &[u8] = include_bytes!("../../tables/6f-a-lc14.pieces");
const F6F_A_LC14_TRC: &[u8] = include_bytes!("../../tables/6f-a-lc14.trc");
const F6F_A_LC8_KINDS: &[u8] = include_bytes!("../../tables/6f-a-lc8.kinds");
const F6F_A_LC8_PIECES: &[u8] = include_bytes!("../../tables/6f-a-lc8.pieces");
const F6F_A_LC8_TRC: &[u8] = include_bytes!("../../tables/6f-a-lc8.trc");
const F6F_C157_KINDS: &[u8] = include_bytes!("../../tables/6f-c157.kinds");
const F6F_C157_PIECES: &[u8] = include_bytes!("../../tables/6f-c157.pieces");
const F6F_C157_TRC: &[u8] = include_bytes!("../../tables/6f-c157.trc");
const F6F_C159_KINDS: &[u8] = include_bytes!("../../tables/6f-c159.kinds");
const F6F_C161_KINDS: &[u8] = include_bytes!("../../tables/6f-c161.kinds");
const F6F_C161_PIECES: &[u8] = include_bytes!("../../tables/6f-c161.pieces");
const F6F_C161_TRC: &[u8] = include_bytes!("../../tables/6f-c161.trc");
const F6F_C163_KINDS: &[u8] = include_bytes!("../../tables/6f-c163.kinds");
const F6F_C165_KINDS: &[u8] = include_bytes!("../../tables/6f-c165.kinds");
const F6F_C165_PIECES: &[u8] = include_bytes!("../../tables/6f-c165.pieces");
const F6F_C165_TRC: &[u8] = include_bytes!("../../tables/6f-c165.trc");
const F6F_C167_KINDS: &[u8] = include_bytes!("../../tables/6f-c167.kinds");
const F6F_C173_KINDS: &[u8] = include_bytes!("../../tables/6f-c173.kinds");
const F6F_C173_PIECES: &[u8] = include_bytes!("../../tables/6f-c173.pieces");
const F6F_C173_TRC: &[u8] = include_bytes!("../../tables/6f-c173.trc");
const F6F_C175_KINDS: &[u8] = include_bytes!("../../tables/6f-c175.kinds");
const F6F_C177_KINDS: &[u8] = include_bytes!("../../tables/6f-c177.kinds");
const F6F_C177_PIECES: &[u8] = include_bytes!("../../tables/6f-c177.pieces");
const F6F_C177_TRC: &[u8] = include_bytes!("../../tables/6f-c177.trc");
const F6F_C179_KINDS: &[u8] = include_bytes!("../../tables/6f-c179.kinds");
const F6F_C181_KINDS: &[u8] = include_bytes!("../../tables/6f-c181.kinds");
const F6F_C181_PIECES: &[u8] = include_bytes!("../../tables/6f-c181.pieces");
const F6F_C181_TRC: &[u8] = include_bytes!("../../tables/6f-c181.trc");
const F6F_C183_KINDS: &[u8] = include_bytes!("../../tables/6f-c183.kinds");
const F6F_C205_KINDS: &[u8] = include_bytes!("../../tables/6f-c205.kinds");
const F6F_C205_PIECES: &[u8] = include_bytes!("../../tables/6f-c205.pieces");
const F6F_C205_TRC: &[u8] = include_bytes!("../../tables/6f-c205.trc");
const F6F_C207_KINDS: &[u8] = include_bytes!("../../tables/6f-c207.kinds");
const F6F_C209_KINDS: &[u8] = include_bytes!("../../tables/6f-c209.kinds");
const F6F_C209_PIECES: &[u8] = include_bytes!("../../tables/6f-c209.pieces");
const F6F_C209_TRC: &[u8] = include_bytes!("../../tables/6f-c209.trc");
const F6F_C211_KINDS: &[u8] = include_bytes!("../../tables/6f-c211.kinds");
const F6F_C213_KINDS: &[u8] = include_bytes!("../../tables/6f-c213.kinds");
const F6F_C213_PIECES: &[u8] = include_bytes!("../../tables/6f-c213.pieces");
const F6F_C213_TRC: &[u8] = include_bytes!("../../tables/6f-c213.trc");
const F6F_C215_KINDS: &[u8] = include_bytes!("../../tables/6f-c215.kinds");
const F77_C113_KINDS: &[u8] = include_bytes!("../../tables/77-c113.kinds");
const F77_C113_PIECES: &[u8] = include_bytes!("../../tables/77-c113.pieces");
const F77_C113_TRC: &[u8] = include_bytes!("../../tables/77-c113.trc");
const F77_C115_KINDS: &[u8] = include_bytes!("../../tables/77-c115.kinds");
const F77_C117_KINDS: &[u8] = include_bytes!("../../tables/77-c117.kinds");
const F77_C117_PIECES: &[u8] = include_bytes!("../../tables/77-c117.pieces");
const F77_C117_TRC: &[u8] = include_bytes!("../../tables/77-c117.trc");
const F77_C119_KINDS: &[u8] = include_bytes!("../../tables/77-c119.kinds");
const F77_C121_KINDS: &[u8] = include_bytes!("../../tables/77-c121.kinds");
const F77_C121_PIECES: &[u8] = include_bytes!("../../tables/77-c121.pieces");
const F77_C121_TRC: &[u8] = include_bytes!("../../tables/77-c121.trc");
const F77_C123_KINDS: &[u8] = include_bytes!("../../tables/77-c123.kinds");
const F77_C17_KINDS: &[u8] = include_bytes!("../../tables/77-c17.kinds");
const F77_C17_PIECES: &[u8] = include_bytes!("../../tables/77-c17.pieces");
const F77_C17_TRC: &[u8] = include_bytes!("../../tables/77-c17.trc");
const F77_C19_KINDS: &[u8] = include_bytes!("../../tables/77-c19.kinds");
const F77_C21_KINDS: &[u8] = include_bytes!("../../tables/77-c21.kinds");
const F77_C21_PIECES: &[u8] = include_bytes!("../../tables/77-c21.pieces");
const F77_C21_TRC: &[u8] = include_bytes!("../../tables/77-c21.trc");
const F77_C23_KINDS: &[u8] = include_bytes!("../../tables/77-c23.kinds");
const F77_C25_KINDS: &[u8] = include_bytes!("../../tables/77-c25.kinds");
const F77_C25_PIECES: &[u8] = include_bytes!("../../tables/77-c25.pieces");
const F77_C25_TRC: &[u8] = include_bytes!("../../tables/77-c25.trc");
const F77_C27_KINDS: &[u8] = include_bytes!("../../tables/77-c27.kinds");
const F79_C109_KINDS: &[u8] = include_bytes!("../../tables/79-c109.kinds");
const F79_C109_PIECES: &[u8] = include_bytes!("../../tables/79-c109.pieces");
const F79_C109_TRC: &[u8] = include_bytes!("../../tables/79-c109.trc");
const F79_C111_KINDS: &[u8] = include_bytes!("../../tables/79-c111.kinds");
const F79_C13_KINDS: &[u8] = include_bytes!("../../tables/79-c13.kinds");
const F79_C13_PIECES: &[u8] = include_bytes!("../../tables/79-c13.pieces");
const F79_C13_TRC: &[u8] = include_bytes!("../../tables/79-c13.trc");
const F79_C141_KINDS: &[u8] = include_bytes!("../../tables/79-c141.kinds");
const F79_C141_PIECES: &[u8] = include_bytes!("../../tables/79-c141.pieces");
const F79_C141_TRC: &[u8] = include_bytes!("../../tables/79-c141.trc");
const F79_C143_KINDS: &[u8] = include_bytes!("../../tables/79-c143.kinds");
const F79_C15_KINDS: &[u8] = include_bytes!("../../tables/79-c15.kinds");
const F79_C169_KINDS: &[u8] = include_bytes!("../../tables/79-c169.kinds");
const F79_C169_PIECES: &[u8] = include_bytes!("../../tables/79-c169.pieces");
const F79_C169_TRC: &[u8] = include_bytes!("../../tables/79-c169.trc");
const F79_C171_KINDS: &[u8] = include_bytes!("../../tables/79-c171.kinds");
const F79_C29_KINDS: &[u8] = include_bytes!("../../tables/79-c29.kinds");
const F79_C29_PIECES: &[u8] = include_bytes!("../../tables/79-c29.pieces");
const F79_C29_TRC: &[u8] = include_bytes!("../../tables/79-c29.trc");
const F79_C31_KINDS: &[u8] = include_bytes!("../../tables/79-c31.kinds");
const F7D_C16_KINDS: &[u8] = include_bytes!("../../tables/7d-c16.kinds");
const F7D_C16_PIECES: &[u8] = include_bytes!("../../tables/7d-c16.pieces");
const F7D_C16_TRC: &[u8] = include_bytes!("../../tables/7d-c16.trc");
const F7D_C18_KINDS: &[u8] = include_bytes!("../../tables/7d-c18.kinds");
const F7D_C20_KINDS: &[u8] = include_bytes!("../../tables/7d-c20.kinds");
const F7D_C20_PIECES: &[u8] = include_bytes!("../../tables/7d-c20.pieces");
const F7D_C20_TRC: &[u8] = include_bytes!("../../tables/7d-c20.trc");
const F7D_C22_KINDS: &[u8] = include_bytes!("../../tables/7d-c22.kinds");
const F7D_C24_KINDS: &[u8] = include_bytes!("../../tables/7d-c24.kinds");
const F7D_C24_PIECES: &[u8] = include_bytes!("../../tables/7d-c24.pieces");
const F7D_C24_TRC: &[u8] = include_bytes!("../../tables/7d-c24.trc");
const F7D_C26_KINDS: &[u8] = include_bytes!("../../tables/7d-c26.kinds");
const F7D_C28_KINDS: &[u8] = include_bytes!("../../tables/7d-c28.kinds");
const F7D_C28_PIECES: &[u8] = include_bytes!("../../tables/7d-c28.pieces");
const F7D_C28_TRC: &[u8] = include_bytes!("../../tables/7d-c28.trc");
const F7D_C30_KINDS: &[u8] = include_bytes!("../../tables/7d-c30.kinds");
const F7D_C48_KINDS: &[u8] = include_bytes!("../../tables/7d-c48.kinds");
const F7D_C48_PIECES: &[u8] = include_bytes!("../../tables/7d-c48.pieces");
const F7D_C48_TRC: &[u8] = include_bytes!("../../tables/7d-c48.trc");
const F7D_C50_KINDS: &[u8] = include_bytes!("../../tables/7d-c50.kinds");
const F7D_C52_KINDS: &[u8] = include_bytes!("../../tables/7d-c52.kinds");
const F7D_C52_PIECES: &[u8] = include_bytes!("../../tables/7d-c52.pieces");
const F7D_C52_TRC: &[u8] = include_bytes!("../../tables/7d-c52.trc");
const F7D_C54_KINDS: &[u8] = include_bytes!("../../tables/7d-c54.kinds");
#[cfg(not(test))]
const ROWS: usize = 59;
/// Tests hold one row more, with a forged list under a digest that it does not have.
#[cfg(test)]
pub(crate) const ROWS: usize = 60;
/// For each system its prefix, its packed term list and its pieces.
pub(crate) static FILES: [[&[u8]; 3]; ROWS] = [
    [F7D_C16_KINDS, F7D_C16_TRC, F7D_C16_PIECES],
    [F7D_C18_KINDS, F7D_C16_TRC, F7D_C16_PIECES],
    [F7D_C20_KINDS, F7D_C20_TRC, F7D_C20_PIECES],
    [F7D_C22_KINDS, F7D_C20_TRC, F7D_C20_PIECES],
    [F7D_C24_KINDS, F7D_C24_TRC, F7D_C24_PIECES],
    [F7D_C26_KINDS, F7D_C24_TRC, F7D_C24_PIECES],
    [F7D_C28_KINDS, F7D_C28_TRC, F7D_C28_PIECES],
    [F7D_C30_KINDS, F7D_C28_TRC, F7D_C28_PIECES],
    [F7D_C48_KINDS, F7D_C48_TRC, F7D_C48_PIECES],
    [F7D_C50_KINDS, F7D_C48_TRC, F7D_C48_PIECES],
    [F7D_C52_KINDS, F7D_C52_TRC, F7D_C52_PIECES],
    [F7D_C54_KINDS, F7D_C52_TRC, F7D_C52_PIECES],
    [F77_C17_KINDS, F77_C17_TRC, F77_C17_PIECES],
    [F77_C19_KINDS, F77_C17_TRC, F77_C17_PIECES],
    [F77_C21_KINDS, F77_C21_TRC, F77_C21_PIECES],
    [F77_C23_KINDS, F77_C21_TRC, F77_C21_PIECES],
    [F77_C113_KINDS, F77_C113_TRC, F77_C113_PIECES],
    [F77_C115_KINDS, F77_C113_TRC, F77_C113_PIECES],
    [F77_C117_KINDS, F77_C117_TRC, F77_C117_PIECES],
    [F77_C119_KINDS, F77_C117_TRC, F77_C117_PIECES],
    [F77_C25_KINDS, F77_C25_TRC, F77_C25_PIECES],
    [F77_C27_KINDS, F77_C25_TRC, F77_C25_PIECES],
    [F77_C121_KINDS, F77_C121_TRC, F77_C121_PIECES],
    [F77_C123_KINDS, F77_C121_TRC, F77_C121_PIECES],
    [F79_C109_KINDS, F79_C109_TRC, F79_C109_PIECES],
    [F79_C111_KINDS, F79_C109_TRC, F79_C109_PIECES],
    [F79_C13_KINDS, F79_C13_TRC, F79_C13_PIECES],
    [F79_C15_KINDS, F79_C13_TRC, F79_C13_PIECES],
    [F79_C29_KINDS, F79_C29_TRC, F79_C29_PIECES],
    [F79_C31_KINDS, F79_C29_TRC, F79_C29_PIECES],
    [F79_C141_KINDS, F79_C141_TRC, F79_C141_PIECES],
    [F79_C143_KINDS, F79_C141_TRC, F79_C141_PIECES],
    [F79_C169_KINDS, F79_C169_TRC, F79_C169_PIECES],
    [F79_C171_KINDS, F79_C169_TRC, F79_C169_PIECES],
    [F6F_A_LC8_KINDS, F6F_A_LC8_TRC, F6F_A_LC8_PIECES],
    [F6F_A_LC10_KINDS, F6F_A_LC10_TRC, F6F_A_LC10_PIECES],
    [F6F_A_LC14_KINDS, F6F_A_LC14_TRC, F6F_A_LC14_PIECES],
    [F6F_C157_KINDS, F6F_C157_TRC, F6F_C157_PIECES],
    [F6F_C159_KINDS, F6F_C157_TRC, F6F_C157_PIECES],
    [F6F_C161_KINDS, F6F_C161_TRC, F6F_C161_PIECES],
    [F6F_C163_KINDS, F6F_C161_TRC, F6F_C161_PIECES],
    [F6F_C165_KINDS, F6F_C165_TRC, F6F_C165_PIECES],
    [F6F_C167_KINDS, F6F_C165_TRC, F6F_C165_PIECES],
    [F6F_C173_KINDS, F6F_C173_TRC, F6F_C173_PIECES],
    [F6F_C175_KINDS, F6F_C173_TRC, F6F_C173_PIECES],
    [F6F_C177_KINDS, F6F_C177_TRC, F6F_C177_PIECES],
    [F6F_C179_KINDS, F6F_C177_TRC, F6F_C177_PIECES],
    [F6F_C181_KINDS, F6F_C181_TRC, F6F_C181_PIECES],
    [F6F_C183_KINDS, F6F_C181_TRC, F6F_C181_PIECES],
    [F6F_C205_KINDS, F6F_C205_TRC, F6F_C205_PIECES],
    [F6F_C207_KINDS, F6F_C205_TRC, F6F_C205_PIECES],
    [F6F_C209_KINDS, F6F_C209_TRC, F6F_C209_PIECES],
    [F6F_C211_KINDS, F6F_C209_TRC, F6F_C209_PIECES],
    [F6F_C213_KINDS, F6F_C213_TRC, F6F_C213_PIECES],
    [F6F_C215_KINDS, F6F_C213_TRC, F6F_C213_PIECES],
    [F6B_C61_KINDS, F6B_C61_TRC, F6B_C61_PIECES],
    [F6B_C63_KINDS, F6B_C61_TRC, F6B_C61_PIECES],
    [F6B_C93_KINDS, F6B_C93_TRC, F6B_C93_PIECES],
    [F6B_C95_KINDS, F6B_C93_TRC, F6B_C93_PIECES],
    #[cfg(test)]
    [F7D_C28_KINDS, include_bytes!("../../vectors/forged-28.trc"), F7D_C28_PIECES],
];

// Each pin names a row of the table.
const _: () = {
    use crate::pins::{ANY_KEYS, LEVEL3_PINS, RING, TREE_MIDDLE, TREE_OUTER, TWO_LAYER};
    let outer: [&[crate::pins::SystemPin]; 5] = [&TWO_LAYER, &RING, &ANY_KEYS, &TREE_OUTER, &LEVEL3_PINS];
    let mut k = 0;
    while k < outer.len() {
        let mut i = 0;
        while i < outer[k].len() {
            assert!(outer[k][i].pin.files < ROWS);
            i += 1
        }
        k += 1
    }
    let mut i = 0;
    while i < TREE_MIDDLE.len() {
        assert!(TREE_MIDDLE[i].files < ROWS);
        i += 1
    }
};
