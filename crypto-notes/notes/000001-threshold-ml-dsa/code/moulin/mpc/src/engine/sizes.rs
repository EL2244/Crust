//! The caps on a layout, and the sizes of the sums that they bound. They come from a macro, so that the module long can
//! build the same files on sizes of its own.

macro_rules! size {
    (limbs) => {
        6
    };
    (first limbs) => {
        [0, 2, 3, 4, 6]
    };
    (bits of a limb) => {
        33
    };
    (pairs) => {
        192
    };
    (ciphertexts) => {
        176
    };
    (bits of singles) => {
        49 + 43 + 14 + 8
    };
    (bits of a lift) => {
        120
    };
    (values passed) => {
        1 << 22
    };
}
