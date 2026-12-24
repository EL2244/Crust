//! The caps of long sessions, and the sizes of the sums that they bound. Each prime takes two limbs, so that all limbs
//! lie below 2^25 in size, and a lift takes three auxiliary primes.

macro_rules! size {
    (limbs) => {
        8
    };
    (first limbs) => {
        [0, 2, 4, 6, 8]
    };
    (bits of a limb) => {
        25
    };
    (pairs) => {
        728
    };
    (ciphertexts) => {
        656
    };
    (bits of singles) => {
        49 + 43 + 14 + 10
    };
    (bits of a lift) => {
        122
    };
    (values passed) => {
        1 << 24
    };
}
