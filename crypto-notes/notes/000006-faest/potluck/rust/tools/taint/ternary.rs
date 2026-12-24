
// Appended to a copy of tf-core by scripts/taint.sh.
extern crate self as tf_core;

/// VPTERNLOG, which MemorySanitizer cannot follow, in terms of AND and OR.
#[allow(missing_docs)]
pub mod ternary {
    use std::arch::x86_64::{__m128i, __m256i, __m512i};
    use std::mem::transmute;

    macro_rules! ternary_logic {
        ($name:ident, $vector:ty, $words:literal) => {
            #[inline(always)]
            pub fn $name<const TABLE: i32>(a: $vector, b: $vector, c: $vector) -> $vector {
                // SAFETY: vectors are plain data.
                let [a, b, c] = unsafe { transmute::<_, [[u64; $words]; 3]>([a, b, c]) };
                let mut out = [0; $words];
                for row in 0..8 {
                    if TABLE >> row & 1 == 1 {
                        let literal = |word: u64, bit: i32| if row & bit == 0 { !word } else { word };
                        for i in 0..$words {
                            out[i] |= literal(a[i], 4) & literal(b[i], 2) & literal(c[i], 1);
                        }
                    }
                }
                // SAFETY: as above.
                unsafe { transmute(out) }
            }
        };
    }

    ternary_logic!(_mm_ternarylogic_epi64, __m128i, 2);
    ternary_logic!(_mm256_ternarylogic_epi64, __m256i, 4);
    ternary_logic!(_mm512_ternarylogic_epi64, __m512i, 8);
}
