//! The place of each word of a message in its table (tools 8).
use aggregate_flat_reference::binary::{E, E4};
use aggregate_flat_reference::boolean::message_row;

#[test]
fn each_word_of_a_message_has_its_place() {
    for i in 0..27 {
        let (cr, idx) = [(1, 8 + i), (1, 23 + i), (0, 2)][usize::from(i >= 9) + usize::from(i == 26)];
        let point = i | cr << 6 | idx << 7;
        let zc: Vec<E4> = (0..20).map(|k| if point >> k & 1 == 1 { E::ONE } else { E::ZERO }).collect();
        let mut words = [!(1 << i); 27];
        words[i] = 1 << i;
        assert!(message_row(&zc, &words) == E::ONE, "word {i}");
    }
}
