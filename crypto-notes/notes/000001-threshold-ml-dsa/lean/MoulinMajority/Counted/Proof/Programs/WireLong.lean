import MoulinMajority.Counted.Proof.Programs.WireLongParse
open Common Cost
noncomputable section
namespace MoulinMajority.Counted.Programs.Wire
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val
theorem encodeLong_made : Made (2 ^ 12) fun g => ∀ E B (l : List Bytes) w, B < 2 ^ 257 → sized B l w →
    Ev E w (encode l) (sized (6 * B)) g (2 ^ 15 * B + 2 ^ 20) := encode_long
theorem decodeFew_made : Made (2 ^ 12) fun g => ∀ E a (d : Bytes) w, a < 2 ^ 257 → sized a d w →
    Ev E w ((decodeParts d).filter fun l => l.length ≤ 8) (maybe (strings a 8)) g (2 ^ 13 * a + 2 ^ 24) := decode_few
theorem cells_made : Made (2 ^ 12) fun g => ∀ E a (y : Bytes) w, a < 2 ^ 257 → sized a y w →
    Ev E w (y.map (·.val)) (fits (16 * a) (many (sized 9) a)) g (2 ^ 16 * a + 2 ^ 20) := cells_long
end MoulinMajority.Counted.Programs.Wire
