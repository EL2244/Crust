import MoulinMajority.Counted.Proof.Coordinator.GateLongParse
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {E : Library} {v : Val} {c : Code} {a m : ℕ} {d : Bytes}

def brief (d : Bytes) : Option (List Bytes × Option Bytes) := (decodeParts d).map fun l => (l.take 7, l.getLast?)
theorem brief_made : Made 4000 fun g => ∀ E a (d : Bytes) w, a < 2 ^ 258 → sized a d w →
    Ev E w (brief d) (maybe (_root_.Cost.both (many (sized a) 7) (maybe (sized a)))) g (2 ^ 24 + 19200 * a) := found_made
def chopped (d : Bytes) : Bytes := encode (pieces (.replicate (d.length / 64) 64) d)
theorem chopped_made : Made 4000 fun g => ∀ E a (d : Bytes) w, a < 2 ^ 258 → sized a d w →
    Ev E w (chopped d) (sized (2 * a)) g (2 ^ 24 + 16800 * a) :=
  ⟨_, fun E a d w e h => (chop_made.spec E a d w e h).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem evBrief (h : Ev E v d (sized a) c m) (e : a < 2 ^ 258) : Ev E v (brief d) (maybe (_root_.Cost.both (many (sized a) 7) (maybe (sized a))))
    (.comp brief_made.code c) (m + (2 ^ 24 + 19200 * a) + 1) := h.comp fun w => brief_made.spec E a d w e
theorem evChopped (h : Ev E v d (sized a) c m) (e : a < 2 ^ 258) : Ev E v (chopped d) (sized (2 * a))
    (.comp chopped_made.code c) (m + (2 ^ 24 + 16800 * a) + 1) := h.comp fun w => chopped_made.spec E a d w e
end MoulinMajority.Counted.Cheaters.Gate
