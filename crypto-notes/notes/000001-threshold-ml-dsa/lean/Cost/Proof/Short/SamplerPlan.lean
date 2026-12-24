import Cost.Proof.Short.Sampler
import Cost.Proof.Noise.Draw
/-! # What the code of the samplers meets -/
noncomputable section
namespace Cost.Short
open Common ShortLived Cost.Ladder Cost.Mldsa
abbrev pairOf (b : ℕ) : Rep Pair := both (table (sized b)) (table (sized b))
def HintCode : Prop := ∀ (W : Widths) (n : ℕ), n ≤ 2 ^ 13 → Made 9032000 fun c => ∀ (O : Oracles) (cs : Fin n → Fin 256 → ℤ) w,
  table ball cs w → Ex O.library 0 O.port w (sample (hintLaw W cs)) (table (pairOf 60)) c (n * 37572000400 + 11527000100)
def KeyCode : Prop := ∀ (W : Widths) (B n : ℕ), Ranges W B n → Made 14960000 fun c => ∀ (O : Oracles) (cs : Fin n → Fin 256 → ℤ) w,
  table ball cs w → Ex O.library 0 O.port w (sample (keyLaw W cs)) (both (pairOf 1800) (table (pairOf 60))) c (n * 2 ^ 36 + 2 ^ 40)
end Cost.Short
