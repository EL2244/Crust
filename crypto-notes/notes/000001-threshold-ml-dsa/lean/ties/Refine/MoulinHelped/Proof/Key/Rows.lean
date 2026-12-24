import MoulinHelped.Model.Online
import MoulinHelped.Proof.Game.Field
open Common Moulin MoulinMajority
namespace Refine.Helped
open MoulinHelped Moulin.Proof Shared.Games

theorem rowsOn_fst (g : Weights) (x : Vals) (l : ℕ) (hl : l < 21) :
    (rowsOn g x l).1 = ∑ k, ((((g (.ofNat 21 l) k).val : ℤ) - 128 : ℤ) : Fp) * (x k).1 + (x (1280 + l)).1 := by
  simp only [rowsOn, cut, if_pos hl, Prod.fst_add, Prod.fst_sum, zsmul_eq_mul, Prod.fst_mul, Prod.fst_intCast]

theorem rowsOn_snd (g : Weights) (x : Vals) (l : ℕ) (hl : l < 21) :
    (rowsOn g x l).2 = ∑ k, ((((g (.ofNat 21 l) k).val : ℤ) - 128 : ℤ) : Fq) * (x k).2 + (x (1280 + l)).2 := by
  simp only [rowsOn, cut, if_pos hl, Prod.snd_add, Prod.snd_sum, zsmul_eq_mul, Prod.snd_mul, Prod.snd_intCast]

theorem lives_iff (b : Bool × Bool) (Tz : Vec 6 Fp) :
    Lives b Tz ↔ (b.1 = true ∧ b.2 = true) ∧ ∀ c, (Tz c).val < 8380417 <<< 20 := by
  unfold Lives
  simp only [Nat.shiftLeft_eq, Prod.ext_iff]
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, fun c => ?_⟩ <;> have := h' c <;> simp only [q] at * <;> omega

end Refine.Helped
