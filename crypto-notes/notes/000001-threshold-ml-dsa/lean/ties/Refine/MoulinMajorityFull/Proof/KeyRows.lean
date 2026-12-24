import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Online
open Common
namespace Refine.MoulinMajorityFull
open MoulinMajority Moulin.Proof Shared.Games

theorem rowsOn_fst (g : Weights) (x : Vals) (l : ℕ) (hl : l < 21) :
    (rowsOn g x l).1 = ∑ k, ((((g (.ofNat 21 l) k).val : ℤ) - 128 : ℤ) : Moulin.Fp) * (x k).1 + (x (1280 + l)).1 := by
  simp only [rowsOn, cut, if_pos hl, Prod.fst_add, Prod.fst_sum, zsmul_eq_mul, Prod.fst_mul, Prod.fst_intCast]

theorem rowsOn_snd (g : Weights) (x : Vals) (l : ℕ) (hl : l < 21) :
    (rowsOn g x l).2 = ∑ k, ((((g (.ofNat 21 l) k).val : ℤ) - 128 : ℤ) : Fq) * (x k).2 + (x (1280 + l)).2 := by
  simp only [rowsOn, cut, if_pos hl, Prod.snd_add, Prod.snd_sum, zsmul_eq_mul, Prod.snd_mul, Prod.snd_intCast]

end Refine.MoulinMajorityFull
