import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import MoulinHelped.Model.Coordinator
import MoulinHelped.Proof.Game.Field.Small
import MoulinHelped.Proof.Packed.AlgSeats
open Moulin MoulinMajority
/-! # The points of a given polynomial -/
noncomputable section
namespace Refine.Helped.Pk
open Rust
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Packed
variable {G : Setup} (t : MoulinHelped.Task G)

def zeros (b : Bool) (g : ℕ) : List (Party G) := ((dealtTo t b).rotate g).take t.f
def slotWeight (b : Bool) (n g s e : ℕ) : Fp :=
  (∏ r ∈ (range n).erase s, ((e : Fp) - slotAt r) * ((slotAt s : Fp) - slotAt r)⁻¹) *
    ((zeros t b g).map fun z => ((e : Fp) - G.point z) * ((slotAt s : Fp) - G.point z)⁻¹).prod

theorem give_sum (b : Bool) (n : ℕ) (y : ℕ → Fp) (g : ℕ) (j : Party G) :
    givenPoint t b n y g j = ∑ s ∈ range n, y s * slotWeight t b n g s (G.point j) := by
  have hz : (zeros t b g).Nodup := (List.nodup_rotate.2 (Packed.seats_nodup b)).sublist (List.take_sublist _ _)
  unfold givenPoint through
  simp only []
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero, Prod.fst_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [smul_eq_mul, Prod.fst_mul, mul_comm]
  congr 1
  unfold weight slotWeight
  rw [Prod.fst_prod]
  have herase : @Finset.erase _ (fun a b => Classical.propDecidable (a = b)) ((range n).disjSum (zeros t b g).toFinset) (Sum.inl s) =
      ((range n).erase s).disjSum (zeros t b g).toFinset := by
    ext a; rcases a with a | a <;> simp [Finset.mem_disjSum]
  rw [show (((dealtTo t b).rotate g).take t.f) = zeros t b g from rfl, herase, Finset.prod_disjSum,
    List.prod_toFinset _ hz]
  simp [Prod.fst_mul, Prod.fst_inv, Prod.fst_sub, Prod.fst_natCast]
end Refine.Helped.Pk
