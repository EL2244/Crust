import Model.Sign.CircNoise
import Model.Sign.Accept
import Model.Sign.Noise
import Model.Sign.Fp
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1000
namespace Sig.Circ
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

attribute [local irreducible] sumTo sumBits

section
variable {K : Type _} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
open Noise

theorem sumNums_replicate (w m : Nat) (ws : List Nat) (F : List Nat → K) :
    sumNums (List.replicate m w ++ ws) F = ((2 ^ w : Nat) : K) ^ m *
      avgVec (2 ^ w) m (fun U => sumNums ws (fun l => F ((List.range m).map U ++ l))) := by
  induction m generalizing F with
  | zero => simp only [List.replicate, List.nil_append, avgVec, List.range_zero, List.map_nil]; grind
  | succ m ih =>
    have hN := Field.mul_inv_cancel (cast_ne (K := K) (Nat.two_pow_pos w))
    simp only [List.replicate, List.cons_append, sumNums, avgVec, ih, sumTo_mul_left, avg_eq,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : ∀ (u : Nat) (U : Nat → Nat), vcons u U ∘ Nat.succ = U := fun _ _ => rfl
    simp only [e, vcons, Semiring.pow_succ]
    generalize sumTo (2 ^ w) _ = S
    grind

theorem avgVec_add' {N : Nat} : ∀ (m : Nat) (F G : (Nat → Nat) → K),
    avgVec N m (fun U => F U + G U) = avgVec N m F + avgVec N m G := by
  intro m
  induction m with
  | zero => intro F G; rfl
  | succ m ih =>
    intro F G
    show avg N (fun u => avgVec N m (fun U => F (vcons u U) + G (vcons u U))) = avg N _ + avg N _
    rw [← avg_add]; exact avg_congr (fun u _ => ih _ _)

theorem expE_add' (G H : Nat → K) : expE (fun e => G e + H e) = expE G + expE H := by
  unfold expE
  rw [← avgVec_add']
  exact avgVec_congr _ (fun U _ => avgVec_add' _ _ _)

end

end Sig.Circ
