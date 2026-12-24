import Model.Smooth.Cond5
import Model.Smooth.Laws
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 3000
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps exp rho pm mass Noise.avgVec prodTo

open Skel (Dist Dom)
open Sig.Real (ofRat)
open Sig.Assemble (Rq coef ofInts matVec)

open Classical in
/-- The matrices that the whole dither of the small set does not smooth to within 2^−1000. -/
noncomputable def badMat (A : E2E.Mat) : Bool :=
  decide (¬ Smooth 2816 1536 (tv ((11432 * 11432 : Nat) : ℝ) ((1809 * 1809 : Nat) : ℝ)) (phi A) (((2 ^ 1000 : Nat) : ℝ)⁻¹))

/-- 1 + 2^−81.5, per attempt. -/
def F0 : Rat := 1 + 7 / (10 * 2 ^ 81)

theorem dl_ofRat_inv_pow (k : Nat) : ofRat (1 / 2 ^ k) = (((2 ^ k : Nat) : ℝ))⁻¹ := by
  rw [show (1 : Rat) / 2 ^ k = (((2 ^ k : Nat) : Rat))⁻¹ by rw [Rat.natCast_pow, Rat.div_def, Rat.one_mul]; rfl,
    Real.ofRat_inv, Real.ofRat_natCast]

theorem dl_ind_iv (p : Prop) (i j : Decidable p) : ofRat (Skel.ind (@decide p i)) = @iv ℝ _ _ p j := by
  unfold iv
  cases i with
  | isTrue h => rw [if_pos h]; rfl
  | isFalse h => rw [if_neg h]; rfl

theorem dl_pm_draws_unif (N n : Nat) {v : Nat → Nat} (hs : Supp n v) (hv : ∀ i, i < n → v i < N) :
    pm (E2E.draws (E2E.unifNat N) 0 n) v = ((N : ℝ)⁻¹) ^ n := by
  unfold E2E.draws E2E.unifNat
  rw [pm_prodF _ _ _ hs, ← prodTo_const]
  exact prodTo_congr (fun i hi => by rw [pm_unif List.nodup_range (List.mem_range.2 (hv i hi)), List.length_range])

def liftY (X e : Nat → Int) : Nat → Int := cut 2816 fun n => Lift.lifted (E2E.lam n) (X n) (e n)
def toFq (w : Nat → Int) : Nat → Fq := fun m => if m < 1536 then (w m : Fq) else 0

theorem dl_prodTo_inv (n : Nat) (f : Nat → ℝ) : prodTo n (fun i => (f i)⁻¹) = (prodTo n f)⁻¹ := by
  induction n with
  | zero => rw [prodTo_zero, prodTo_zero, Field.inv_one]
  | succ n ih => rw [prodTo_succ, prodTo_succ, ih, Field.inv_mul]

theorem dl_mass_draws {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : Nat) : (E2E.draws d a n).mass = 1 :=
  Skel.prodF_mass _ (fun _ => h) _

theorem dl_mass_unif {n : Nat} (h : 0 < n) : (E2E.unifNat n).mass = 1 :=
  Dist.mass_unif (fun e => by have := congrArg List.length e; rw [List.length_range] at this; exact Nat.ne_of_gt h this)

end Sm
