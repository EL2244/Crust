import Gyre.Async.Proof.Model.PlanGood
import Gyre.Async.Proof.Signing.Check
import Gyre.Async.Statement.Game.Calls
open Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical

variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L)

theorem sc_one : p.ways.sc 1 = 1 := by
  simpa [Setup.ways] using sc_alg p 1

theorem coords_unit : Plan.Coords Fq p.ways.unit 1 := by
  refine ⟨LinearMap.pi fun i' => if i' = 0 then p.sc ∘ₗ LinearMap.proj 0 else 0, fun i hi i' hi' => ?_⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : i' = 0 := by omega
  simp only [LinearMap.pi_apply, if_true, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval,
    Setup.ways]
  simpa using sc_alg p 1

theorem lift_scalar (φ : Sv) (x : Wire → V L) : (p.lift φ).ev x ∈ Set.range (algebraMap Fq (V L)) :=
  ⟨_, map_add _ _ _⟩

variable {s : Sid ℕ (V L)}

theorem sum_flatMap_le {α : Type} (L : List ℕ) (g : ℕ → List α) (w : α → ℕ) (b : ℕ → ℕ)
    (h : ∀ i ∈ L, ((g i).map w).sum ≤ b i) : ((L.flatMap g).map w).sum ≤ (L.map b).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem claims_le (s : Sid ℕ (V L)) (prev : List Shape) :
    (if prev = [] then 3 * 3584 * s.chunks else 0) ≤ 2 ^ rounds s prev := by
  unfold rounds
  by_cases hp : s.proves prev = true
  · rw [if_pos hp]
    split_ifs
    exacts [Plan.le_two_pow_lg _, Nat.zero_le _]
  · split_ifs with h
    · have : s.chunks = 0 := by simpa [Sid.proves, h] using hp
      simp [this]
    · exact Nat.zero_le _
theorem coordClaims_le (c : Ctx Fq (V L) ℕ) (s i prev) :
    (Luck.Deal.coordClaims c (Luck.Deal.inAll Fq L) s i prev).length ≤ 2 ^ rounds s prev := by
  rw [Luck.Deal.coordClaims_length]
  exact claims_le s prev
theorem dealMasked_len {D : Whole.BoxP (V L) ℕ} (hD : D.dealRounds = rounds) (cl : Whole.DealClaims Fq (V L) ℕ)
    (s i prev N ro x) : (Whole.dealMasked D cl s i prev N ro x).length = masks s prev - 2 := by
  unfold Whole.dealMasked masks
  split_ifs
  · rw [Whole.chainMasked_length, hD]
    omega
  · rfl

end Gyre.Async.Base
