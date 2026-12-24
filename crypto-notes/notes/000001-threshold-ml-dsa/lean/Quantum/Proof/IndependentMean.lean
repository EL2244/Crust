import Quantum.Proof.Bridge
import Quantum.Witness.IndependentClaims
import Quantum.Statement.Independent
import Quantum.Proof.RangeAvg
import Quantum.Proof.RangeDeg
import Common.Prog
/-! # A function of low degree has one mean under keyed tables and under uniform ones -/
noncomputable section
namespace Quantum.Wise
open Classical Common Range
open scoped ENNReal
variable {A B Z κ : Type} {V : Z → Type}

theorem sum_map [Fintype A] [Fintype B] (ρ : PMF A) (r : A → B) (f : B → ℝ) :
    ∑ a, (ρ a).toReal * f (r a) = ∑ b, (ρ.map r b).toReal * f b := by
  have e (b : B) : (ρ.map r b).toReal = ∑ a, if b = r a then (ρ a).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => by split <;> simp [PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (r a) (fun b _ hb => by simp [hb]) (by simp)]
  simp
theorem sum_unif [Fintype A] [Nonempty A] (f : A → ℝ) : ∑ a, (unif A a).toReal * f a = Range.avg f := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Range.avg]
  rw [← Finset.mul_sum, div_eq_inv_mul]
variable [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
/-- A table on F, split into its part on T and the rest. -/
def split (F T : Finset Z) (h : T ⊆ F) :
    ((z : F) → V z) ≃ ((z : T) → V z) × ((b : {b : F // b.1 ∉ T}) → V b.1.1) where
  toFun u := (fun z => u ⟨z.1, h z.2⟩, fun b => u b.1)
  invFun w z := if m : z.1 ∈ T then w.1 ⟨z.1, m⟩ else w.2 ⟨z, m⟩
  left_inv u := funext fun z => by dsimp only; split <;> rfl
  right_inv w := Prod.ext (funext fun z => dif_pos z.2) (funext fun b => dif_neg b.2)
theorem mean_eq {ω : PMF κ} {tab : κ → (z : Z) → V z} {D : ℕ} (hw : Wise ω tab D) (F : Finset Z)
    {P : ((z : F) → V z) → ℝ} (hP : Deg D P) :
    ∑ u, (ω.map (fun k (z : F) => tab k z) u).toReal * P u = Range.avg P := by
  induction hP using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T₀, hT, hg⟩ := hg
    let T : Finset Z := T₀.image Subtype.val
    have sub : T ⊆ F := fun z hz => by obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hz; exact b.2
    let g' (w : (z : T) → V z) : ℝ := g ((split F T sub).symm (w, fun _ => Classical.arbitrary _))
    have e (u) : g u = g' (split F T sub u).1 := hg _ _ fun c hc => by
      have m : c.1 ∈ T := Finset.mem_image_of_mem Subtype.val hc
      simp only [split, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, dif_pos m]
    rw [funext e, avg_fst (split F T sub) g', sum_map _ (fun u => (split F T sub u).1) g', PMF.map_comp]
    have u := hw T (Finset.card_image_le.trans hT)
    rw [show (ω.map ((fun u => (split F T sub u).1) ∘ fun k (z : F) => tab k z)) = _ from u]
    exact sum_unif g'
  | zero => simp [Range.avg]
  | add f g _ _ hf hg =>
    rw [show Range.avg (f + g) = Range.avg f + Range.avg g from avg_add f g, ← hf, ← hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by rw [Pi.add_apply, mul_add]
  | smul c f _ hf =>
    rw [show Range.avg (c • f) = c * Range.avg f from avg_smul c f, ← hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
end Quantum.Wise
