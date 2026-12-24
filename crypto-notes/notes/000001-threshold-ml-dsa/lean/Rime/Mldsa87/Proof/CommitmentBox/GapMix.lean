import Rime.Mldsa87.Proof.CommitmentBox.GapLaw
import Rime.Proof.Lemmas.Hybrids.GBase
open Rime.Lemmas.Binding Rime.Lemmas.Hybrids
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_bind Ex_map Ex_add Ex_mono_support Ex_le_const Ex_pure)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (A : Mat) (B : Caller ρ n) (M : ℕ)

def value (c : Cast ρ n) : ℝ≥0∞ := Lemmas.Binding.Ex (unif (Fin n → Dig → Pack ρ Cn M)) fun f =>
  ((tapedLaw A B (tapes O A c f)).map fun r => c.flip != (r.1 && decide (c.fin (notes O A c f r.2)))) true
theorem Ex_congr_support {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, p a ≠ 0 → f a = g a) : Lemmas.Binding.Ex p f = Lemmas.Binding.Ex p g :=
  le_antisymm (Ex_mono_support p fun a ha => (h a ha).le) (Ex_mono_support p fun a ha => (h a ha).ge)
theorem Ex_one_sub {α : Type} (p : PMF α) {G : α → ℝ≥0∞} (h : ∀ a, G a ≤ 1) : Lemmas.Binding.Ex p (fun a => 1 - G a) = 1 - Lemmas.Binding.Ex p G := by
  have e : Lemmas.Binding.Ex p (fun a => 1 - G a) + Lemmas.Binding.Ex p G = 1 := by
    rw [← Ex_add]
    simp only [tsub_add_cancel_of_le (h _)]
    exact (Ex_const p 1)
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le_const p h)) e
theorem bool_true_sub (p : PMF Bool) : p false = 1 - p true := by
  have : p false + p true = 1 := by rw [← tsum_bool, PMF.tsum_coe]
  exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) this
theorem map_not_true {α : Type} (L : PMF α) (g : α → Bool) : (L.map (not ∘ g)) true = (L.map g) false := by
  rw [← PMF.map_comp, PMF.map_apply, tsum_bool]; simp
theorem value_flip (c : Cast ρ n) : value O A B M { c with flip := true } = 1 - value O A B M { c with flip := false } := by
  unfold value
  rw [← Ex_one_sub _ fun f => PMF.coe_le_one _ _]
  refine congrArg _ (funext fun f => ?_)
  simp only [Bool.true_bne, Bool.false_bne]
  rw [← bool_true_sub]
  change (PMF.map (not ∘ fun r : Bool × (Fin n → Option Dig) => r.1 && decide (c.fin (notes O A { c with flip := false } f r.2)))
    (tapedLaw A B (tapes O A { c with flip := false } f))) true = _
  exact map_not_true _ _
theorem value_self (c : Cast ρ n) (h : c.flip = false) : value O A B M { c with flip := false } = value O A B M c := by
  cases c; cases h; rfl
theorem value_le (c : Cast ρ n) : value O A B M c ≤ 1 := Ex_le_const _ fun _ => PMF.coe_le_one _ _
theorem tsum_opt {β : Type} (f : Option β → ℝ≥0∞) : ∑' o, f o = f none + ∑' y, f (some y) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} β).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]
  simp
end Rime.Mldsa87.Tokens.Gapping
namespace Rime.Mldsa87.Tokens
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Tokens.Gapping
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_bind Ex_map)
theorem mixes (_ : Given) : Mixes := by
  intro ρ n Cn _ _ O w B _ _ ι I x M cast A y hflip hx
  have hv (pre : Mat → Vec 8 Fq → PMF (Cast ρ n)) :
      ENNReal.ofReal (odds ((solver O M pre).run B (A, y))) = Lemmas.Binding.Ex (pre A y) (value O A B M) := solver_odds O A pre B y
  simp only [Lemmas.OneRound.Lat.joined, hv]
  have S0 : 0 < ∑ j ∈ I, |x j| := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => abs_nonneg _) (Ne.symm hx)
  set wts : Option ι → ℝ≥0∞ := fun o => o.elim 0 fun i => if i ∈ I then ENNReal.ofReal |x i| else 0 with hwts
  set T : ℝ≥0∞ := ∑' o, wts o with hT
  have eT : T = ENNReal.ofReal (∑ j ∈ I, |x j|) := by
    rw [hT, tsum_opt, ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    rw [show wts none = 0 from rfl, zero_add, tsum_eq_sum (s := I) fun i hi => by simp [hwts, hi]]
    exact Finset.sum_congr rfl fun i hi => by simp [hwts, hi]
  have T0 : T ≠ 0 := by rw [eT]; exact (ENNReal.ofReal_pos.2 S0).ne'
  have T1 : T ≠ ⊤ := by rw [eT]; exact ENNReal.ofReal_ne_top
  have hw : ∀ o, wP wts o = wts o * T⁻¹ := fun o => wP_apply T0 T1 o
  rw [mixed, show (wP fun o : Option ι => o.elim 0 fun i => if i ∈ I then ENNReal.ofReal |x i| else 0) =
    wP wts from rfl, Ex_bind]
  unfold Lemmas.Binding.Ex
  rw [tsum_opt, hw, show wts none = 0 from rfl, zero_mul, zero_mul, zero_add]
  simp only [hw]
  rw [tsum_eq_sum (s := I) fun i hi => by simp [hwts, hi]]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show wts (some i) = ENNReal.ofReal |x i| from if_pos hi]
  rw [ENNReal.ofReal_div_of_pos S0, ← eT, div_eq_mul_inv]
  refine congrArg _ ?_
  show Lemmas.Binding.Ex (PMF.map (fun c => { c with flip := decide (x i < 0) }) (cast i A y)) (value O A B M) =
    if 0 ≤ x i then Lemmas.Binding.Ex (cast i A y) (value O A B M) else 1 - Lemmas.Binding.Ex (cast i A y) (value O A B M)
  rw [Ex_map]
  by_cases h : 0 ≤ x i
  · rw [if_pos h]
    refine Ex_congr_support _ fun c hc => ?_
    rw [show decide (x i < 0) = false from decide_eq_false (not_lt.2 h)]
    exact value_self O A B M c (hflip i A y c hc)
  · rw [if_neg h, ← Ex_one_sub _ fun c => value_le O A B M c]
    refine Ex_congr_support _ fun c hc => ?_
    rw [show decide (x i < 0) = true from decide_eq_true (not_le.1 h), value_flip, value_self O A B M c (hflip i A y c hc)]
end Rime.Mldsa87.Tokens
