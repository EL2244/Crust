import Common.Hops.Proof.Eval
import Rime.Proof.Figures.Spec
import Rime.Witness.Live.SignBase
open Rime.Constants
noncomputable section
namespace Rime.Strict.Wit
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
variable {α β γ : Type}
theorem exists_out [Fintype α] [Nonempty α] (s : Set α) (h : (unif α).toOuterMeasure s < 1) : ∃ x, x ∉ s := by
  by_contra k
  have : s = Set.univ := Set.eq_univ_of_forall fun x => by_contra fun n => k ⟨x, n⟩
  rw [this, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at h
  exact lt_irrefl _ h
theorem avoid {p : PMF α} {f : α → Option β} {c d : ℝ≥0∞} (hn : p.toOuterMeasure {x | f x = none} ≤ c)
    (h : ∀ b, p.toOuterMeasure {x | f x = some b} ≤ d) (l : List β) :
    p.toOuterMeasure {x | ∀ b ∈ f x, b ∈ l} ≤ c + l.length * d := by
  induction l with
  | nil => simpa [Option.eq_none_iff_forall_ne_some] using hn
  | cons b l ih =>
    refine (MeasureTheory.measure_mono (t := {x | ∀ b ∈ f x, b ∈ l} ∪ {x | f x = some b}) fun x hx => ?_).trans
      ((MeasureTheory.measure_union_le _ _).trans ((add_le_add ih (h b)).trans_eq (by push_cast [List.length_cons]; ring)))
    by_cases e : f x = some b
    · exact .inr e
    · exact .inl fun y hy => (List.mem_cons.1 (hx y hy)).resolve_left fun z => e (z ▸ hy)
theorem small : ENNReal.ofReal void + (256 : ℕ) * ENNReal.ofReal (1 / 2 ^ 1500) < 1 := by
  have a : (1 / 2 ^ 1500 : ℝ) ≤ 1 / 2 ^ 10 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have b : void ≤ 1 / 2 := by unfold void; norm_num
  have c : (0 : ℝ) ≤ 1 / 2 ^ 1500 := by positivity
  generalize (1 / 2 ^ 1500 : ℝ) = z at a c
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by unfold void; positivity) (by positivity),
    ENNReal.ofReal_lt_one]
  push_cast; linarith
theorem mem_draw [Fintype α] [Nonempty α] (f : α → β) (x : α) : f x ∈ ((unif α).bind fun x => .pure (f x)).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨x, PMF.mem_support_uniformOfFintype x, (PMF.mem_support_pure_iff _ _).2 rfl⟩
theorem all_draw [Fintype α] [Nonempty α] {f : α → β} {P : β → Prop} (h : ∀ x, P (f x)) :
    ∀ r ∈ ((unif α).bind fun x => .pure (f x)).support, P r := fun r hr => by
  obtain ⟨x, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact (PMF.mem_support_pure_iff _ _).1 e ▸ h x
theorem all_pure {a : α} {P : α → Prop} (h : P a) : ∀ r ∈ (PMF.pure a).support, P r := fun _ e => (PMF.mem_support_pure_iff _ _).1 e ▸ h
def all (n : ℕ) (b : Fin 256) : B n := fun _ => b
theorem all_inj {n : ℕ} {b b' : Fin 256} : all (n + 1) b = all (n + 1) b' ↔ b = b' := ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩
theorem all_zero {n : ℕ} {b : Fin 256} : all (n + 1) b = 0 ↔ b = 0 := all_inj (b' := 0)
theorem ofNat_inj {n : ℕ} (h : n ≤ 256) : Injective fun k : Fin n => Fin.ofNat 256 k := fun j k e => Fin.ext (by
  have := congrArg Fin.val e; have := j.2; have := k.2; simp only [Fin.val_ofNat] at *; omega)
theorem wrap_one {t : ℕ} (ht : 1 ≤ t) : (fun _ => 1 : Wrap t) ≠ 0 := fun h => by
  have b : 1 < 2 ^ bits t := Nat.one_lt_two_pow (by unfold bits; rw [Ne, Nat.size_eq_zero]; omega)
  have : Fact (1 < 2 ^ bits t) := ⟨b⟩
  exact one_ne_zero (congrFun h ⟨0, by norm_num⟩)
theorem some_of {p : PMF α} {P : α → Prop} (h : ∀ r ∈ p.support, P r) : ∃ r ∈ p.support, P r :=
  let ⟨r, hr⟩ := p.support_nonempty; ⟨r, hr, h r hr⟩
end Rime.Strict.Wit
