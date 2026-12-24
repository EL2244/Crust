import Graupel.Keygen.Program.Proof.Account
import Graupel.Keygen.Program.Proof.Fibres
import Graupel.Keygen.Program.Proof.Laws
import Common.Tools.Given
import Moulin.Proof.Engine.RedrawDefs
/-! # Lemma 1 -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole
open Moulin.Engine (Setup Account Results Form prior share)
open scoped ENNReal

/-- If a value has one law given each value of an independent second draw, it has this law given the test on both. -/
theorem given_mix {A B C : Type} {p : PMF A} {q : PMF B} {r : PMF (A × B)} {S : A × B → Prop} {f : A → C} {μ : PMF C}
    (hr : ∀ φ, mean r φ = mean p fun a => mean q fun b => φ (a, b)) (some : ∃ z, S z ∧ z ∈ r.support)
    (h : ∀ b, (∃ a, S (a, b)) → (given p fun a => S (a, b)).map f = μ) : (given r S).map (fun z => f z.1) = μ := by
  have key (φ : C → ℝ≥0∞) : r.toOuterMeasure {z | S z} * mean (given r S) (fun z => φ (f z.1)) =
      mean q (fun b => p.toOuterMeasure {a | S (a, b)}) * mean μ φ := by
    rw [mul_mean_given, hr, mean_comm, mul_comm, ← mean_mul]
    refine mean_congr _ fun b _ => ?_
    rw [← mul_mean_given p (fun a => S (a, b)) fun a => φ (f a), mul_comm]
    by_cases e : ∃ a, S (a, b)
    · rw [← h b e, mean_map]
    · rw [show {a | S (a, b)} = ∅ from Set.eq_empty_of_forall_notMem fun a s => e ⟨a, s⟩]; simp
  have one := key fun _ => 1
  simp only [mean_const, mul_one] at one
  refine ext_mean fun φ => ?_
  rw [mean_map, ← ENNReal.mul_right_inj (event_ne_zero_iff (E := {z | S z}).2 some) (event_ne_top _ _), key, ← one]
theorem map_congr_support {A B : Type} {p : PMF A} {f g : A → B} (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  ext_mean fun φ => by rw [mean_map, mean_map]; exact mean_congr _ fun a ha => by rw [h a ha]

/-- The rows depend additively on the outputs. -/
def heldHom : (Out → Fp) →+ Held := .mk' held fun _ _ =>
  Prod.ext rfl (Prod.ext (Prod.ext (map_add coords.symm _ _) (funext fun _ => map_add coords.symm _ _))
    (Prod.ext rfl (funext fun _ => funext fun _ => Prod.ext (map_add coords.symm _ _) (funext fun _ => map_add coords.symm _ _))))
theorem held_sub (x y) : held (x - y) = held x - held y := heldHom.map_sub x y
theorem held_sum {ι : Type} (s : Finset ι) (x : ι → Out → Fp) : held (∑ i ∈ s, x i) = ∑ i ∈ s, held (x i) := map_sum heldHom x s
theorem held_nil : held (unlisted []) = 0 := (congrArg held (funext fun _ => List.getD_nil)).trans heldHom.map_zero
theorem unlisted_map {S : Type} (f : Out → S) (g : S → Fp) : unlisted ((listed f).map g) = fun o => g (f o) := funext fun o => by
  rw [unlisted, listed, List.map_ofFn, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact Fin.is_lt _), List.getElem_ofFn]
  simp
theorem on_sub (f : Form) (x y) : f.on (x - y) = f.on x - f.on y := by simp only [Form.on, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem on_add (f : Form) (x y) : f.on (x + y) = f.on x + f.on y := by simp only [Form.on, Pi.add_apply, mul_add, sum_add_distrib]
theorem on_sum {ι : Type} (f : Form) (s : Finset ι) (x : ι → Moulin.Engine.Var → Fp) : f.on (∑ i ∈ s, x i) = ∑ i ∈ s, f.on (x i) := by
  simp only [Form.on, Finset.sum_apply, mul_sum]; exact sum_comm
variable {G : Setup} {a : Account G}
theorem share_eq (j u) (f : Form) : share a.t.old j (a.name u f) =
    f.on (if some j = some a.h then a.L.exact u.1 - ∑ o with o ≠ some a.h, a.σ o else a.σ (some j)) +
      if ∀ k ∈ a.t.old, j ≤ k then f.2 else 0 := by
  have e (x : Moulin.Engine.Sh G) : share a.t.old j x = x.1 (some j) + if ∀ k ∈ a.t.old, j ≤ k then x.2 else 0 := by
    rw [share, LinearMap.add_apply]; split_ifs <;> rfl
  rw [e]
  simp only [Account.name]
/-- The share of the first honest party is the value less all other named shares. -/
theorem share_lead (hh : a.h ∈ a.t.old) (zero : ∀ j ∉ a.t.old, a.σ (some j) = 0) (u) (f : Form) :
    share a.t.old a.h (a.name u f) = f.on (a.L.exact u.1) + f.2 - f.on (a.σ none) -
      ∑ i ∈ a.t.old.erase a.h, (f.on (a.σ (some i)) + if ∀ k ∈ a.t.old, i ≤ k then f.2 else 0) := by
  have s : ∑ o with o ≠ some a.h, a.σ o = a.σ none + ∑ i ∈ a.t.old.erase a.h, a.σ (some i) := by
    rw [sum_filter, Fintype.sum_option, if_pos (by simp), ← sum_filter]
    refine congrArg _ (sum_subset (fun i hi => by simpa using ne_of_mem_erase hi) fun i hi n => zero i fun m => n ?_).symm
    exact mem_erase.2 ⟨by simpa using hi, m⟩
  have c : ∑ i ∈ a.t.old, (if ∀ k ∈ a.t.old, i ≤ k then f.2 else 0) = f.2 := by
    rw [sum_eq_single_of_mem (a.t.old.min' ⟨_, hh⟩) (min'_mem ..) fun i hi ne => if_neg fun l =>
      ne (le_antisymm (l _ (min'_mem ..)) (min'_le _ _ hi)), if_pos fun k hk => min'_le _ _ hk]
  rw [← add_sum_erase _ _ hh] at c
  rw [share_eq, if_pos rfl, s, on_sub, on_add, on_sum, sum_add_distrib]
  linear_combination c
theorem share_other {j} (ne : j ≠ a.h) (u) (f : Form) :
    share a.t.old j (a.name u f) = f.on (a.σ (some j)) + if ∀ k ∈ a.t.old, j ≤ k then f.2 else 0 := by
  rw [share_eq, if_neg (by simpa using ne)]

theorem gives : Gives := fun G coins a u out hc => by
  obtain ⟨V, T, rfl, J, hJ, hA⟩ := account hc
  obtain ⟨hL, ⟨-, -, -, hh, zero, -⟩, -, -, self, -⟩ := hc
  have some : ∃ z, a.Agrees u z ∧ z ∈ prior.support := ⟨u, self, Moulin.Engine.Redraw.mem_support_prior u⟩
  have law : (given prior (a.Agrees u)).map (fun z => picks V (places z.1)) = unif Picks := by
    refine given_mix (p := unif Cells) (q := prior.map (·.2)) (f := fun x => picks V (places x)) (fun φ => ?_) some fun w e => ?_
    · simp only [prior, mean_bind', mean_pure', mean_map, mean_const]
    · simp only [hA] at e ⊢
      exact fibres T (fun x => J (x, w)) (fun x y => hJ x y w) e
  rw [← laws, ← law, PMF.map_comp, PMF.map_comp]
  refine map_congr_support fun z hz => funext fun j => ?_
  have t := ((hA z).1 (given_passes (event_ne_zero_iff.2 some) hz)).1
  have out (o : Results) : (MoulinUnaided.Engine.honestPart (a.entry z o)).shares j =
      if j ∈ a.t.old \ G.C then o.held.map fun f => share a.t.old j (a.name z f) else [] := rfl
  simp only [out, Function.comp_apply, named, unlisted_map, Option.mem_def, reduceCtorEq,
    false_and, exists_false, if_false, add_zero, Option.some.injEq, exists_eq_left']
  by_cases m : j ∈ a.t.old \ G.C
  swap
  · rw [if_neg m, if_neg m, held_nil]
  rw [if_pos m, if_pos m, unlisted_map]
  by_cases e : j = a.h
  · subst e
    rw [if_pos rfl, ← t.whole T, ← held_sum, ← held_sub, ← held_sub]
    refine congrArg _ (funext fun o => ?_)
    rw [share_lead (mem_sdiff.1 hh).1 fun j hj => (zero j hj).1, hL, Function.comp_apply, form_on _ (kept_mem o)]
    simp only [Pi.sub_apply, Finset.sum_apply]
  · simp only [if_neg e, share_other e, Function.comp_apply]
end Graupel.Keygen.Program
