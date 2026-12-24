import Glaze.Lasting.Copies.Coins.Statement

/-! # A program that reads a table at new cells sees independent draws -/

noncomputable section

namespace Glaze.Lasting.Copies.Coins

open MeasureTheory
open scoped Classical

/-- A program that reads cells of a table. -/
inductive Reads (ι X α : Type) | ret (a : α) | read (i : ι) (f : X → Reads ι X α)

variable {ι κ X α β : Type}

/-- The result on a table. -/
def Reads.eval (T : ι → X) : Reads ι X α → α
  | .ret a => a
  | .read i f => (f (T i)).eval T

/-- One program after another. -/
def Reads.bind : Reads ι X α → (α → Reads ι X β) → Reads ι X β
  | .ret a, g => g a
  | .read i f, g => .read i fun x => (f x).bind g

theorem Reads.eval_bind (T : ι → X) (t : Reads ι X α) (g : α → Reads ι X β) : (t.bind g).eval T = (g (t.eval T)).eval T := by
  induction t with
  | ret a => rfl
  | read i f ih => exact ih _

/-- Each read falls on a new key, and `P` holds at the end. -/
def Reads.New (k : ι → κ) : Reads ι X α → Finset κ → (α → Finset κ → Prop) → Prop
  | .ret a, s, P => P a s
  | .read i f, s, P => k i ∉ s ∧ ∀ x, (f x).New k (insert (k i) s) P

theorem Reads.New.bind {k : ι → κ} {t : Reads ι X α} {g : α → Reads ι X β} {P : α → Finset κ → Prop} {Q : β → Finset κ → Prop}
    (hg : ∀ a s, P a s → (g a).New k s Q) : ∀ {s}, t.New k s P → (t.bind g).New k s Q := by
  induction t with
  | ret a => exact fun h => hg a _ h
  | read i f ih => exact fun h => ⟨h.1, fun x => ih x (h.2 x)⟩

variable [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- The chance of an event if each read is a new draw. -/
def Reads.law (E : α → Prop) : Reads ι X α → ENNReal
  | .ret a => if E a then 1 else 0
  | .read _ f => ∑ x, ν {x} * (f x).law E

omit ν in
theorem Reads.measurable (k : ι → κ) (E : α → Prop) (t : Reads ι X α) : MeasurableSet {T : κ → X | E (t.eval (T ∘ k))} := by
  induction t with
  | ret a => exact MeasurableSet.const (E a)
  | read i f ih =>
    have : {T : κ → X | E ((Reads.read i f).eval (T ∘ k))} = ⋃ x, (fun T : κ → X => T (k i)) ⁻¹' {x} ∩ {T | E ((f x).eval (T ∘ k))} := by
      ext T
      simp [Reads.eval]
    rw [this]
    exact .iUnion fun x => (measurable_pi_apply (k i) (.singleton x)).inter (ih x)

theorem Reads.measure_inter (k : ι → κ) (E : α → Prop) {P : α → Finset κ → Prop} (t : Reads ι X α) :
    ∀ (s : Finset κ) (val : κ → X), t.New k s P →
      Measure.infinitePi (fun _ : κ => ν) ({T | E (t.eval (T ∘ k))} ∩ Set.pi s fun j => {val j}) =
        t.law ν E * Measure.infinitePi (fun _ : κ => ν) (Set.pi s fun j => {val j}) := by
  induction t with
  | ret a =>
    intro s val _
    by_cases h : E a <;> simp [Reads.eval, Reads.law, h]
  | read i f ih =>
    intro s val h
    have box : ∀ x, (Set.pi (insert (k i) s : Finset κ) fun j => ({Function.update val (k i) x j} : Set X)) =
        (fun T : κ → X => T (k i)) ⁻¹' {x} ∩ Set.pi s fun j => {val j} := fun x => by
      ext T
      simp only [Finset.coe_insert, Set.mem_pi, Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff, forall_eq_or_imp,
        Function.update_self, Set.mem_inter_iff, Set.mem_preimage]
      exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [Function.update_of_ne fun e : j = k i => h.1 (e ▸ hj)]
    have split : {T : κ → X | E ((Reads.read i f).eval (T ∘ k))} ∩ Set.pi s (fun j => {val j}) =
        ⋃ x, {T | E ((f x).eval (T ∘ k))} ∩ Set.pi (insert (k i) s : Finset κ) fun j => {Function.update val (k i) x j} := by
      ext T
      simp only [box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Reads.eval,
        Function.comp]
      exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨x, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩⟩
    have mass : ∀ x, Measure.infinitePi (fun _ : κ => ν) (Set.pi (insert (k i) s : Finset κ) fun j => {Function.update val (k i) x j}) =
        ν {x} * Measure.infinitePi (fun _ : κ => ν) (Set.pi s fun j => {val j}) := fun x => by
      rw [Measure.infinitePi_pi _ fun _ _ => .singleton _, Measure.infinitePi_pi _ fun _ _ => .singleton _, Finset.prod_insert h.1,
        Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne fun e : j = k i => h.1 (e ▸ hj)])
    rw [split, measure_iUnion, tsum_fintype, Reads.law, Finset.sum_mul]
    · exact Finset.sum_congr rfl fun x _ => by rw [ih x _ _ (h.2 x), mass, mul_left_comm, mul_assoc]
    · intro x y hxy
      refine Set.disjoint_left.2 fun T h1 h2 => hxy ?_
      simp only [box] at h1 h2
      exact h1.2.1.symm.trans h2.2.1
    · exact fun x => ((f x).measurable k E).inter (.pi (Finset.countable_toSet _) fun _ _ => .singleton _)

theorem Reads.chance_eq (k : ι → κ) (E : α → Prop) {P : α → Finset κ → Prop} (t : Reads ι X α) (h : t.New k ∅ P) :
    chance ν (fun T : κ → X => E (t.eval (T ∘ k))) = t.law ν E := by
  obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  simpa [chance] using t.measure_inter ν k E ∅ (fun _ => x) h

end Glaze.Lasting.Copies.Coins

end
