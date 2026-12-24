import Refine.SeedEngine.Proof.Program
import Refine.SeedEngine.Proof.Program.Further
/-! # No two places of a caller have one reply -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build Classical
open seed_engine.program (Plan Program Public Step)

def repliesOf (s : Step) : List Public := s.public.toList ++ s.voids.toList
/-- A call adds one place at most, with new replies. -/
theorem adds_place {c : Program} {x : Call} (m : May c x) : (x.next c).plan.steps.val = c.plan.steps.val ∨ ∃ s,
    (x.next c).plan.steps.val = c.plan.steps.val ++ [s] ∧
      ∀ u ∈ repliesOf s, c.plan.publics.val.length ≤ u.val ∧ u.val < (x.next c).plan.publics.val.length := by
  obtain ⟨n, hs, -⟩ := m.sound
  have one {c' : Program} {s : Step} {y} (e : c'.plan.publics = snoc c.plan.publics y) (a : s.public = some (word c.plan.publics.val.length))
      (b : s.voids = none) : ∀ u ∈ repliesOf s, c.plan.publics.val.length ≤ u.val ∧ u.val < c'.plan.publics.val.length := by
    simp [repliesOf, a, b, e, hs.snoc_publics, hs.word_publics]
  cases x with
  | input j r k t => exact .inr ⟨_, hs.snoc_steps _, one rfl rfl rfl⟩
  | keep f U t => exact .inr ⟨_, hs.snoc_steps _, one rfl rfl rfl⟩
  | «open» f U t => exact .inr ⟨_, hs.snoc_steps _, one rfl rfl rfl⟩
  | sum U k t => exact .inr ⟨_, hs.snoc_steps _, one rfl rfl rfl⟩
  | note j k t => exact .inr ⟨_, hs.snoc_steps _, one rfl rfl rfl⟩
  | loose r k v U t => obtain ⟨_, -, -, a, -⟩ := loose_effect m; exact .inr ⟨_, a.2, by simp [repliesOf, bare]⟩
  | cut U k y t =>
    obtain ⟨_, -, a, b, d, -⟩ := cut_effect m
    refine .inr ⟨_, d.2, fun u hu => ?_⟩
    simp only [repliesOf, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    exacts [⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩]
  | _ =>
    first
    | exact .inl (congrArg (·.val) m.steps)
    | obtain ⟨-, a, -, b, -⟩ := keepUnder_effect m
      exact .inr ⟨_, b.2, by simpa [repliesOf, sends, bare] using ⟨a.1, a.2.1⟩⟩
theorem built_distinct {c : Program} {n} (h : Built c n) : (∀ s ∈ c.plan.steps.val, ∀ u ∈ repliesOf s, u.val < c.plan.publics.val.length) ∧
    c.plan.steps.val.Pairwise fun s t => ∀ u ∈ repliesOf s, ∀ v ∈ repliesOf t, u.val < v.val := by
  induction h with
  | new => simp [Build.new]
  | pack _ _ ih => exact ih
  | @call c n m x b hx h1 h2 ih =>
    have may : May c x := ⟨n, b, hx, by omega⟩
    have le := may.extends.lists.2.1.length_le
    rcases adds_place may with e | ⟨s, e, hs⟩ <;> rw [e]
    · exact ⟨fun s a u b => (ih.1 s a u b).trans_le le, ih.2⟩
    · refine ⟨fun t a u b => (List.mem_append.1 a).elim (fun a => (ih.1 t a u b).trans_le le) fun a => (hs u (List.mem_singleton.1 a ▸ b)).2, ?_⟩
      exact List.pairwise_append.2 ⟨ih.2, by simp, fun t a _ b u d v f => (ih.1 t a u d).trans_le (hs v (List.mem_singleton.1 b ▸ f)).1⟩
/-- No other place of the plan has the reply of a caller's place. -/
theorem reply_alone {c : Program} {n P} (h : Built c n) (k : Keeps c P) {x : ℕ} (hx : x < c.plan.steps.val.length) {u} (hu : u ∈ repliesOf (step P x))
    {q : ℕ} (hq : q < P.steps.val.length) (ne : q ≠ x) : u ∉ repliesOf (step P q) := by
  obtain ⟨a, b⟩ := built_distinct h
  obtain ⟨t, e⟩ := k.lists.2.1
  have old : ∀ i (hi : i < c.plan.steps.val.length), step P i = c.plan.steps.val[i] := fun i hi => by simp [step, ← e, List.getElem?_append_left hi, hi]
  rw [old x hx] at hu
  intro hv
  by_cases l : q < c.plan.steps.val.length
  · rw [old q l] at hv
    rcases Nat.lt_or_gt_of_ne ne with g | g
    · exact lt_irrefl _ (List.pairwise_iff_getElem.1 b q x l hx g u hv u hu)
    · exact lt_irrefl _ (List.pairwise_iff_getElem.1 b x q hx l g u hu u hv)
  · have m : step P q ∈ P.steps.val.drop c.plan.steps.val.length := by
      rw [show step P q = P.steps.val[q] by simp [step, hq]]
      exact List.mem_iff_getElem.2 ⟨q - c.plan.steps.val.length, by simp; omega, by simp; congr 1; omega⟩
    exact absurd ((k.later _ m).2 u hv) (Nat.not_le.2 (a _ (List.getElem_mem hx) u hu))

end Refine.Serac.Proof.Joined
