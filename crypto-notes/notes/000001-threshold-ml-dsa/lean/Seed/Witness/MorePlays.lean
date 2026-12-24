import Seed.Witness.Plays
/-! # Further runs, on any setup: plain votes, a test of a tail, and a session that is not sound -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup Uq
variable {F S U V P K Y α : Type} [Field F] {p : Setup F S U V P} {s : S} {v : V}
  {rule : p.State K → S → V → Bool → Prop} {real : Bool} {ω : p.Draws K Y} {D : p.Deal} {X : p.Fix K}

/-- Each party of the list votes on the row v. -/
def ballots (s : S) (v : V) : List F → p.Adversary K Y α → p.Adversary K Y α
  | [], k => k
  | j :: L, k => .ask (.vote s v j) fun _ => ballots s v L k
theorem ballots_runs : ∀ (L : List F) (σ : p.State K), σ.fix s ≠ none → σ.seedTests = ∅ → σ.tailTests = ∅ →
    (∀ j ∈ L, j ∈ p.committee s) → ∃ W : Finset (S × V × F), (∀ j, (s, v, j) ∈ W ↔ (s, v, j) ∈ σ.votes ∨ j ∈ L) ∧
      ∀ (k : p.Adversary K Y α) r, Runs (host rule real ω) k { σ with votes := W } r →
        Runs (host rule real ω) (ballots s v L k) σ r
  | [], σ, _, _, _, _ => ⟨σ.votes, by simp, fun _ _ h => h⟩
  | j :: L, σ, hX, h1, h2, hL => by
    have m : move σ (.vote s v j) = { σ with votes := insert (s, v, j) σ.votes } := by
      simp [move, hX, hL j (by simp)]
    obtain ⟨W, a, hr⟩ := ballots_runs L { σ with votes := insert (s, v, j) σ.votes } hX h1 h2
      fun i hi => hL i (by simp [hi])
    refine ⟨W, fun i => ?_, fun k r h => Runs.ask ?_⟩
    · rw [a]
      simp only [mem_insert, Prod.mk.injEq, true_and, List.mem_cons]
      tauto
    · dsimp only [host]
      rw [step_free (by rw [m]; exact h1) (by rw [m]; exact h2), m]
      exact hr k r h

/-- A test of a tail on a state with no earlier test and no shown tail: it is taken if the rule allows it. -/
theorem testTail_step {σ : p.State K} (hD : σ.deal s = some D) (h0 : σ.tails = ∅) (h1 : σ.seedTests = ∅)
    (h2 : σ.tailTests = ∅) : step σ rule (.testTail s v) =
      if rule { σ with tailTests := {(s, v)} } s v true then { σ with tailTests := {(s, v)} } else σ := by
  have m : move σ (.testTail s v) = { σ with tailTests := {(s, v)} } := by simp [move, hD, h0, h2]
  unfold step
  rw [m]
  simp [h1]

/-- Both records in a session with over f corrupt parties, which therefore does not count as sound. -/
theorem start_runs_unsound {σ : p.State K} (h0 : σ.deal s = none) (h0' : σ.fix s = none) (h1 : σ.seedTests = ∅)
    (h2 : σ.tailTests = ∅) (hD : DealOk σ s D) (hX : FixOk σ s X) (hc : ¬ #(corruptIn σ s) ≤ p.f s)
    {k : p.Adversary K Y α} {r} (h : Runs (host rule real ω) k { started s D X σ with sound := σ.sound } r) :
    Runs (host rule real ω) (start s D X k) σ r := by
  have m1 : move σ (.deal s D) = { σ with deal := Function.update σ.deal s D } := by simp [move, h0, hD]
  have s1 : step σ rule (.deal s D) = { σ with deal := Function.update σ.deal s D } := by
    rw [step_free (by rw [m1]; exact h1) (by rw [m1]; exact h2), m1]
  have m2 : move { σ with deal := Function.update σ.deal s D } (.fix s X) =
      { started s D X σ with sound := σ.sound } := by
    have a : FixOk { σ with deal := Function.update σ.deal s D } s X := hX
    have b : ¬ #(corruptIn { σ with deal := Function.update σ.deal s D } s) ≤ p.f s := hc
    simp only [move]
    rw [if_pos ⟨by simp, h0', a⟩, if_neg b]; rfl
  refine Runs.ask (Runs.ask ?_)
  dsimp only [host]
  rw [s1, step_free (by rw [m2]; exact h1) (by rw [m2]; exact h2), m2]
  exact h

/-- The run of peek leaves both records and the sound sessions as they were. -/
theorem peek_runs_early (hi : Set.InjOn (p.party s) (p.committee s)) : ∀ (L : List F) (g : F → F → p.Row)
    (σ : p.State K), σ.seedTests = ∅ → σ.tailTests = ∅ → σ.wiped s = ∅ → (∀ j ∈ L, j ∈ p.committee s) →
      ∃ (g' : F → F → p.Row) (σ' : p.State K), σ'.deal = σ.deal ∧ σ'.fix = σ.fix ∧ σ'.sound = σ.sound ∧
        σ'.seedTests = ∅ ∧ σ'.tailTests = ∅ ∧ (∀ a, a ∈ σ'.corrupt ↔ a ∈ σ.corrupt ∨ ∃ j ∈ L, p.party s j = a) ∧
        (∀ j, g' j = if j ∈ L then (fun i => if i ∈ p.committee s then honest ω s i j else 0) else g j) ∧
        ∀ (k : (F → F → p.Row) → p.Adversary K Y α) r, Runs (host rule real ω) (k g') σ' r →
          Runs (host rule real ω) (peek s L g k) σ r
  | [], g, σ, h1, h2, _, _ => ⟨g, σ, rfl, rfl, rfl, h1, h2, by simp, by simp, fun _ _ h => h⟩
  | j :: L, g, σ, h1, h2, h3, hL => by
    have hj := hL j (by simp)
    have he : j ∈ (move σ (.corrupt (p.party s j))).exposed s := by
      simp only [move, h3, sdiff_empty, mem_union, mem_filter]
      exact .inr ⟨hj, trivial⟩
    obtain ⟨g', σ', a1, a2, a3, a4, a5, a6, a7, a8⟩ := peek_runs_early hi L
      (Function.update g j fun i => if i ∈ p.committee s then honest ω s i j else 0)
      (move σ (.corrupt (p.party s j))) h1 h2 h3 fun i hi => hL i (by simp [hi])
    refine ⟨g', σ', a1, a2, a3, a4, a5, fun a => ?_, fun i => ?_, fun k r h => Runs.ask (Runs.ask ?_)⟩
    · rw [a6]
      simp only [move, mem_insert, List.mem_cons, exists_eq_or_imp]
      tauto
    · rw [a7]
      by_cases e : i = j
      · subst e; simp
      · simp [e]
    · dsimp only [host]
      rw [step_free (x := .corrupt (p.party s j)) h1 h2,
        step_free (σ := move σ (.corrupt (p.party s j))) (x := .inspect s j) h1 h2]
      have : (reply (move (move σ (.corrupt (p.party s j))) (.inspect s j)) real ω (.inspect s j)) =
          some (fun i => if i ∈ p.committee s then honest ω s i j else 0, ω.coef s j, ω.part s j) := if_pos he
      rw [this]
      exact a8 k r h
end Seed.Witness
