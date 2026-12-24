import MoulinMajority.Witness.Runs.Plan
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {σ α β : Type}

theorem pmf_bind_eq (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure_eq (a : α) : (pure a : PMF α) = PMF.pure a := rfl

def Sub (p q : StateT σ PMF α) : Prop := ∀ s, (p.run s).support ⊆ (q.run s).support

theorem Sub.refl (p : StateT σ PMF α) : Sub p p := fun _ => subset_rfl

theorem Sub.bind {p q : StateT σ PMF α} {f g : α → StateT σ PMF β} (h : Sub p q) (h' : ∀ a, Sub (f a) (g a)) :
    Sub (p >>= f) (q >>= g) := by
  intro s x hx
  simp only [StateT.run_bind, pmf_bind_eq, PMF.mem_support_bind_iff] at hx ⊢
  obtain ⟨a, ha, hx⟩ := hx
  exact ⟨a, h s ha, h' a.1 a.2 hx⟩

theorem Sub.map {p q : StateT σ PMF α} (f : α → β) (h : Sub p q) : Sub (f <$> p) (f <$> q) := by
  intro s x hx
  simp only [StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hx ⊢
  obtain ⟨a, ha, hx⟩ := hx
  exact ⟨a, h s ha, hx⟩

theorem Sub.pick {U : Above G} {p : PMF α} {x : α} (h : x ∈ p.support) : Sub (pure x : Laws U α) (U.pick p) := by
  intro s y hy
  simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hy
  subst hy
  simp only [Above.pick, StateT.run, PMF.mem_support_map_iff]
  exact ⟨x, h, rfl⟩

variable {ρ : Task G → Plan} {U : Above G}

theorem settle_pinned (μ : Mode G (Laws U)) (T : Table G) (δ : Row → ℕ → Pair) (w : World G) (c : ℕ) (a : PrepRun G)
    (p : PreCommit G (PrepResult G)) : w.settle (μ.pinned T δ) c a p = w.settle μ c a p := by
  cases p <;> rfl

theorem answer_sub (stop : Bool) (aim : Aim G) (k : ℕ) (T : Table G) (δ : Row → ℕ → Pair)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (x : Move G) (w : World G) :
    Sub (answer ρ ((mode' ρ U stop aim k).pinned T δ) x w) (answer ρ (mode' ρ U stop aim k) x w) := by
  cases x with
  | start j t =>
    simp only [answer, settle_pinned]
    exact Sub.refl _
  | reply c r p =>
    simp only [answer, settle_pinned]
    rcases hc : w.runs[c]? with _ | a
    · exact Sub.refl _
    dsimp only
    rcases ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact Sub.refl _
    dsimp only
    split
    · rename_i q hq
      have tail (w₁ : World G) (b : PrepRun G) (f : (ℕ → Pair) → Laws U (Response G × World G)) :
          Sub (if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then
              ((mode' ρ U stop aim k).pinned T δ).dither w₁ b >>= f else pure a.own.2 >>= f)
            (if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then
              (mode' ρ U stop aim k).dither w₁ b >>= f else pure a.own.2 >>= f) := by
        split
        · exact Sub.bind (Sub.pick (hδ _)) fun _ => Sub.refl _
        · exact Sub.refl _
      rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact Sub.bind (Sub.refl _) fun w₁ => tail w₁ _ _
      · dsimp only
        split
        · exact Sub.bind (Sub.refl _) fun w₁ => tail w₁ _ _
        · exact Sub.bind (Sub.map _ (Sub.pick (PMF.mem_support_uniformOfFintype _)))
            fun w₁ => tail w₁ _ _
    · exact Sub.refl _
  | abort c => exact Sub.refl _
  | look => exact Sub.refl _
  | online x => exact Sub.refl _

theorem pins : Pins := by
  intro G ρ U stop aim k T δ x z hδ y hy
  simp only [step, PMF.mem_support_map_iff] at hy ⊢
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨a, answer_sub stop aim k T δ hδ x z.1 z.2 ha, rfl⟩
end MoulinMajority.Witness
