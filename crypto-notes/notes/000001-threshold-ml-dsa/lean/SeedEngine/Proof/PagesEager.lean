import Common.Tools.OracleTable
import Common.Tools.Same
/-! Tables of a random oracle on finitely many points, drawn at the start, and values drawn before the strings that give them. -/
noncomputable section
namespace SeedEngine.Proof.Pages
open Common Finset Function Classical
open scoped ENNReal
variable {Z J α : Type} {V : Z → Type} {Y U : J → Type}

/-- Answers the second family by the function `g`. -/
def answered (g : (j : J) → Y j) : (c : Z ⊕ J) → Prog Z V (Two V Y c)
  | .inl z => call z
  | .inr j => pure (g j)

theorem redraw' [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [Fintype ((j : J) → U j)] (c : J) (g : ((j : J) → U j) → ℝ≥0∞) :
    mean (unif ((j : J) → U j)) g = mean (unif (U c)) fun v => mean (unif ((j : J) → U j)) fun t => g (update t c v) := by
  let e : Equiv.Perm (U c × ((j : J) → U j)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

theorem eager [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [Fintype ((j : J) → U j)] {ν : (z : Z) → PMF (V z)}
    {μ : (c : Z ⊕ J) → PMF (Two V Y c)} (f : (j : J) → U j → Y j) (hl : ∀ z, μ (.inl z) = ν z)
    (hr : ∀ j, μ (.inr j) = (unif (U j)).map (f j)) (D : Prog (Z ⊕ J) (Two V Y) α) (T : Tab (Two V Y)) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro μ) D T) (fun r => φ r.1) = mean (unif ((j : J) → U j)) fun g =>
      mean (lawWith (ro ν) (D.via (answered fun j => (T (.inr j)).getD (f j (g j)))) fun z => T (.inl z)) fun r => φ r.1 := by
  induction D using Prog.induction_do generalizing T with
  | hp a => simp only [via_pure, mean_lawWith_pure, mean_const]
  | hs β l k ih =>
    simp only [via_bind, via_sample, mean_lawWith_sample_seq, ih]
    exact mean_comm _ _ _
  | hc x k ih =>
    rcases x with z | j
    · simp only [via_bind, via_call, answered, mean_lawWith_call_seq, ih]
      rw [mean_comm (unif _)]
      cases e : T (.inl z) with
      | some v => rw [ro_some μ e, ro_some ν (T := fun z => T (.inl z)) e, mean_pure, mean_pure]
      | none =>
        rw [ro_none μ e, ro_none ν (T := fun z => T (.inl z)) e, mean_map, mean_map, hl]
        refine mean_congr _ fun v _ => mean_congr _ fun g _ => ?_
        congr 2
        · congr 2
          funext j
          simp
        · funext z'
          by_cases c : z' = z
          · subst c; simp
          · simp [c]
    · simp only [via_bind, via_call, answered, pure_bind, mean_lawWith_call_seq, ih]
      cases e : T (.inr j) with
      | some v => rw [ro_some μ e, mean_pure]; rfl
      | none =>
        rw [ro_none μ e, mean_map, hr, mean_map, redraw' j]
        refine mean_congr _ fun v _ => mean_congr _ fun g _ => ?_
        simp only [Option.getD_none, update_self]
        congr 2
        · congr 2
          funext j'
          by_cases c : j' = j
          · subst c; simp [e]
          · simp [c]
        · funext z
          simp

variable {I W E : Type} (read : W → E)

/-- A string for each value that some string gives. -/
abbrev Section := {u : E → W // ∀ w, read (u (read w)) = read w}

instance [Nonempty W] : Nonempty (Section read) :=
  ⟨⟨fun e => if h : ∃ w, read w = e then h.choose else Classical.arbitrary _, fun w => by
    have h : ∃ w', read w' = read w := ⟨w, rfl⟩
    simp only [dif_pos h, h.choose_spec]⟩⟩

/-- A uniform string behind the value of a uniform string is uniform. -/
theorem mean_sections [Nonempty W] [Fintype (I → W)] [Fintype (I → Section read)] (F : (I → W) → ℝ≥0∞) :
    mean (unif (I → Section read)) (fun r => mean (unif (I → W)) fun g => F fun i => (r i).1 (read (g i))) =
      mean (unif (I → W)) F := by
  let swap (z : (I → Section read) × (I → W)) : (I → Section read) × (I → W) :=
    (fun i => ⟨update (z.1 i).1 (read (z.2 i)) (z.2 i), fun w => by
      by_cases c : read w = read (z.2 i)
      · rw [c, update_self]
      · rw [update_of_ne c, (z.1 i).2]⟩, fun i => (z.1 i).1 (read (z.2 i)))
  have inv : Involutive swap := fun z => by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => ?_) <;> simp [swap, (z.1 i).2]
  have h := mean_unif_equiv inv.toPerm fun z => F z.2
  simpa only [mean_unif_prod, mean_const, Involutive.coe_toPerm] using h

end SeedEngine.Proof.Pages
