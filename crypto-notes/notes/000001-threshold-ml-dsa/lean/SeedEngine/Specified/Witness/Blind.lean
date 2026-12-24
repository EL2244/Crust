import SeedEngine.Specified.Statement.Work
import Common.Tools.Prog
/-! # Control on the claim that the simulator is blind -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Setting

theorem map_inj {Q α β : Type} {R : Q → Type} [∀ x, Nonempty (R x)] (p : Prog Q R α) {b b' : β} (h : (·, b) <$> p = (·, b') <$> p) : b = b' := by
  induction p with
  | ret a => exact (Prod.mk.inj (Prog.ret.inj h)).2
  | draw l k ih =>
    obtain ⟨x, -⟩ := l.support_nonempty
    injection h with _ _ h
    exact ih x (congrFun h x)
  | ask x k ih =>
    injection h with _ h
    exact ih (Classical.arbitrary _) (congrFun h _)

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y}

/-- **Control: a simulator that keeps the private value of a start is not blind.** If a step also returns the private value of its start, then behind `scrub` the steps
for two private values are two programs. -/
theorem keeper_sees (X : G.Profile) (I : Intake G) (C F M τ g s p₀ e₀ i x) {p p' : G.Priv} (h : p ≠ p') :
    ((·, p) <$> simulator (S := S) X I C F M τ g (.run (.start i x p)) s).via (scrub p₀ e₀) ≠
      ((·, p') <$> simulator X I C F M τ g (.run (.start i x p')) s).via (scrub p₀ e₀) := fun e => by
  have (c : G.Both ⊕ Y.Other) : Nonempty (Two (Both.Ans G) Hashing.Other.Ans c) := by
    rcases c with (c | c) | c
    · cases c <;> infer_instance
    · cases c
      case hash z => cases z <;> infer_instance
      all_goals infer_instance
    · infer_instance
  rw [via_map, via_map] at e
  exact h (map_inj _ e)

end SeedEngine.Specified.Witness
