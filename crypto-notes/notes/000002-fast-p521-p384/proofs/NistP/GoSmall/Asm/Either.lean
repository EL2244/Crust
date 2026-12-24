import NistP.GoSmall.Asm.Served
import NistP.GoSmall.Asm.NeonCode
import NistP.GoSmall.Check.Calls
/-! # What holds on cores without SVE holds on those with it -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000

def masked (env : Env) : Env := ⟨fun a => (env.code a).map fun x => (plainly x.1, x.2), env.sym⟩

/-- STATUS: where neon is loaded, armv8 is loaded in the masked environment, so the premise of the theorems on armv8 can be met. -/
theorem masked_loaded {env} (h : Loaded env neon) : Loaded (masked env) armv8 := fun i x e => by
  obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ e : neon.code[i]?.map plainly = some x)
  simp only [masked, h i y a, Option.map_some]

theorem run_masked {env} : ∀ {k u s r}, run (masked env) k u s = some r → run env k u s = some r
  | 0, _, _, _, h => h
  | k + 1, u, s, r, h => by
    have one {x} (e : step (masked env) (u 0) s = some x) : step env (u 0) s = some x := by
      simp only [step, masked] at e ⊢
      cases c : env.code s.rip with
      | none => simp [c] at e
      | some y => simp only [c, Option.map_some, plainly] at e ⊢; split_ifs at e; (· cases e); exact e
    rw [run] at h ⊢
    split at h; · cases h
    rw [one ‹_›]; dsimp only
    split at h; · cases h
    rw [run_masked ‹_›]; exact h

variable {env : Env} (hl : Loaded env neon)
include hl
/-- STATUS: `Performs` on armv8 gives `Performs` on neon. -/
theorem Performs.full {l A V m u} (h : ∀ {env}, Loaded env armv8 → Performs env armv8 l A V m u) : Performs env neon l A V m u :=
  (h (masked_loaded hl)).imp fun _ h => ⟨h.1, h.2.imp fun _ h a t w s u e E => (h a t w s u e ⟨E.1, E.2, E.3, E.4, E.5, E.6, E.7, E.8⟩).imp fun _ h => h.imp fun _ h => ⟨run_masked h.1, h.2⟩⟩
/-- STATUS: `Looks` on armv8 gives `Looks` on neon. -/
theorem Looks.full {l A V m} (h : ∀ {env}, Loaded env armv8 → Looks env armv8 l A V m) : Looks env neon l A V m :=
  (h (masked_loaded hl)).imp fun _ h => ⟨h.1, h.2.imp fun _ h a b c d e w τ δ x s u f g E i j k n =>
    (h a b c d e w τ δ x s u f g ⟨E.1, E.2, E.3, E.4, E.5, E.6, E.7, E.8⟩ i j k n).imp fun _ h => h.imp fun _ h => ⟨run_masked h.1, h.2⟩⟩
/-- STATUS: `Serves` on armv8 gives `Serves` on neon. -/
theorem Serves.full {l m u} (h : ∀ {env}, Loaded env armv8 → Serves env armv8 l m u) : Serves env neon l m u :=
  (h (masked_loaded hl)).imp fun _ h => ⟨h.1, h.2.imp fun _ h a b t w s u e E => (h a b t w s u e ⟨E.1, E.2, E.3, E.4, E.5, E.6⟩).imp fun _ h => h.imp fun _ h => ⟨run_masked h.1, h.2⟩⟩
omit hl in
/-- STATUS: a contract that is valid on armv8 in the masked environment is valid on neon (for scanThree, zeroRegistersArm and divideNEON, with `masked_loaded`). -/
theorem valid_full {c f P} (h : Valid (masked env) armv8 c f P) : Valid env neon c f P :=
  h.imp fun _ h β x s u L E p => (h β x s u ⟨L.1, L.2, L.3, L.4⟩ ⟨E.1, E.2, E.3⟩ p).imp fun _ h => h.imp fun _ h => ⟨run_masked h.1, ⟨h.2.1.1, h.2.1.2, h.2.1.3, h.2.1.4⟩, h.2.2⟩

end NistP.GoSmall.Asm
