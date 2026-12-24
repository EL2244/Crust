import Ml87.ShortLived.Proof.VeiledDefer
-- A copy of `ShortLived.Proof.VeiledFlag` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Secrets drawn when they are shown, for handles that the caller picks as it goes

Each call of the box carries a set of handles. A commitment under a handle of its call's set draws its secret when it is
shown. The late host on a set of handles is the late world in which those handles are deferred. -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function Sealed
open scoped ENNReal
variable {H St Sd D W Z : Type} {Pd : St → Type} {V : Z → Type}

variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)]
variable (g : (z : Z) → V z) (base : (p : St × Sd) → Prog Z V (D × Pd p.1)) {J : Set H} {a : H}
theorem lateHost_eq (J : Set H) (c : Call H Sd D W Pd) (s : Late H Sd D W Pd) :
    lateHost J c s = lateOn (SmallRange.factored Prod.fst) J true c s := by
  rcases c with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [lateHost, lateOn]; rcases s.made k with _ | ⟨x, d, body, p, f⟩ <;> rfl
end ShortLived.Veiled
