import Common.Dist
/-! # Forced draws: masks give pairs

Proposition U5 of `proofs/rime-forced.md`. Two parties `i` and `l` share a key. A random function under it gives their masks
(a value of `M`, for one response or for many). A value of `B` holds all else that hangs on the key: residues, pads, tags,
the places at which a stream refused a value, and the hash of the key in the record.

**Model.** We take as a premise, by the type of the rule `run`, that all that a judge reads is drawn from the values that `i`
reads and those that `l` reads, in response, sketch and proof. The claim is then one change of variable. The premise fits a
judge that makes no call that holds the key, in a form that uses the function and the hash as black boxes and in which
no third party binds the mask.

**Left out.** Forms that bind a mask by a third value, such as a dealer's pledge on masks or a proof in zero knowledge over
the code of the function: these tell the worlds apart with no such call. The step from a pseudorandom function to a random
one. The count of 44 sets, which is a theorem on disputes. -/
noncomputable section
namespace RimeForced.Bounds
open Common

variable {M B V : Type} [Fintype M] [AddCommGroup M] [Fintype B] [Nonempty B]

/-- World A: only `i` is corrupt, and it reads `m + ζ` for the mask. -/
def worldA (run : M × B → M × B → PMF V) (ζ : M) : PMF V := do
  let m ← unif M
  let b ← unif B
  run (m + ζ, b) (m, b)

/-- World B: only `l` is corrupt, and it reads `m - ζ` for the mask. -/
def worldB (run : M × B → M × B → PMF V) (ζ : M) : PMF V := do
  let m ← unif M
  let b ← unif B
  run (m, b) (m - ζ, b)

/-- **Proposition U5.** The two worlds have one distribution. So a judge names each party equally often in both worlds.
That `i` cheats in world A alone is the reading of the worlds for `ζ` other than 0 and is no part of the claim. -/
def MasksGivePairs : Prop := ∀ (M B V : Type) [Fintype M] [AddCommGroup M] [Fintype B] [Nonempty B]
  (run : M × B → M × B → PMF V) (ζ : M), worldA run ζ = worldB run ζ ∧
    ∀ (N : ℕ) (judge : V → PMF (Option (Fin N))) (i : Fin N),
      (worldA run ζ).bind judge (some i) = (worldB run ζ).bind judge (some i)

end RimeForced.Bounds
