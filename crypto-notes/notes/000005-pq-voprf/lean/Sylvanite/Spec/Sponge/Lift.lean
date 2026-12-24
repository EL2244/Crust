import Sylvanite.Spec.Sponge.Model
import Sylvanite.Spec.Sponge.Emul
import Sylvanite.Spec.Final.Play
/-! The games in the permutation model. -/
open ENNReal
namespace Sylvanite.Sponge
open Final
variable {M R C Leak : Type} (S : Sponge M R C) [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
  [DecidableEq R] [DecidableEq C] [DecidableEq M]

/-- The simulator answers an adversary's calls of the permutation from the random oracle. -/
noncomputable def emul (l : ℕ) : Emul S.rpm (rom M fun _ => R) :=
  .ofHandler S.rpm _ (S.sim l) S.start

/-- The model with the one permutation `π`. -/
noncomputable def under (π : Equiv.Perm (R × C)) : Model M fun _ => R :=
  { S.rpm with
    σ := Unit
    init := .pure ()
    step
      | .inl q, u => .pure (q.ans π, u)
      | .inr m, u => .pure (S.hash π m, u) }

/-- The mean of `f` at a uniformly random permutation. -/
noncomputable def mean (f : Equiv.Perm (R × C) → ℝ≥0∞) : ℝ≥0∞ := Ex (PMF.uniformOfFintype _) f

/-- `T π` is played with the permutation `π`, which the adversary may call in both directions. -/
noncomputable def play (T : Equiv.Perm (R × C) → Scheme M (fun _ => R) Leak)
    (good : Bytes → Bytes → Comp M (fun _ => R) Bool) : Play S.rpm Leak where
  servers A := mean fun π => ((T π).play good (S.under π)).servers A
  clients lim A := mean fun π => ((T π).play good (S.under π)).clients lim A
  pw g p A := mean fun π => ((T π).play good (S.under π)).pw g p A
  verif lim A := mean fun π => ((T π).play good (S.under π)).verif lim A
  uniq lim A := mean fun π => ((T π).play good (S.under π)).uniq lim A
  key A := mean fun π => ((T π).play good (S.under π)).key A

end Sylvanite.Sponge
