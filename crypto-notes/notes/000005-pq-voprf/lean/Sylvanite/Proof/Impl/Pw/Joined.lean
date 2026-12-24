import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Proof.Impl.Pw.RaidPlays
import Sylvanite.Proof.Math.Passwords.RaidLin
import Sylvanite.Proof.Impl.Pw.RecoverApi
import Sylvanite.Spec.Passwords.RaidClaims
/-!
Lemmas for the claims as bounds on the code: `covers_of` carries `Covers` to an adversary whose costs stay within the
same budget, `clip_congr` is the congruence of `clip`, and `gap_of` writes `gap` as `adv`.
-/
open ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Code
variable (X : Setting) {M : Model Bytes H} (N : M.Slices)

theorem covers_of {Leak G α RG} {o : Oprf M Leak} {w : Weights G} {b T} {A A' : Adv M Leak G RG α}
    (h : ∀ {c n}, A.Cost c n → A'.Cost c n) (c : o.Covers w b T A) : o.Covers w b T A' :=
  ⟨⟨h c.1.hash, h c.1.keys, h c.1.thefts, h c.1.own, h c.1.calls, c.1.pos⟩, c.2⟩

theorem clip_congr {η Leak G α RG} {c c' : CodeGame η G RG α} (h : c.small = c'.small) (h' : c.refuse = c'.refuse)
    (A : Adv M Leak G RG α) : c.clip A = c'.clip A := by unfold CodeGame.clip; rw [h, h']

theorem gap_of {a a' : ℝ≥0∞} {p p' p'' : PMF Bool} (h : a = p true) (h' : a' = p'' true) (e : p'' = p') :
    gap a a' = adv p p' := by subst h h' e; rfl

end Sylvanite.Impl.Pw
