import Sylvanite.Spec.Code.Pw.PlayApi
import Sylvanite.Proof.Impl.Pw.PlaySim
import Sylvanite.Proof.Impl.Pw.Api
/-! Code games on the translated API of the core, with a uniformly random hash function. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Code

theorem Coins.tame {𝒪 Leak} {S : Scheme Bytes H Leak} (c : Coins S 𝒪) (hard)
    (h : ∀ k, (S.ref k).length < 2 ^ 20) : Tame (c.ans hard) where
  gen s k hk := by obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hk; exact h _
  evaluate k t r s := c.eval_short k t r _

namespace Setting
variable (X : Setting) (O : Bytes → Block)

noncomputable abbrev spec : @HostSpec O (X.hs O) _ _ _ _ (X.host O) :=
  @Coins.spec O (X.hs O) _ _ (X.coins O) X.hard _ X.resp X.short
theorem tame : Tame ((X.coins O).ans X.hard) := (X.coins O).tame _ fun k => by
  show (bytesOf _ _).length < _
  unfold bytesOf
  cases value _ with
  | none => simp
  | some a => simp [bytesV]

theorem refines' : Nonempty ((clip (X.code O)).Refines (X.S.mapLeak noAttempt) O) :=
  (X.refines O (X.hs O) X.twice).map (clip_refines · ((X.brief O).mapLeak _))

variable {M : Model Bytes H} (N : M.Slices)

theorem alike {G α RG} {g : Game G RG α} (hg : g.Linear) {cg f}
    (e : ∀ O (A : Adv M _ G RG α), CodeGame.play (M := N.slice O) (cg O) A =
      (g.play (M := N.slice O) (clip (X.code O)) X.hard (f O (M := N.slice O) A)).map some)
    (h : ∀ O O' (A : Adv M _ G RG α), f O (M := N.slice O) A = f O' (M := M) A) : X.Alike N cg g f := fun A => by
  refine ⟨fun O₀ b => ?_, fun O => by rw [e, Game.play_refines X.hard hg (X.refines' O).some (N.fixed O)]⟩
  rw [← Game.mean_play X.hard hg N X.refines' _ b]
  refine mean_congr fun O => ?_
  rw [e, h O O₀]
  simp only [PMF.map_apply, Option.some.injEq, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp <;> rfl

theorem same {G α RG} {g : Game G RG α} (hg : g.Linear) {cg} (hf : ∀ O, ∃ R, Follows ((X.coins O).ans X.hard) (cg O) g R)
    (h : ∀ O O', (cg O).small = (cg O').small ∧ (cg O).refuse = (cg O').refuse) : X.Same N cg g :=
  X.alike N hg (fun O A => (hf O).choose_spec.play (X.coins O) X.hard (N.fixed O) A) fun O O' A => by
    unfold CodeGame.clip; rw [(h O O').1, (h O O').2]; congr 1; funext q; rcases q with _ | _ | _ <;> rfl

end Setting

end Sylvanite.Impl.Pw
