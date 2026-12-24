import Rime.BoundSessions.Proof.Bound.Statement
import Rime.Proof.Bound.Bound
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Data Data.box Fit Pos)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit opened pass pos_under)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
structure Layers : Prop where
  (tools : Tools) (key : Keygen.Bound solvers) (grows : Grows solvers) (profiled : Profiled) (two : Sess.Two)
  (many : Core.Many.BoundMasked) (figMasked : Constants.HoldsMasked)
variable (H : Layers)
include H
theorem whole_le {G : Setting} {T : Signer G} {w C' ld} (f : Keygen.Fit T C' ld w) (c : Win) (A : Attacker T) {v : Gains} {N rest}
    (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N)
    (h : ∀ weak B v N, Pos v → v.Bounds Dealt.Call.isOra B → Sends Dealt.Call.isOra B N →
      (dealtGame T (if weak then .weak else .released) C').chance B ≤ rest weak B v N) :
    (game T c).chance A ≤ whole solvers T w c C' ld A v N rest := by
  refine (H.key G T c C' ld w A v N f p b n).trans (H.grows G T c C' ld w A v N _ _ p fun r _ => ?_)
  obtain ⟨reads, Inv, -, -, s, s'⟩ := H.profiled G T C' ld w r f
  obtain ⟨b', n'⟩ := pass H.tools ⟨(⟨fun _ => none, none, [], [], [], none, none, [], fun _ => T.empty, []⟩,
    Data.box T ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (G.W.identity.gen 0).1)⟩ reads s s' b n
  rw [one_mul] at n'
  have k (weak : Bool) := h weak _ _ _ (pos_under p _ _) b' n'
  change (dealtGame T c C').chance ((toDealt T C' ld r).run A) ≤ _
  cases c with
  | weak => simpa using k true
  | released => simpa using k false
  | strong => exact (H.two G T C' _).trans (add_le_add (by simpa using k false) (by simp))
omit H in
theorem host : Host := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
end Rime.BoundSessions.Bound
