import Rime.BoundSessions.Proof.Bound.Row
import Rime.BoundSessions.Proof.Bound.RowSide
import Rime.BoundSessions.Proof.Bound.SmallIdle
import Rime.BoundSessions.Proof.Bound.SmallKey
import Rime.BoundSessions.Proof.ExpandA.Join
import Rime.BoundSessions.Proof.ExpandA.Lift
import Rime.BoundSessions.Proof.ExpandA.Patch
import Rime.BoundSessions.Proof.ExpandA.Row
import Rime.BoundSessions.Proof.ExpandA.Slot
import Rime.BoundSessions.Proof.ExpandA.Turn
import Rime.BoundSessions.Proof.Game.Base.RarePlan
import Rime.BoundSessions.Proof.HashBytes.Clean
import Rime.BoundSessions.Proof.HashBytes.CleanRare
import Rime.BoundSessions.Proof.HashBytes.HalfTop
import Rime.BoundSessions.Proof.HashBytes.Laws
import Rime.BoundSessions.Proof.HashBytes.Order
import Rime.BoundSessions.Proof.HashBytes.Row
import Rime.BoundSessions.Proof.HashBytes.Stray
import Rime.BoundSessions.Proof.Identity.Game.BaseCarry
import Rime.BoundSessions.Proof.KeyGeneration.DrawTop
import Rime.BoundSessions.Proof.KeyGeneration.EndTop
import Rime.BoundSessions.Proof.KeyGeneration.Idle
import Rime.BoundSessions.Proof.KeyGeneration.Join
import Rime.BoundSessions.Proof.KeyGeneration.KemShape
import Rime.BoundSessions.Proof.KeyGeneration.KemTop
import Rime.BoundSessions.Proof.KeyGeneration.LateLazy
import Rime.BoundSessions.Proof.KeyGeneration.NameTop
import Rime.BoundSessions.Proof.KeyGeneration.PairTop
import Rime.BoundSessions.Proof.KeyGeneration.PrfTop
import Rime.BoundSessions.Proof.KeyGeneration.RoleTop
import Rime.BoundSessions.Proof.KeyGeneration.ShellJoin
import Rime.BoundSessions.Proof.KeyGeneration.ShellJoinOpen
import Rime.BoundSessions.Proof.KeyGeneration.ShellPlainLast
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunTwoCase
import Rime.BoundSessions.Proof.KeyGeneration.ShellStarred
import Rime.BoundSessions.Proof.KeyGeneration.ShellThreeCase
import Rime.BoundSessions.Proof.KeyGeneration.TossTop
import Rime.BoundSessions.Witness.InnerControls.KeyBase
import Rime.BoundSessions.Witness.Live.KeySteps
import Rime.Proof.Identity.Game.Top
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Hop Pos calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model.Identity
export Rime.Model.Identity (Rarely headed_mono hidden_mono root_mono)
end Rime.BoundSessions.Model.Identity
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit passes pos_under sum_le)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (hidden)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen Rime.Tool Rime.BoundSessions.Identity

section
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w N : ℕ} {v : Gains} {δ : ℝ} {d : G.W.identity.Sig}
theorem keyed_mono {c A x e e'} (h : Pos v) (l : e ≤ e') : keyed T c C' ld w A v N x e ≤ keyed T c C' ld w A v N x e' :=
  root_mono (by linarith) ((h _ _).1 _ (by positivity)).1
theorem rec_pass {A : Attacker T} (hv : v.Bounds Call.isOra A) (hN : Sends Call.isOra A N) :
    v.Bounds Call.isOra ((Whole.toRec T).run A) ∧ Sends Call.isOra ((Whole.toRec T).run A) N := by
  have : Nonempty (Whole.toRec T).σ := ⟨none⟩
  have p := tools.passes _ _ _ _ _ _ _ _ (Whole.toRec T) _ _ _ Whole.Halving.rec_profile
  have o (m) := tools.owns _ _ _ _ _ _ _ _ (Whole.toRec T) _ m A N hN
  refine ⟨?_, p.2.1 A N ((o _).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m n => by
    cases x <;> first | exact (n rfl).elim | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩)⟩
  have := p.1 ‹_› A v 0 ((o _).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m n => ?_, fun _ _ _ => trivial⟩) hv
  · simpa only [Gains.under, id, mul_zero, add_zero] using this
  · cases x <;> first | exact (n rfl).elim | exact ⟨le_rfl, fun _ => le_rfl⟩
variable (H : Identity.Hop) (f : Keygen.Fit T C' ld w) (u : Rarely G.W.identity δ)
include H f u
theorem sum_le {A : Attacker T} (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ identity T δ d w A v N :=
  sum_le_sum fun i _ => H G T C' ld w A v N δ d f b n h u.1 u.2 i
theorem whole_le {A : Attacker T} (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) (c rest) :
    Bound.whole solvers T w c C' ld A v N rest ≤ whole T δ d w c C' ld A v N rest :=
  keyed_mono (T := T) (c := c) (A := A) p (sum_le H f u b n h)
theorem wide_le {A : Wide.Attacker T} (p : Pos v) (b : (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat T).run A))
    (n : Sends Call.isOra ((Wide.toMat T).run A) N) (h : Hedged ((Wide.toMat T).run A)) (c rest) :
    Wide.whole T w C' ld rest c A v N ≤ wide T δ d w C' ld rest c A v N :=
  keyed_mono (T := T) (c := c) (A := (Wide.toMat T).run A) (pos_under p _ _) (sum_le H f u b n h)
theorem heading_le {A : Attacker T} (p : Pos v) (b : v.Bounds Call.isOra A) (n : Sends Call.isOra A N) (h : Hedged A) :
    Whole.heading A v (2 * calls G w N) ≤ heading T δ d w A v N :=
  headed_mono (G := G) p (sum_le H f u (rec_pass b n).1 (rec_pass b n).2 (rec_hedged h))
theorem hidden_le {A : Wide.Attacker T} (p : Pos v) (b : (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat T).run A))
    (n : Sends Call.isOra ((Wide.toMat T).run A) N) (h : Hedged ((Wide.toMat T).run A)) (c rest m) :
    Wide.hidden v m (Wide.whole T w C' ld rest c A v N + Whole.heading ((Wide.toMat T).run A) (v.under (· + 1) 0) (2 * calls G w N)) ≤
    Wide.hidden v m (wide T δ d w C' ld rest c A v N + heading T δ d w ((Wide.toMat T).run A) (v.under (· + 1) 0) N) :=
  hidden_mono p (add_le_add (wide_le H f u p b n h c rest) (heading_le H f u (pos_under p (· + 1) 0) b n h))
end

end Rime.BoundSessions.Model.Identity
