import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
open MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
variable {G : Setup} {S L T β δ : Type} {X : Tables} (p : Role G S) (keep : OutputShares)
  (serve : (x : Ask) → StateT S Prg x.Ans) (line : L → Line)

def lateRound (s : Outgoing G OutputShares) : StateT S Prg (Last (Broadcast G × (Party G → Vals))) := do
  match ← p.oneRound (s.body keep) s.echo s.lists s.spread s.step with
  | .last m => pure (.last m)
  | .done x => do p.after s.echo s.lists s.spread; pure (.done x)

theorem lateP_send_round (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G δ) : lateP p keep serve (.send s k) =
    lateRound p keep s >>= fun | .last m => pure (.last m) | .done x => lateP p keep serve (k x.1 x.2) := by
  simp only [lateP, lateRound, LawfulMonad.bind_assoc]
  refine bind_congr fun y => ?_
  rcases y with ⟨r, l⟩ | m <;> simp only [LawfulMonad.bind_assoc, pure_bind]

def LandsLate (X : Tables) (c : Result (core.result.Result Received End × L)) (s : Outgoing G OutputShares) (σ : S) (l : Line)
    (Q : Received → L → Broadcast G → (Party G → Vals) → S → Prop) : Prop :=
  Meets X line endKind c ((lateRound p keep s).run σ) l fun r L' v => ∃ d x, r = .Ok d ∧ v.1 = .done x ∧ Q d L' x.1 x.2 v.2

variable {p keep serve line} {R : core.result.Result T End → L → Last β × S → Prop}
theorem meets_round_late {c s σ l Q} (h : LandsLate p keep line X c s σ l Q) {k : Broadcast G → (Party G → Vals) → PostCommit G β}
    {K : core.result.Result Received End → L → Result (core.result.Result T End × L)}
    (hok : ∀ d L' r l σ', Q d L' r l σ' → Meets X line endKind (K (.Ok d) L') ((lateP p keep serve (k r l)).run σ') (line L') R)
    (herr : ∀ e L', K (.Err e) L' = ok (.Err e, L')) :
    Meets X line endKind (c >>= uncurry K) ((lateP p keep serve (.send s k)).run σ) l R := by
  rw [lateP_send_round, StateT.run_bind]
  refine meets_bind (k := K) h ?_ ?_
  · rintro _ L' ⟨_, σ'⟩ ⟨d, x, rfl, rfl, hQ⟩
    exact hok d L' _ _ σ' hQ
  · intro r L' h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨_, herr e L', ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he

end Refine.MoulinMajorityFull
