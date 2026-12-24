import MoulinUnaided.Statement.Active
import Common.Tools.Prog
import Common.Threshold.Abort
/-! # The logs of the two protocols give one verdict -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools opened)
section
variable {τ : Types} {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}
/-- Two logs of two schemes show the same parties, commands and notes, under the same rules. -/
structure Alike (M : Model S) (M' : Model S') (w : Log S) (w' : Log S') : Prop where
  started : w.Started = w'.Started
  corrupt : w.Corrupt = w'.Corrupt
  noted : w.Noted = w'.Noted
  party : w.Party = w'.Party
  given : S.given w.pub = S'.given w'.pub
  echo : S.echo = S'.echo
  tolerates : M.tolerates = M'.tolerates
  mobile : M.mobile = M'.mobile
variable {M : Model S} {M' : Model S'} {w : Log S} {w' : Log S'} (a : Alike M M' w w')
include a
theorem Alike.honest : M.Honest w = M'.Honest w' := by funext h c; simp only [Model.Honest, a.party, a.corrupt, a.noted, a.mobile]
theorem Alike.enough : M.Enough w = M'.Enough w' := by funext h p; simp only [Model.Enough, a.honest]
theorem Alike.agreed : M.Agreed w = M'.Agreed w' := by funext s h k; simp only [Model.Agreed, a.enough, a.party, a.started]
theorem Alike.reach : M.Reach w = M'.Reach w' := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ b ih => exact .next ih (a.agreed ▸ b)
  · induction l with
    | first => exact .first
    | next _ b ih => exact .next ih (a.agreed.symm ▸ b)
theorem Alike.line : M.Line w = M'.Line w' := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ b c d ih => exact .next ih (a.agreed ▸ b) c (a.started ▸ a.noted ▸ a.party ▸ d)
  · induction l with
    | first => exact .first
    | next _ b c d ih => exact .next ih (a.agreed.symm ▸ b) c (a.started.symm ▸ a.noted.symm ▸ a.party.symm ▸ d)
theorem Alike.protects : M.Protects w = M'.Protects w' := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, a.honest, a.reach, a.party, a.started, a.noted, a.given, a.tolerates]
theorem Alike.answered : w.Answered = w'.Answered := by
  funext c r; simp only [Log.Answered, Log.Released, a.party, a.started, a.noted]
theorem Alike.echoed : w.Echoed = w'.Echoed := by funext c r; simp only [Log.Echoed, a.party, a.noted, a.echo]
theorem Alike.new : M.New w = M'.New w' := by
  funext did x level f; simp only [Model.New, Model.Trivial, a.enough, a.honest, a.echoed, a.answered, a.line]
theorem Alike.live : M.Live w = M'.Live w' := by
  have clean : w.Clean = w'.Clean := by funext c; simp only [Log.Clean, a.party, a.corrupt]
  funext b p r
  simp only [Model.Live, Log.Ready, Log.Serves, Log.Holds, Model.Fitting, clean, Log.Approved, a.protects, a.line, a.echoed, a.party,
    a.started, a.noted, a.corrupt, a.given, a.tolerates]
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits}

/-- Drops the reader of a stream and hashes its input. -/
def forget (T : Tools (Z.setup C R)) : (y : Ora (Z.setup C R)) → Prog (OneKey.Ora (Z.setup C R)) (OneKey.Ora.Ans _) (Ora.Ans _ y)
  | .inl z => .ask (.inl z) .ret
  | .inr (.inl (.inl _)) => pure ()
  | .inr (.inl (.inr _)) => pure False
  | .inr (.inr y) => .ask (.inr (y.2.handle, T.engine.flat y.2)) .ret
theorem forget_inner {β : Type} (p : Prog IdealSigner.Oracle IdealSigner.Oracle.Answer β) : (inner p).via (forget T) = OneKey.inner p := by
  rw [inner, via_via]; rfl
def across (w : Log (heard Q T L n).onBoard) : Log (opened Q T L n).onBoard := ⟨w.pub, w.events.map fun
  | .step i k x o l => .step i k x o l | .corrupt i => .corrupt i⟩
variable (w : Log (heard Q T L n).onBoard)
theorem step_mem {i k x o l} : .step i k x o l ∈ (across w).events ↔ .step i k x o l ∈ w.events := by
  simp only [across, List.mem_map]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem started_eq : w.Started = (across w).Started := by funext i k t; simp only [Log.Started, step_mem]
theorem corrupt_eq : w.Corrupt = (across w).Corrupt := by
  funext i
  simp only [Log.Corrupt, across, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (across w).Noted := by funext i k y; simp only [Log.Noted, step_mem]
theorem alike : Alike (board Q T L n) (OneKey.board Q T L n) w (across w) :=
  { started := started_eq w, corrupt := corrupt_eq w, noted := noted_eq w
    party := funext₂ fun c P => show (∃ i : ℕ, i = c ∧ P i) = ∃ i : ℕ, i = c ∧ P i from rfl
    given := funext fun _ => show False = False from rfl
    echo := funext₂ fun _ _ => show none = none from rfl
    tolerates := funext₂ fun c B => show (B.card < c.T ∧ B.card ≤ c.T - 1) = (B.card < c.T ∧ B.card ≤ c.T - 1) from rfl
    mobile := show False = False from rfl }
theorem allows_eq : (board Q T L n).allows w = (OneKey.board Q T L n).allows (across w) := by
  funext i k x; simp only [board, OneKey.board, capped, started_eq]
/-- The goals of forging and of delivering read both logs alike. -/
theorem unanswered_eq (a) : (logged ((board Q T L n).unanswered 4) a w).via (forget T) =
    OneKey.logged ((OneKey.board Q T L n).unanswered 4) a (across w) := by
  simp only [logged, OneKey.logged, onLog, Model.unanswered, Model.forged, Model.valid, via_bind, via_pure, forget_inner, (alike w).protects,
    (alike w).new, (alike w).answered]
theorem notes_eq : w.notes = (across w).notes := by
  funext i k
  simp only [Log.notes, across, List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext fun e => by cases e <;> rfl)
theorem via_mapM {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R β) (l : List α) :
    (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem delivered_eq (a) : (logged (board Q T L n).delivered a w).via (forget T) = OneKey.logged (OneKey.board Q T L n).delivered a (across w) := by
  simp only [logged, OneKey.logged, onLog, Model.delivered, Log.signed, via_bind, via_pure, via_mapM, (alike w).live, notes_eq]
  refine congrArg (· >>= _) (congrArg (· >>= _) (congrArg (List.mapM · _) (funext fun y => ?_)))
  cases y <;> first | rfl | exact forget_inner _
end MoulinUnaided.Active
