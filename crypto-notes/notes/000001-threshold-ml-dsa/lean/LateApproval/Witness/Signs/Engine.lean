import LateApproval.Statement.Engine
import LateApproval.Proof.Gate
import MoulinTables.Witness.Engine.HonestMail

/-! # An honest run on the messages of the engine signs after a late approval -/
noncomputable section
namespace LateApproval.Three.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Honest MoulinTables.Witness
open MoulinTables.Wire (Table)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}

/-- Key generation and a run of the coordinator `P` behind the gate, with approvals at the last moment. The result says that the stock verifier accepts the output,
and that a list on the message is complete. -/
def signingLate (N : ℕ) (E : Ports F ∅ C' Q A Z β B) (P : F.Player ∅ C' Z β B (Option Sig)) (msg : Bytes) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
    let ((σ, _), s) ← played (exactNoise 17 p.dev · 0) N E key υ (door.gated (door.prompt P))
    match σ with
    | some σ => pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False
theorem signingLate_eq (N : ℕ) (E : Ports F ∅ C' Q A Z β B) (P msg) : signingLate N E P msg = signingOn N E P msg := by
  have e (key υ) : turnWith (exactNoise 17 p.dev · 0) N E key υ = turn N E key υ := by
    funext x t
    cases x
    case commit j a => simp only [turnWith, turn, Mine.noise, Mine.shares, exactNoise, Option.elim_some, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero]
    all_goals rfl
  refine congrArg _ (congrArg _ (congrArg _ (funext fun key => congrArg _ (funext fun υ => ?_))))
  conv_rhs => rw [← transparent _ _ _ _ door P, Door.shut, serve_map, bind_map_left]
  rw [played, e]
  refine congrArg₂ _ (congrArg (fun g => Prog.serve g _ _) (funext₂ ?_)) (funext ?_)
  · rintro (z | x) t <;> rfl
  · rintro ⟨⟨_ | σ, G⟩, s⟩ <;> rfl
/-- **On the row 17 of 25 beside 8 an honest run with all steps on messages can sign after a late approval,** on the frame of the witness with no gate. By `Transparent` this is that
witness. It does not show that the message is signed late or approved. -/
theorem row_signs : ∃ F : Frame large, F.most = 128 ∧ Fintype.card F.R.Slot = 9 ∧
    (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ ∀ C' d, ∃ (X : F.Rules ∅ C') (write back : _),
      Joined X (2 ^ 256) (MoulinCores.bits 256) ∧ (∀ P r y, X.read P r (write r y) = some y) ∧
      (∀ (o : F.Order) x, o.Has x.item → ((o.program (X.layout o)).bundle x).isSome) ∧ ∀ S : Finset large.Party, #S = 17 → ∀ lead msg,
        0 < (real X.profile).Pr (signingLate 1 (F.mailPorts ∅ C') (mailCoordinator X write lead back 1 11 S d msg) msg) := by
  simpa only [signingLate_eq] using row_signs_on_engine

end LateApproval.Three.Run.Honest
