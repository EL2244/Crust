import MoulinUnaided.Tries.Proof.Top
import MoulinUnaided.Tries.Witness
import MoulinUnaided.Refused.Keyed.Main
/-! # One try is the game with one key -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Stream closed)
open Moulin.Engine (Crs Top)
open EngineWire (Limits Read)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}

theorem onStore_one : onStore 1 Q (Z := Z) (C := C) (R := R) = Active.onStore Q := by
  have nm (b : Prep) (sid t) : Many.name 1 Q C b sid t = b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ := by cases t <;> rfl
  have tk (b : Prep) (sid t) : Many.Takes 1 Q C b sid t = Joined.Takes Q C b sid t := by rw [Many.Takes, nm]; rfl
  funext x w
  rcases x with (x | _ | ⟨v, e⟩) | _
  exacts [rfl, rfl, congrArg inner (by simp only [around, Joined.around, nm, tk]), rfl]
variable (Q T L n) in
abbrev Ideal := (ℕ → Prop) → Option ℕ → (x : Want Q T.engine) → (Active.heard Q T L n).Shared →
  Prog (Ora (Z.setup C R)) (Ora.Ans _) (x.Ans × (Active.heard Q T L n).Shared)
theorem ideal_one : (heard 1 Q T L n).ideal = (Active.heard Q T L n).ideal := by
  funext bad c x z
  rcases x with _ | _ | _ | y
  exacts [rfl, rfl, rfl, congrArg (fun h => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
    (EngineWire.Named.lines T.wider (rules n) L z.1.1 y z.1.2).serve h z.2) onStore_one]
variable (T L n) (h : Ideal Q T L n)
@[reducible] def upon : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds := { Active.heard Q T L n with ideal := h }
variable {T L n}
def upOn : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (upon T L n h) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def readOn (win : Goal (upon T L n h).onBoard α) (A : Player Q T L n κ σ X α) :=
  readGame (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (capped (upon T L n h).onBoard Q) C
    (onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)) fun w => (A w).via fun
      | .inl x => (upOn h x).via fun y => .ask (.inl y) .ret
      | .inr y => .ask (.inr y) .ret
theorem named_one (win : ∀ h : Ideal Q T L n, Goal (upon T L n h).onBoard α) (A : Player Q T L n κ σ X α) :
    named (G := 1) (win (heard 1 Q T L n).ideal) A = Active.named (win (Active.heard Q T L n).ideal) A :=
  show readOn _ (win (heard 1 Q T L n).ideal) A = readOn _ (win (Active.heard Q T L n).ideal) A from ideal_one ▸ rfl
theorem chance_one [AddCommGroup (Octets 32)] (party F₀ Ψ) (win : ∀ h : Ideal Q T L n, Goal (upon T L n h).onBoard α) (A : Player Q T L n κ σ X α) :
    chance (G := 1) party F₀ Ψ (win (heard 1 Q T L n).ideal) A = Keyed.chance party F₀ Ψ (win (Active.heard Q T L n).ideal) A := by
  have g (B : Player Q T L n κ σ X α) : game (G := 1) (win (heard 1 Q T L n).ideal) B = Active.game (win (Active.heard Q T L n).ideal) B := by
    unfold game Active.game
    rw [named_one]
    generalize Active.named (win (Active.heard Q T L n).ideal) B = N
    refine congrArg (Prog.via · N) (funext fun x => ?_)
    rcases x with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> rfl
  rw [chance, Keyed.chance, g]
theorem one : One := fun Q _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A => chance_one party F₀ Ψ (fun _ => (capped _ Q).bearing.unanswered 4) A
theorem delivers_one [AddCommGroup (Octets 32)] (party F₀ Ψ) (A : Player Q T L n κ σ X _) :
    chance party F₀ Ψ (board 1 Q T L n).delivered A = Keyed.chance party F₀ Ψ (Active.board Q T L n).delivered A :=
  chance_one party F₀ Ψ (fun _ => (capped _ Q).delivered) A
attribute [local irreducible] chance forgery Keyed.chance Keyed.forgery in
theorem passes : Passes := fun T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b c ha hb hf => by
  rw [delivers_one, one]
  exact Refused.Keyed.passes T num msg K₀ X κ σ party F₀ Ψ a b c ha hb hf
theorem room : Room := fun G Q Z C R v e w c ht fit new cap => by
  have nm : Many.name G Q C w.1.1 v.sid (.keygen c) = if w.1.1.count.1 < G then
      { w.1.1 with named := update w.1.1.named v.sid (some (.keygen c, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := w.1.1.count + (1, 0, 0) } else w.1.1 :=
    if_congr ⟨fun h => h.2.2.1, fun h => ⟨new, fit, h, (add_zero w.1.1.count.2).trans_le cap⟩⟩ rfl rfl
  have tk : Many.Takes G Q C w.1.1 v.sid (.keygen c) ↔ w.1.1.count.1 < G := by
    rw [Many.Takes, nm]; split_ifs with h <;> simp [h, new]
  simp only [around, ht, tk, nm]
  split_ifs <;> rfl
end MoulinUnaided.Active.Tries
