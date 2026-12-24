import MoulinUnaided.Requests.Tries.Proof.Top
import MoulinUnaided.Requests.Tries.Witness
/-! # One try is the game with one key -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists)
open Active (Ora)
open Moulin.Engine (Crs Top)
open EngineWire (Limits Read)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}

theorem onStore_one : onStore 1 Q (Z := Z) (C := C) (R := R) = Requests.onStore Q := by
  have nm (b : Prep) (sid t) : Joined.Many.name 1 Q C b sid t = b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ := by cases t <;> rfl
  have tk (b : Prep) (sid t) : Joined.Many.Takes 1 Q C b sid t = Joined.Takes Q C b sid t := by rw [Joined.Many.Takes, nm]; rfl
  funext x w
  rcases x with (x | _ | ⟨v, e⟩) | _
  exacts [rfl, rfl, congrArg Active.inner (by simp only [around, Requests.around, nm, tk]), rfl]
variable (Q T L n) in
abbrev Ideal := (ℕ → Prop) → Option ℕ → (x : Want Q T.engine) → (Requests.heard Q T L n).Shared →
  Prog (Ora (Z.setup C R)) (Active.Ora.Ans _) (x.Ans × (Requests.heard Q T L n).Shared)
theorem ideal_one : (heard 1 Q T L n).ideal = (Requests.heard Q T L n).ideal := by
  funext bad c x z
  rcases x with _ | _ | _ | y
  exacts [rfl, rfl, rfl, congrArg (fun h => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
    (EngineWire.Named.lines T.wider (rules n) L z.1.1 y z.1.2).serve h z.2) onStore_one]
variable (T L n) (h : Ideal Q T L n)
@[reducible] def upon : Protocol τ' (Ora (Z.setup C R)) (Active.Ora.Ans _) rounds' := { Requests.heard Q T L n with ideal := h }
variable {T L n}
def upOn : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (upon T L n h) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def rulesOn : Model (upon T L n h).onBoard :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h S msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, S, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i n, w.Started i n c}.encard ≤ Q.attempts }
def readOn (win : Goal (upon T L n h).onBoard α) (A : Player Q T L n κ σ X α) :=
  readGame (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (rulesOn h) C
    (onLog win (fun _ => ((.init, fun _ => none), ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)) fun w => (A w).via fun
      | .inl x => (upOn h x).via fun y => .ask (.inl y) .ret
      | .inr y => .ask (.inr y) .ret
theorem named_one (win : ∀ h : Ideal Q T L n, Goal (upon T L n h).onBoard α) (A : Player Q T L n κ σ X α) :
    named (G := 1) (win (heard 1 Q T L n).ideal) A = Requests.named (win (Requests.heard Q T L n).ideal) A :=
  show readOn _ (win (heard 1 Q T L n).ideal) A = readOn _ (win (Requests.heard Q T L n).ideal) A from ideal_one ▸ rfl
theorem game_one (win : ∀ h : Ideal Q T L n, Goal (upon T L n h).onBoard α) (B : Player Q T L n κ σ X α) :
    game (G := 1) (win (heard 1 Q T L n).ideal) B = Requests.game (win (Requests.heard Q T L n).ideal) B := by
  unfold game Requests.game
  rw [named_one]
  generalize Requests.named (win (Requests.heard Q T L n).ideal) B = N
  refine congrArg (Prog.via · N) (funext fun x => ?_)
  rcases x with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> rfl
attribute [local irreducible] Crossed.chance game Requests.game in
theorem one : One := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  kept.trans (congrArg (Crossed.chance _ _ _ _ · _) (game_one (fun h => (rulesOn h).bearing.unanswered 4) _))
theorem room : Room := fun G Q Z C R v e w c ht fit new cap => by
  have nm : Joined.Many.name G Q C w.1.1 v.sid (.keygen c) = if w.1.1.count.1 < G then
      { w.1.1 with named := update w.1.1.named v.sid (some (.keygen c, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := w.1.1.count + (1, 0, 0) } else w.1.1 :=
    if_congr ⟨fun h => h.2.2.1, fun h => ⟨new, fit, h, (add_zero w.1.1.count.2).trans_le cap⟩⟩ rfl rfl
  have tk : Joined.Many.Takes G Q C w.1.1 v.sid (.keygen c) ↔ w.1.1.count.1 < G := by
    rw [Joined.Many.Takes, nm]; split_ifs with h <;> simp [h, new]
  simp only [around, ht, tk, nm]
  split_ifs <;> rfl
theorem echoes : Echoes := fun _ _ _ _ _ => and_congr_right fun _ => ⟨congrArg _, congrArg Prod.snd⟩
end MoulinUnaided.Requests.Tries
