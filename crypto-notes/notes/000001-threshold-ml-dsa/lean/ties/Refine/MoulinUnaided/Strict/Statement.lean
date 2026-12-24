import Refine.MoulinUnaided.Active.Statement
/-! # The game with an active network, where the model never steps in

The claims of Active/Statement, for each set-up, strict or lenient. In a strict set-up a party does nothing on values that the code does not take. In this game such
values do not occur: the wide masks come from the sampler of the engine's honest parties, the dithers and shares from what the engine hands over, the committees
from the fit list, and a party fetches its part of a session once and loads a batch once. One premise stays. Each message that a command asks to sign fits a slice, as each message that a caller can
pass to the code does. The forged message is free. So wherever Statement/Game has the code form a value, the code forms it in each run. All else that Active/Statement leaves to the model stays the model's. In `Carried` and `Figured` a read under a missing pair key voids the win. Strict/Figure has the form behind the screen. -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools Stream AtCaps closed)
open EngineWire (Limits)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}

/-- A command to sign, or to gather a signature on, a message that no slice holds. -/
def long : Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X → Bool
  | .inl (.step _ _ (.inl (.sign r))) | .inl (.step _ _ (.inl (.coordinate r))) => Aeneas.Std.Usize.max < r.msg.length
  | _ => false
def Slices (A : Player Q T L n κ σ X α) : Prop := ∀ w, (A w).Calls long 0

/-- **The game on the code has the value of the model's game**, for each set-up and each goal on the log. So each bound on the model's game bounds it. -/
def SameGame : Prop := ∀ (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ win (A : Player Q T L n κ σ X α), Slices A →
  Refine.MoulinUnaided.Active.chance S party F₀ Ψ win A = _root_.MoulinUnaided.Active.chance party F₀ Ψ win A
/-- **The bounds carry over**: those of Active.Refused.Secure, with the same solvers. -/
def Carried : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ (S : Setup) α, Slices A → Z.Ok C →
  Injective party → Q.names = 1 → IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 →
  let D := reduction Q C (reduce party F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := Refused.total party F₀ Ψ A s m (w + p) (signer + Q.extra k M)
  Refine.MoulinUnaided.Active.forgery S party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  Refine.MoulinUnaided.Active.forgery S party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps and premises of Active.Refused.Figure. -/
def Figured : Prop := Always fun Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ (S : Setup) ε ε', Slices A → Z.Ok C →
  Injective party → AtCaps Q Z L n k m w p → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) (_root_.MoulinUnaided.Active.game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ A)
  let rest := 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68
  Refine.MoulinUnaided.Active.forgery S party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  Refine.MoulinUnaided.Active.forgery S party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
open OneKey.Played (caps limits Codes relay forger) in
/-- **The code signs, and the game can be won, in a strict set-up too.** The relay of MoulinUnaided/Witness/ActivePlay reaches a valid signature and its forger wins, each with
a positive chance along one path, and both meet the premise. -/
def Playable : Prop := ∀ (S : Setup) T num (msg : Bytes) (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, msg.length ≤ Aeneas.Std.Usize.max → Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  let A : Player caps T limits 4 κ σ X _ := Played.handing a b (relay T num msg); let B : Player caps T limits 4 κ σ X _ := Played.handing a b (forger T num msg)
  Slices A ∧ Slices B ∧ 0 < Refine.MoulinUnaided.Active.chance S party F₀ Ψ (board caps T limits 4).delivered A ∧ 0 < Refine.MoulinUnaided.Active.forgery S party F₀ Ψ B
end Refine.MoulinUnaided.Strict
