import Glaze.Finer.Game.Statement.All
import Glaze.Pins.Statement
-- A copy of `Glaze.Game.Statement.Pinned` for cells of 11 bits and more signers.
/-! # Glaze under a dealt key: the games are pinned

The bounds on forgery would hold as well in a weaker game. These claims fix the win on each log, the steps that the caps let through, and what the counts count. A probe plays one step, one approval
and one forgery through the whole game, under the key zero. -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Pins Classical
open Finset hiding image
variable {Γ : Setting} {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-- The blocks that a request asks for, first steps of pools, and requests to answer. -/
def blocks : In₂ Γ → ℕ | .pool1 _ _ B => B | _ => 0
def starts : In₂ Γ → ℕ | .pool1 .. => 1 | _ => 0
def replies : In₂ Γ → ℕ | .answer .. => 1 | _ => 0
/-- The caps leave room for a message, where `sent f` sums `f` over the messages before it. -/
def Room (Qa Qs Qr : ℕ) (sent : (In₂ Γ → ℕ) → ℕ) : In₂ Γ → Prop
  | .pool1 _ _ B => (B + sent blocks) * Γ.ρ.K ≤ Qa ∧ sent starts < Qr
  | .answer .. => sent replies < Qs
  | _ => True
/-- After each log, the model lets each command through, and each message for which the caps leave room. -/
def Serves (M : Model 𝒮) (read : 𝒮.In → In₂ Γ) (Qa Qs Qr : ℕ) : Prop := ∀ w i run, (∀ t, M.allows w i run (.inl t)) ∧
  ∀ x, Room Qa Qs Qr (fun f => asked (f ∘ read) w) (read x) → M.allows w i run (.inr x)
/-- In each state with fewer than `T` corrupt parties and no command to move the key, the win is the stock verifier's verdict on a message that no honest party approved. -/
def Wins (M : Model 𝒮) (hash : Bytes → Prog O RO Out) : Prop := ∀ (g : Config 𝒮) (C : Finset (Party Γ.ρ)) m σ, let k := g.log.pub.1
  (∀ j, g.log.Corrupt j ↔ j ∈ C) → #C < Γ.ρ.T → Unmoved g.log → M.unapproved 0 ⟨holding k, m, σ⟩ g = (· ∧ Unasked g.log (holding k) m) <$> accepts hash 55 k.pk m σ
/-- Sends `x` to party `i`, has it approve `m'`, and signs `m` if `x` was served. -/
def probe (hash : Bytes → Prog O RO Out) (i : Party Γ.ρ) (x : 𝒮.In) (m' m : Bytes) : Adversary 𝒮 (Forgery (types Γ)) :=
  probing i x (fun pub => ⟨holding pub.1, univ, m', ()⟩) m fun pub m => (⟨holding pub.1, m, ·⟩) <$> zeroSigned hash pub.1.pk m

/-- **The game of `Closed`.** The probe runs under a dealer that passes the key zero alone. -/
def OverCoins : Prop := ∀ (Γ : Setting) (n : Numbers) Qr, let M := model₃ Γ n.Qa n.Qs Qr; let E := (world₃ Γ).env; let hash := (world₃ Γ).hash
  (∀ C A, advantage₃ C n Qr A = M.adv E C (M.unapproved 0) A) ∧ Wins M hash ∧ Serves M (·.1) n.Qa n.Qs Qr ∧
  (∀ C i x m' m, (∀ d, Γ.Δ.pass d ↔ d.secret = 0) → #C < Γ.ρ.T → i ∉ C →
    advantage₃ C n Qr (probe hash i x m' m) = if Room n.Qa n.Qs Qr (fun _ => 0) x.1 ∧ m' ≠ m then 1 else 0) ∧
  ∀ f l, Counted₃ (Γ := Γ) n (fun _ => making f l) ↔ l.countP (· matches .oracle _) ≤ n.q ∧ l.countP (! · matches .oracle _) ≤ n.qM
/-- **Such a dealer is sound.** -/
def ZeroDealer : Prop := ∀ ρ, ∃ (Δ : Dealer ρ) (r : ℝ), Δ.Sound r ∧ ∀ d, Δ.pass d ↔ d.secret = 0

/-- The reply that stands for a refusal. -/
def refusal {P : Above Γ} : (y : Move P.scheme) → y.Reply
  | .oracle z => (P.ν z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none
/-- An adversary over ideal coins, as a network that starts no session of the engine. -/
def lifted {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} (A : Adversary P.scheme (Forgery (types Γ))) : OnWire.Attacker M Φ :=
  fun x => (A x.1).via fun y => (·.getD (refusal y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := (rest C R M).face) (Γ := Φ) (.inl y))
/-- **On real messages**, oracle calls and steps are answered as over ideal coins, from the same start and with the same win, and the counts read what they name. -/
def OnMessages : Prop := ∀ (Γ : Setting) (P : Above Γ) (M : Model P.scheme) C R (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)),
  (∀ r A, (∀ x, Within (· matches .oracle _ | .step ..) (A x)) → OnWire.forgery r (lifted (M := M) (Φ := Φ) A) = M.adv (.random P.ν) C (M.unapproved 0) A) ∧
  ∀ f l q m, (∀ x ∈ l, Nonempty x.Reply) → (OnWire.Counted (M := M) (Φ := Φ) (fun _ => making f l) q m ↔
    l.countP (· matches .base (.inl (.oracle _))) ≤ q ∧ l.countP (! · matches .base (.inl (.oracle _)) | .G _) ≤ m / 2)
/-- **The game of `ClosedAll` and `ClosedPrinted`.** The probe runs at no deal, where the key is zero. -/
def AllParts : Prop := ∀ (Γ : Setting) D oneKey (n : Numbers) Qr, let M d := All.model (Γ := Γ) D oneKey d n Qr
  let hash d (y : Bytes) : Prog (All.protocol D oneKey d).O (All.protocol D oneKey d).RO Out := call (R := (All.protocol D oneKey d).RO) (.inl (.inl y))
  (∀ d, Wins (M d) (hash d) ∧ Serves (M d) (·.1) n.Qa n.Qs Qr) ∧
  ∀ C R (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r i x m' m, #C < Γ.ρ.T → i ∉ C →
    OnWire.forgery r (lifted (M := M 0) (Φ := Φ) (probe (hash 0) i x m' m)) = if Room n.Qa n.Qs Qr (fun _ => 0) x.1 ∧ m' ≠ m then 1 else 0

end Glaze.Game.Pinned
