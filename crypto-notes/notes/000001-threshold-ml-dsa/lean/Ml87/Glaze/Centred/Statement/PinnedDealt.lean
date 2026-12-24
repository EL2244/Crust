import Ml87.Glaze.Centred.Statement.Dealt
import Ml87.Glaze.Pins.Statement
-- A copy of `Glaze.Centred.Statement.PinnedDealt` at the constants of ML-DSA-87.
/-! # The centred row under a dealt key: the games are pinned

The bounds of `Statement/Dealt` would hold as well in a weaker game. These claims fix the win on each log, the steps that the caps let through, and what the counts count. A probe plays one step, one
approval and one forgery through the whole game on real messages, at no deal, where the key is zero. -/
noncomputable section
namespace Glaze.Game.Dealt.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Named Pins Classical
open Finset hiding image
variable {Γ : Setting} {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-- In each state with fewer than `T` corrupt parties and no command to move the key, the win is the stock verifier's verdict on a message that no honest party approved. -/
def Wins (M : Model 𝒮) (hash : Bytes → Prog O RO Out) : Prop := ∀ (g : Config 𝒮) (C : Finset (Party Γ.ρ)) m σ, let k := g.log.pub.1
  (∀ j, g.log.Corrupt j ↔ j ∈ C) → #C < Γ.ρ.T → Unmoved g.log → M.unapproved 0 ⟨holding k, m, σ⟩ g = (· ∧ Unasked g.log (holding k) m) <$> accepts hash 75 k.pk m σ
/-- Sends `x` to party `i`, has it approve `m'`, and signs `m` if `x` was served. -/
def probe (hash : Bytes → Prog O RO Out) (i : Party Γ.ρ) (x : 𝒮.In) (m' m : Bytes) : Adversary 𝒮 (Forgery (types Γ)) :=
  probing i x (fun pub => ⟨holding pub.1, univ, m', ()⟩) m fun pub m => (⟨holding pub.1, m, ·⟩) <$> zeroSigned hash pub.1.pk m

/-- The attempts that a request asks for, requests for pools, and requests to answer. -/
def attempts : In₇ Γ → ℕ | .request _ S b sn => b * (Named.rowOf S sn).elim 0 fun r => (Γ.row r).K | _ => 0
def starts : In₇ Γ → ℕ | .request .. => 1 | _ => 0
def replies : In₇ Γ → ℕ | .other (.answer .., _) => 1 | _ => 0
/-- The caps leave room for a message, where `sent f` sums `f` over the messages before it. -/
def Room (n : Numbers) (Qr : ℕ) (sent : (In₇ Γ → ℕ) → ℕ) : In₇ Γ → Prop
  | .request id S b sn => attempts (.request id S b sn) + sent attempts ≤ n.Qa ∧ sent starts < Qr
  | .other (.answer .., _) => sent replies < n.Qs
  | _ => True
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
/-- **The games of `OverCoins`, `OnMessages`, `Closed` and `InNumbers`.** -/
def Games : Prop := ∀ (Γ : Setting) D oneKey (n : Numbers) Qr, let M d := model (Γ := Γ) D oneKey d n Qr
  let hash d (y : Bytes) : Prog (protocol D oneKey d).O (protocol D oneKey d).RO Out := call (R := (protocol D oneKey d).RO) (.inl (.inl (.inl y)))
  (∀ d, (∀ C A, OnEngine.advantage (M d) C A = (M d).adv (.random (protocol D oneKey d).ν) C ((M d).unapproved 0) A) ∧ Wins (M d) (hash d) ∧
    (∀ w i run, (∀ t, (M d).allows w i run (.inl t)) ∧ ∀ x, Room n Qr (asked · w) x → (M d).allows w i run (.inr x)) ∧
    ∀ f l q m, Moves (P := protocol D oneKey d) q m (fun _ => making f l) ↔ l.countP (· matches .oracle _) ≤ q ∧ l.countP (! · matches .oracle _) ≤ m) ∧
  ∀ C R (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r i x m' m, #C < Γ.ρ.T → i ∉ C →
    OnWire.forgery r (lifted (M := M 0) (Φ := Φ) (probe (hash 0) i x m' m)) = if Room n Qr (fun _ => 0) x ∧ m' ≠ m then 1 else 0

end Glaze.Game.Dealt.Pinned
