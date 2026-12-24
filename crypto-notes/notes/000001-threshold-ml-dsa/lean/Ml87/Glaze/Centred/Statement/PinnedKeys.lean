import Ml87.Glaze.Centred.Statement.Joined
import Ml87.Glaze.Centred.Statement.PinnedDealt
-- A copy of `Glaze.Centred.Statement.PinnedKeys` at the constants of ML-DSA-87.
/-! # The centred row under a generated key: the games are pinned

The claims of `Statement/PinnedDealt` for the games of `Statement/Joined`. The win is read in each state, after any key generations, sessions and approvals. `Witness/Approved` and `ApprovedWire` play an
approval and a forgery through these games. -/
noncomputable section
namespace Glaze.Game.Generated.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Named Pins Classical
open Finset hiding image
open Gyre.Links (Primitives)
variable {Γ : Setting} {π : Primitives} {O : Type} {RO : O → Type} {𝒮 : Scheme (types₅ Γ) O RO} (read : 𝒮.In → In₅ π Γ)

/-- After each log, the model lets a party start key generation within its cap, and lets each other command through. It lets each message through but one of a session under a name whose caps leave no room. -/
def Lets (M : Model 𝒮) (R₀ : ℕ) (n : Numbers) (Qr : ℕ) : Prop := ∀ w i run,
  (∀ t, (t matches .keygen .. → w.events.countP (fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false) < R₀) → M.allows w i run (.inl t)) ∧
  ∀ x, (∀ kid y, read x = .session kid y → Dealt.Pinned.Room n Qr (fun f => asked (fun x' => match read x' with | .session k y' => if k = kid then f y' else 0 | _ => 0) w) y) →
    M.allows w i run (.inr x)
/-- In each state where honest parties were sent at most `R` lists of round 1, the win is the stock verifier's verdict under the key of a record that all parties signed, on a message that no honest
party approved under this key. -/
def Wins (keys : 𝒮.Shared → Listed Γ π) (ora : (z : Hash₅ Γ π) → Prog O RO (Hashes₅ Γ π z)) (R : ℕ) (win : Goal 𝒮 (Claimed π Γ)) : Prop :=
  ∀ (g : Config 𝒮) (x : Record) sigs m σ (V : Finset (Party Γ.ρ → Dig)), #V ≤ R → (∀ i run y o notes cms p, .step i run (.inr y) o notes ∈ g.log.events → read y = .two cms p → cms ∈ V) →
  win (x, sigs, m, σ) g = do
    let kid ← ora (.inr (.id x)); let k := Public.pk ((x.rho, ← ora (.inr (.matrix x.rho))), x.t)
    (· ∧ (∀ l, π.checks (keys g.shared l).1 (text kid l) (sigs l)) ∧ Unasked g.log ⟨k, Γ.ρ.T, univ, 0⟩ m) <$> accepts (fun b => ora (.inl (.inl (.inl b)))) 75 k m σ
/-- **The game of `Unforged`**, over ideal coins. -/
def OverCoins : Prop := ∀ (Γ : Setting) (π : Primitives) (D : Draws Γ.Δ Γ.R) test (n : Numbers) Qr R R₀,
  let M : Model (scheme₅ π D test) := modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr; let win := forgedOn (fun _ vk m s => pure (π.checks vk m s)) R
  (∀ C A, generated C n Qr R R₀ A = M.adv (.random laws₅) C win A) ∧ Wins (𝒮 := scheme₅ π D test) id (·.keys) call R win ∧ Lets (𝒮 := scheme₅ π D test) id M R₀ n Qr ∧
  ∀ f l, Counted₅ (π := π) (D := D) (test := test) (own := True) (binds := True) n (fun _ => making f l) ↔
    l.countP (· matches .oracle _) ≤ n.q ∧ l.countP (· matches .step .. | .ideal _ (.coins ..)) ≤ n.qM
/-- The reply that stands for a refusal. -/
def refusal {π : Coined} {D : Draws Γ.Δ Γ.R} {test} : (y : Move (scheme₀ π D test)) → y.Reply
  | .oracle z => (laws₀ z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none
/-- **The game of `OnMessages`, `Closed` and `InNumbers`.** A network that starts no session of the engine and never calls the ideal coins has the chance that it has over ideal coins. -/
def Messages : Prop := ∀ (Γ : Setting) (π : Coined) (D : Draws Γ.Δ Γ.R) test (n : Numbers) Qr R R₀, let M := model₀ π D test R₀ n.Qa n.Qs Qr
  Wins (𝒮 := scheme₀ π D test) id (·.keys) (fun z => call (R := Hashes₀ π Γ) (.inl z)) R (forged₀ R) ∧ Lets (𝒮 := scheme₀ π D test) id M R₀ n Qr ∧
  ∀ C cap (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)), let K := Engined.rest π D test C n Qr R R₀ cap
  (∀ r (A : Adversary (scheme₀ π D test) _), (∀ x, Within (! · matches .ideal _ (.coins ..)) (A x)) → Engined.forgery (Φ := Φ) r (fun x => (A x.1).via fun y =>
    (·.getD (refusal y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := K.face) (Γ := Φ) (.inl y))) = M.adv (.random laws₀) C (forged₀ R) A) ∧
  ∀ f l, (∀ x ∈ l, Nonempty x.Reply) → (Engined.Counted (n := n) (Qr := Qr) (R := R) (R₀ := R₀) (Φ := Φ) (fun _ => making (R := MoulinUnaided.EngineWire.Move.Reply (F := K.face)) f l) ↔
    l.countP (· matches .base (.inl (.oracle _))) ≤ n.q ∧ l.countP (! · matches .base (.inl (.oracle _)) | .G _) ≤ n.qM / 2)
/-- **A session of the engine reaches the parties.** The protocol takes each pass, and the shares of a session with an honest member are stored under a new name, for its set and its order. -/
def Stores : Prop := ∀ (Γ : Setting) (π : Coined) (D : Draws Γ.Δ Γ.R) test C n Qr R R₀ cap, let K := Engined.rest π D test C n Qr R R₀ cap
  (∀ a b, K.takes a b) ∧ ∀ w e (g : K.σ) i, (g.shared.coins w.1).coins w.2 = none → (Moulin.Engine.honest e.t.old).head? = some i →
    ∃ g' p, K.enter w e g = pure ((), g') ∧ g'.log = g.log ∧ g'.state = g.state ∧ (g'.shared.coins w.1).coins w.2 = some p ∧ p.set = e.t.old ∧ p.order = OnEngine.order e.t ∧
      p.shares = some fun k j => OnEngine.coinAt (e.shares j) k

end Glaze.Game.Generated.Pinned
