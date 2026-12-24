import Rime.Proof.Shake.PlainSpec
import Rime.Reasons.Statement.Shake.Shown
/-! # Plain streams, for the game that shows secrets

The game for identity keys draws a stream at an input of the 6 by 5 ExpandA of ML-DSA-65 among those that do not run
out. Streams and Solvers carry it to uniform streams at one use of hiding at 2^-1400 for each forger, so twice for
each honest key, and the bounds follow for the party h. The forger still names rnd, no cap binds its requests, and
only a returned signature counts as signed. The counts of own calls are loose. -/
open Rime.Bound Rime.Model
noncomputable section
namespace Rime.Shake.Plain
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {σ VK : Type}
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (c : ℕ)
namespace Shown
/-- The chance of the forger of key i in the game plain, where all streams are uniform, and the term gap at its gains. -/
def term (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Shown.Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  (plain S).chance ((Shown.forger (code w) S use i).run ((Shown.marker (code w) S).run A)) +
    gap ((v.under id (own ρ c N)).under id (mine (marked W₀ lab σ) c (2 * N))) (c * (2 * N + 2))
/-- The right side of Rime.Reasons.Statement.Shake.Shown, with term in place of forges. -/
def side (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Shown.Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  let W := marked W₀ lab σ; let G := setting ρ W; let T := signer ρ W; let k := Share.work ρ
  let B := Shown.typedOf ((Shown.lift (code w) S).run A)
  let v₁ := spotted (v.under id (own ρ c N)); let v₂ := v₁.under (· + 1) 0; let v₃ := v₂.under (Whole.weight true) 0
  stray W c v N + Wide.hidden v₁ (30 * calls G k N) (zero W v₂ N +
    (keyed T (Model.claim weak) C' ld k B v₃ (2 * N) (fun r => masked C' y weak ((toDealt T C' ld r).run B)
        (v₃.under (max · (width G)) ((k + 1) * (2 * N + 2))) (2 * N + 2)) (∑ i, term S c false i A v N)
      + headed G v₃ (2 * calls G k (2 * N)) (∑ i, term S c true i A v N)))
end Shown
end
namespace Shown
/-- The chance of each forger in the game forging is at most term. -/
def Solvers : Prop := Always fun ρ W₀ _ σ lab _ S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n), Bound.Fit C' ld →
  ∀ use i A (v : Gains) N, Pos v → v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → Shown.forges S use i A ≤ term S c use i A v N
/-- The bound for the party h, for the adversaries and gains that meet P. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (Shown.game x (code w) S k False weak).chance A ≤ side S c C' ld y weak A v N
/-- The bound for any gains. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bound for classical adversaries with counted calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bound for quantum adversaries. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- All claims of this file, with Streams and Small of Rime.Proof.Shake.PlainSpec. -/
def Claims : Prop := Streams ∧ Solvers ∧ Bound ∧ Counted ∧ Quantum ∧ Small
end Shown
end Rime.Shake.Plain
