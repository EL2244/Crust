import Rime.Proof.Identity.Game.ShakeSpec
import Rime.Reasons.Statement.Shake.Fewest
/-! # The identity scheme as code under EUF-CMA of the hedged signer, for the game that shows secrets

Forgers bounds each term for identity keys by the price at the advantage in EUF-CMA of the hedged signer made of the
code, with both functions as random oracles. In that game a stream at an input of the 6 by 5 ExpandA of ML-DSA-65 does
not run out, all other streams are uniform, and no claim bounds the gap to uniform streams. No term pays for a signer
that gives up. The bounds hold for the party h and for the party with the fewest runs. -/
open Rime.Bound Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Identity (unformat price)
variable {ρ : Row} {σ α VK : Type}
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ) (use : Bool)
namespace Shown
/-- The number of the run that a move starts or steps, and 0 for other moves. -/
def runOf : Model.Move ρ (marked W₀ lab σ) → (Shown.chain C use).σ → ℕ
  | .start _, s => s.2.2.2.2.1.runs.length | .deliver m _, _ => m | _, _ => 0
/-- The answers of route, where run m draws rnd afresh and reads its other draws under the run value from a private table.
The draws under the role value still go through route. -/
def routed (m : ℕ) : (c : Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (Shown.chain C use).Z) →
    Solving C (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (Shown.chain C use).V c)
  | .inr (.inr (.inr (.inr (.inr z)))) => (Identity.fresh m z).via fun z => Shown.route C use (.inr (.inr (.inr (.inr (.inr z)))))
  | c => Shown.route C use c
/-- The forger of Rime.Reasons.Statement.Shake.Reductions, where each run reads through routed and the other keys sign
with a new rnd. -/
def forger (i : HonestParty (setting ρ (marked W₀ lab σ))) : Layer (Keys ρ (marked W₀ lab σ)) (Shown.Mid ρ (marked W₀ lab σ) σ C.L)
    (Model.Output ρ (marked W₀ lab σ)) VK (Signs C.L σ) (Option (Rime.Signed × σ)) :=
  { Shake.Shown.forger C S use i with
    host := fun
      | .inl (.inl z), s => .ask (.inl (.inl z)) fun r => .ret (r, s)
      | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> ((Shown.chain C use).host (.inr y) s.2).via (routed C use (runOf C use y s.2))
      | .inr (j, y, rnd), s => if j = i.1 then .ask (.inl (.inr (y, rnd))) fun r => .ret (r, s)
          else if j ∈ W₀.C ∨ 256 ≤ y.1.length then .ret (none, s) else
            (·, s) <$> asked C (do S.sign (s.1 j) y.1 y.2 (← sample (unif Key))) }
end Shown
end
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (d : σ)
namespace Shown
/-- The advantage of the forger of key i in EUF-CMA of the hedged signer. strip drops rnd, formats each message, and
returns d if there is no forgery. -/
def forges (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Shown.Player ρ (marked W₀ lab σ) σ (code w).L) : ℝ :=
  hedged S ((strip (code w).L VK d).run ((forger (code w) S use i).run ((Shown.marker (code w) S).run A)))
end Shown
variable (c : ℕ)
namespace Shown
/-- The price of key i at this advantage, with no term for a signer that gives up. -/
def priced (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Shown.Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  price (setting ρ (marked W₀ lab σ)) (Share.work ρ) (inner ρ c v N) (2 * N) 0 (forges S d use i A)
/-- The right side of Rime.Reasons.Statement.Shake.Shown, with the prices as the terms for identity keys. -/
def side (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Shown.Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  let W := marked W₀ lab σ; let G := setting ρ W; let T := signer ρ W; let k := Share.work ρ
  let B := Shown.typedOf ((Shown.lift (code w) S).run A)
  let v₁ := spotted (v.under id (own ρ c N)); let v₂ := v₁.under (· + 1) 0; let v₃ := inner ρ c v N
  stray W c v N + Wide.hidden v₁ (30 * calls G k N) (zero W v₂ N +
    (keyed T (Model.claim weak) C' ld k B v₃ (2 * N) (fun r => masked C' y weak ((toDealt T C' ld r).run B)
        (v₃.under (max · (width G)) ((k + 1) * (2 * N + 2))) (2 * N + 2)) (∑ i, priced S d c false i A v N)
      + headed G v₃ (2 * calls G k (2 * N)) (∑ i, priced S d c true i A v N)))
/-- The sum of these right sides over the honest parties. -/
def fewest (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Shown.Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W₀.C, side (W₀ := counting W₀ h) (lab := lab) (w := wire h w) (Least.carried h S) d c C' ld y weak (Shake.Least.Shown.moved h A) v N
end Shown
end
namespace Shown
/-- Each of the two terms for key i in the inner game with marks is at most its price. -/
def Forgers : Prop := Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) ld d A (v : Gains) N i,
  Bound.Fit C' ld → v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  let T := signer ρ (marked W₀ lab σ); let B := Shown.typedOf ((Shown.lift (code w) S).run A)
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run B)) ≤ priced S d c false i A v N ∧
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤ priced S d c true i A v N
/-- The bounds for the party h and for the party with the fewest runs, for the adversaries and gains that meet P. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A d, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (Shown.game x (code w) S k False weak).chance A ≤ side S d c C' ld y weak A v N ∧
    (Shown.game x (code w) S k True weak).chance A ≤ fewest S d c C' ld y weak A v N
/-- The bounds for any gains. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for classical adversaries with counted calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for quantum adversaries. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- All claims of this file. -/
def Claims : Prop := Forgers ∧ Bound ∧ Counted ∧ Quantum
end Shown
end Rime.Shake.Identity
