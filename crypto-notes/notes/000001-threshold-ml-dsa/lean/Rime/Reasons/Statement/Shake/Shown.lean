import Rime.Reasons.Statement.Shake.Reductions
/-! # Rime with the identity scheme as code: the claims for the game that shows secrets

The claims are those of Rime.Proof.Shake.Spec but Covers, Host and Met, for the game with the tell shows and the
layers under Shown. Full stands for the game of Rime.Reasons.Model.Game with the tell secrets. The premises and limits
of that file hold here. -/
open Rime.Encoding Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {σ VK : Type}
namespace Shown
/-- A win of the game that shows secrets is at most the win under lift in the game with marks, and the term stray, which
pays for an answer to honest code that begins with the head of descriptions. -/
def Tied : Prop := Always fun _ W₀ _ σ lab w S c => ∀ x k least weak A (v : Gains) N, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  (game x (code w) S k least weak).chance A ≤ Reasons.chance (secrets _) x (full (code w)) k least weak ((lift (code w) S).run A) +
    stray (marked W₀ lab σ) c v N
/-- lift keeps the count N of moves, and gains pass with own more calls. -/
def Passed : Prop := Always fun ρ _ _ _ _ w S c => ∀ A (v : Gains) N, Sends Sum.isLeft A N →
  (v.Bounds Sum.isLeft A → (v.under id (own ρ c N)).Bounds Sum.isLeft ((lift (code w) S).run A)) ∧
  Sends Sum.isLeft ((lift (code w) S).run A) N
end Shown
section
variable {W : World ρ.n} {w : Wire (setting ρ W)}
namespace Shown
/-- The right side Shown.onFull of Rime.Reasons.Statement.Claims, with named rnd. -/
def onFull (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool) (A : Rime.Reasons.Player (full (code w)) ShownValues (Model.Output ρ W))
    (v : Gains) (N : ℕ) : ℝ := Wide.hidden (spotted v) (30 * calls (setting ρ W) (Share.work ρ) N)
  (Reasons.Shown.onBytes .named C' ld y weak (narrowed (code w) A) ((spotted v).under (· + 1) 0) N)
/-- The adversary of the inner game on typed points, from whole streams of both hashes. -/
def typedOf (A : Rime.Reasons.Player (full (code w)) ShownValues (Model.Output ρ W)) : Rime.Attacker (signer ρ W) :=
  (Whole.toTyped (code w) true).run ((toBytes (code w) true).run ((Reasons.down ρ W _).run (narrowed (code w) A)))
end Shown
end
namespace Shown
/-- The bound for the game with the tell secrets on whole streams of both hashes, for a scheme of fixed functions, named
rnd, the party h and any gains. -/
def Full : Prop := EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Model.Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
  ∀ w : Wire (setting ρ W), Wired w → ∀ A, Pos v → v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  Reasons.chance (secrets _) x (full (code w)) k False weak A ≤ onFull C' ld y weak A v N
end Shown
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ)
namespace Shown
/-- The chance of the forger of key i in the game forging, where it names rnd. -/
def forges (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Player ρ (marked W₀ lab σ) σ (code w).L) : ℝ :=
  (forging S).chance ((forger (code w) S use i).run ((marker (code w) S).run A))
end Shown
end
namespace Shown
/-- Each of the two terms for key i in the inner game with marks is at most the chance of its forger. -/
def Forgers : Prop := Always fun ρ W₀ _ σ lab w S _ => ∀ A i, let T := signer ρ (marked W₀ lab σ); let B := typedOf ((lift (code w) S).run A)
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run B)) ≤ forges S false i A ∧
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤ forges S true i A
end Shown
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (c : ℕ)
namespace Shown
/-- The right side for the party h: stray, and the terms of onFull at the adversary that lift makes, with the chances in
forging as the terms for identity keys. -/
def side (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  let W := marked W₀ lab σ; let G := setting ρ W; let T := signer ρ W; let k := Share.work ρ
  let B := typedOf ((lift (code w) S).run A)
  let v₁ := spotted (v.under id (own ρ c N)); let v₂ := v₁.under (· + 1) 0; let v₃ := v₂.under (Whole.weight true) 0
  stray W c v N + Wide.hidden v₁ (30 * calls G k N) (zero W v₂ N +
    (keyed T (Model.claim weak) C' ld k B v₃ (2 * N) (fun r => masked C' y weak ((toDealt T C' ld r).run B)
        (v₃.under (max · (width G)) ((k + 1) * (2 * N + 2))) (2 * N + 2)) (∑ i, forges S false i A)
      + headed G v₃ (2 * calls G k (2 * N)) (∑ i, forges S true i A)))
end Shown
end
namespace Shown
/-- The bound for the party h, for the adversaries and gains that meet P. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (game x (code w) S k False weak).chance A ≤ side S c C' ld y weak A v N
/-- The bound for any gains. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bound for classical adversaries with counted calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bound for quantum adversaries. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- All claims of this file. -/
def Claims : Prop := Tied ∧ Passed ∧ Full ∧ Forgers ∧ Bound ∧ Counted ∧ Quantum
end Shown
end Rime.Shake
