import Rime.Proof.Shake.Spec
open Rime.Bound Rime.Model
noncomputable section
namespace Rime.Shake.Plain
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {σ VK : Type}
def plain {L : ℕ} (S : Coded L VK σ) : Game VK (Signs L σ) (Option (Rime.Signed × σ)) :=
  { forging S with ν := law L }
def gap (v : Gains) (n : ℕ) : ℝ := Wide.hidden v n 1 - 1
def Streams : Prop := ∀ (L : ℕ) (VK σ : Type) (S : Coded L VK σ) c, S.Ok c → ∀ D (v : Gains) M, Pos v → v.Bounds Sum.isLeft D →
  Sends Sum.isLeft D M → (forging S).chance D ≤ (plain S).chance D + gap v (c * (M + 2))
def mine (W : World ρ.n) (c M : ℕ) : ℕ := (60 * work (setting ρ W) (Share.work ρ) + (ρ.n + 1) * c) * (M + 2)
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (c : ℕ)
def term (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  (plain S).chance ((forger (code w) S use i).run ((marker (code w) S).run A)) +
    gap ((v.under id (own ρ c N)).under id (mine (marked W₀ lab σ) c (2 * N))) (c * (2 * N + 2))
def side (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  let W := marked W₀ lab σ; let G := setting ρ W; let T := signer ρ W; let k := Share.work ρ
  let B := typedOf ((lift (code w) S).run A)
  let v₁ := spotted (v.under id (own ρ c N)); let v₂ := v₁.under (· + 1) 0; let v₃ := v₂.under (Whole.weight true) 0
  stray W c v N + Wide.hidden v₁ (30 * calls G k N) (zero W v₂ N +
    (keyed T (Model.claim weak) C' ld k B v₃ (2 * N) (fun r => masked C' y weak ((toDealt T C' ld r).run B)
        (v₃.under (max · (width G)) ((k + 1) * (2 * N + 2))) (2 * N + 2)) (∑ i, term S c false i A v N)
      + headed G v₃ (2 * calls G k (2 * N)) (∑ i, term S c true i A v N)))
end
def Solvers : Prop := Always fun ρ W₀ _ σ lab _ S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n), Bound.Fit C' ld →
  ∀ use i A (v : Gains) N, Pos v → v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → forges S use i A ≤ term S c use i A v N
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (game x (code w) S k False weak).chance A ≤ side S c C' ld y weak A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Small : Prop := ∀ q n : ℕ, gap (Gains.counted q) n = (q + n) / 2 ^ 1400
def Claims : Prop := Streams ∧ Solvers ∧ Bound ∧ Counted ∧ Quantum ∧ Small
end Rime.Shake.Plain
