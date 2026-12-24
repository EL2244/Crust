import Rime.Proof.Shake.LeastSpec
import Rime.Reasons.Statement.Shake.Shown
/-! # The party with the fewest runs, for the game that shows secrets

Union carries a win in which Q_g bounds the runs of some honest party to the worlds that count the runs of one honest
party, at a sum over these parties. Fewest gives the sum of the right sides, for gains, for counted calls and for
quantum adversaries. Theorem 1 of proofs/rime.md has no such sum. There is no strong win. Moved of
Rime.Reasons.Statement.Streams lifts moved to quantum adversaries, so that the rows at each honest party apply. -/
open Rime.Encoding Rime.Model
noncomputable section
namespace Rime.Shake.Least
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {σ VK α : Type}
section
variable (h : Fin ρ.n)
variable {w : Wire (setting ρ W)}
namespace Shown
/-- The adversary in the world that counts the runs of the party h. -/
def moved (A : Shown.Player ρ W σ (code w).L) : Shown.Player ρ (Model.counting W h) σ (code (wire h w)).L := fun vk =>
  (fun f => ⟨moveRec h f.record, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl z => call (Sum.inl z)
    | .inr y => (fun r => (backReply h y r.1, r.2)) <$> call (Sum.inr (moveMove h y))
end Shown
end
namespace Shown
/-- A win in which Q_g bounds the runs of some honest party is at most the sum, over the honest parties h, of the wins in
the worlds that count the runs of h. The premises on the wire and the scheme, the gains and the count of moves pass to
these worlds. -/
def Union : Prop := ∀ (ρ : Row) (W : World ρ.n) (σ : Type) (w : Wire (setting ρ W)) (S : Coded (code w).L W.identity.VK σ)
    (A : Shown.Player ρ W σ (code w).L),
  (∀ x k weak, (Shown.game x (code w) S k True weak).chance A ≤
    ∑ h ∈ univ \ W.C, (Shown.game x (code (wire h w)) (carried h S) k False weak).chance (moved h A)) ∧
  ∀ h, (Wired w → Wired (wire h w)) ∧ (∀ c, S.Ok c → (carried h S).Ok c) ∧
    (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N
end Shown
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (c : ℕ)
namespace Shown
/-- The sum of the right sides over the honest parties. -/
def fewest (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Shown.Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W₀.C, Shown.side (W₀ := Model.counting W₀ h) (lab := lab) (w := wire h w) (carried h S) c C' ld y weak (moved h A) v N
end Shown
end
namespace Shown
/-- The bound for the party with the fewest runs, for the adversaries and gains that meet P. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (Shown.game x (code w) S k True weak).chance A ≤ fewest S c C' ld y weak A v N
/-- This bound for any gains, for counted calls and for quantum adversaries. -/
def Fewest : Prop := (Each fun o A v => Pos v ∧ v.Bounds o A) ∧ (Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q) ∧
  Each fun {I Q α R} o A v =>
    ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- All claims of this file. -/
def Claims : Prop := Union ∧ Fewest
end Shown
end Rime.Shake.Least
