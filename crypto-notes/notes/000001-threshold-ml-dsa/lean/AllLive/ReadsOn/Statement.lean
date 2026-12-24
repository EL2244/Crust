import AllLive.Statement.Quantum
import Fips204.ReadsOn.Statement
/-! # The all-live signer where SampleInBall reads on

The bound holds for each game that runs as the model's up to a short answer of the hash of FIPS 204 (`Fips204/ReadsOn`). -/
noncomputable section
namespace AllLive.ReadsOn
open Common Finset _root_.ReadsOn

/-- The place of the hash of FIPS 204 among the game's oracles. -/
def hash {r : Row} {κ : Kem} : HashAt (Ora.law (r := r) (κ := κ)) :=
  ⟨Sum.isLeft, fun | .inl _, o => o | .inr _, _ => 0, fun | .inl _, _ => PMF.map_id _ | .inr _, e => nomatch e⟩
/-- The step, for classical and quantum adversaries with M requests. The game makes at most `work` calls for each request. -/
def Step : Prop := ∀ (G : Setting) (A : Adversary G) (v : Gains) (M : ℕ), v.Bounds Sum.isLeft A → Sends Sum.isLeft A M →
  WithinGames (game G) hash Sum.isLeft A ((game G).chance A + max 0 (v.search 1 (G.r.work * (M + 2)) (1 / 2 ^ 425)))
/-- The bound of `AllLive.Claim`. The count Qh holds the calls of the adversary and of the game. -/
def Lead : Prop := ∀ (G : Setting) (S : Finset G.Party) (α : ℝ) (F : Figures G.r #G.Cᶜ α) (A : Adversary G) (q M Qh : ℕ),
  G.r.Ok → #G.C < G.r.T → Disjoint S G.C → #S = G.r.h → 2 ≤ α → 0 < G.r.π → 1 ≤ G.qs →
  Counted A q M → G.qc ≤ M → q + G.r.work * (M + 2) ≤ Qh → WithinGames (game G) hash Sum.isLeft A (bound G S A Qh F + Qh / 2 ^ 425)
/-- The bound of `AllLive.QuantumBound`. -/
def Quantum : Prop := ∀ (G : Setting) (S : Finset G.Party) (α : ℝ) (F : Figures G.r #G.Cᶜ α) (A : QuantumAdversary G)
  (q d h M : ℕ), G.r.Ok → #G.C < G.r.T → Disjoint S G.C → #S = G.r.h → 2 ≤ α → 0 < G.r.π → 1 ≤ G.qs →
  A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow M → let v := Gains.quantum q d h
  WithinGames (game G) hash Sum.isLeft A.shadow (rooted G S A.shadow v M F + v.search 1 (G.r.work * (M + 2)) (1 / 2 ^ 425))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (r : Row) (κ : Kem) y o, o ∈ (hash (r := r) (κ := κ)).short (.inl y) ↔ o ∈ Fips204.LongBall.short
end AllLive.ReadsOn
