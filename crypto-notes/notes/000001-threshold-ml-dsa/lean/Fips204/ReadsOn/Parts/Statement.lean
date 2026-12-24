import Fips204.ReadsOn.Statement
import Common.Threshold
/-! # The step for further forms of games, against quantum adversaries

`LiftsGames` takes a game in three parts. This file puts the common threshold game and code with oracles of its own in that form, and covers quantum adversaries that hold random oracles of their own. -/
noncomputable section
namespace ReadsOn.Parts
open Common Common.Threshold Classical
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- `Model.game` in three parts, on the random oracles ν. -/
def threshold (ν : (z : O) → PMF (RO z)) (M : Model S) (C : Finset τ.Id) (win : Goal S α) : Game (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α :=
  .on (σ := Config S) ν
    ((fun y => ((y.1, fun i => if i ∈ C then some (y.2.1 i) else none), ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩)) <$> S.setup)
    M.answer fun a g => (decide ·) <$> win a g
/-- This game has the model's chance. Let the set-up, each move other than an oracle call and the goal make at most w calls of H. Then the step holds for classical and quantum
adversaries with N such moves. -/
def Threshold : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) ν (H : HashAt ν) (M : Model S) C (win : Goal S α) (A : Adversary S α),
  (threshold ν M C win).chance A = M.adv (.random ν) C win A ∧ ∀ (v : Gains) (w N : ℕ), Law.Calls H.isH S.setup w →
    (∀ x g, ¬ x.isOracle → Law.Calls H.isH (M.answer x g) w) → (∀ a g, Law.Calls H.isH (win a g) w) → v.Bounds Move.isOracle A → Sends Move.isOracle A N →
    WithinGames (threshold ν M C win) H Move.isOracle A (M.adv (.random ν) C win A + max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 425)))
/-- Two families of random oracles as one. -/
def both {Z : Type} {V : Z → Type} (ν : (z : O) → PMF (RO z)) (ν' : (z : Z) → PMF (V z)) : (z : O ⊕ Z) → PMF (Two RO V z) | .inl z => ν z | .inr z => ν' z
/-- The place of H in the first family. -/
def left {Z : Type} {V : Z → Type} {ν : (z : O) → PMF (RO z)} (H : HashAt ν) (ν' : (z : Z) → PMF (V z)) : HashAt (both ν ν') :=
  ⟨Sum.elim H.isH fun _ => false, fun | .inl z, v => H.read z v | .inr _, _ => 0, fun | .inl z, h => H.uniform z h | .inr _, h => nomatch h⟩
/-- The code L, which decides the win, as a game on ν and on the oracles of L. -/
def closed {I Q : Type} {R : Q → Type} (ν : (z : O) → PMF (RO z)) (L : Layer I R α Unit RO Prop) : Game I R α :=
  .on (σ := L.σ) (both ν L.ν) (L.first ()) L.host fun a s => (decide ·) <$> L.last a s
/-- This game has the chance of the run of L. Let L answer an oracle call by at most one call, and make at most n calls of H of its own. Then the step holds for classical and
quantum adversaries. The answers that count as short are those of H. -/
def Closed : Prop := ∀ (I Q O α : Type) (R : Q → Type) (RO : O → Type) ν (H : HashAt ν) (L : Layer I R α Unit RO Prop) (A : I → Prog Q R α),
  (closed ν L).chance A = (Env.random ν).Pr (L.run A ()) ∧ (∀ z v, v ∈ (left H L.ν).short (.inl z) ↔ v ∈ H.short z) ∧
  ∀ o (v : Gains) (n : ℕ), Law.Pointwise o (fun _ => true) 1 L.host → L.Own o (left H L.ν).isH A n → v.Bounds o A →
    WithinGames (closed ν L) (left H L.ν) o A ((Env.random ν).Pr (L.run A ()) + max 0 (v.search 1 n (1 / 2 ^ 425)))
/-- A quantum adversary with random oracles ν of its own gains no more in a search than its counts allow. They count the calls of both kinds of oracles. -/
def Private : Prop := ∀ (I Q Z α : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (o : Q → Bool)
  (𝒜 : Quantum.Attacker I (Q ⊕ Z) (Two R V) α) (q d h : ℕ), 𝒜.Caps (Sum.elim o fun _ => true) 1 q d h →
  ∃ v : Gains, v.Bounds o (fun i => aside ν (𝒜.shadow i)) ∧ ∀ n ε, v.search 1 n ε = (Gains.quantum q d h).search 1 n ε
end ReadsOn.Parts
