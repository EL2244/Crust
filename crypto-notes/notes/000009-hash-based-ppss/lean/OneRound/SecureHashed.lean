import OneRound.Secure
import OneRound.HashCommitProof

/-! Corollary 6: the one-round protocol in the random oracle model, with no further assumption. -/

open scoped BigOperators Classical
open Finset Fintype

namespace OneRound.Sharing

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
  {Server : Type} [Fintype Server] {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D]
  {F V Key Ctx Rand Γ : Type} [Field F] [Fintype F] [Fintype V] [Nonempty V] [Fintype Key] [Nonempty Key] [Fintype Ctx]
  [Fintype Rand] [Inhabited Rand] [Fintype Γ] [Nonempty Γ] {T f₀ B : ℕ} {index : Server ↪ ℕ} {point : Server ↪ F}
  {ctx : Sets Server T → Server → Ctx} {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}

/-- For an adversary of at most `n` moves, part (c) of Theorem 5 holds with `ε_prf = Q / |Key|`, `ε_hide = Q / |Rand|` and
`ε_bind = Q² / (2 |Γ|)`, where `Q = q (n + 1)`. -/
theorem secure_hashed (high : 2 * f₀ < T) (nonzero : ∀ k, point k ≠ 0) (star : Sets Server f₀) (hM : M ⊆ star.1)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) (hC : card C ≤ qU)
    (A : (game (Key := Key) (hashed Y Rand Γ Key f₀ B index point ctx) V domainPRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A qS qH qU) {n : ℕ} (moves : ∀ key st, (A key st).Queries n) :
    let q := 2 + T * ((card Server - 1).choose f₀ + T + 1)
    let Q : ℝ := (q * (n + 1) : ℕ)
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + qH / card F + (qH + qU) / card V +
      (1 + (card Server - #M).choose 2 : ℕ) * (Q / card Key) + T * qU * (Q / card Rand) + Q ^ 2 / (2 * card Γ) := by
  intro q Q
  have low : 1 ≤ T := by omega
  have le : 1 + n * (T * ((card Server - 1).choose f₀ + T)) + 2 ≤ q * (n + 1) := by
    simp only [q]
    nlinarith [Nat.zero_le (n * T), Nat.zero_le (T * (card Server - 1).choose f₀), Nat.zero_le (T * T)]
  have le' := (Nat.le_add_right _ 2).trans le
  have one (k : Key) (ℓ) : (domainPRF (Y := Y) (Ctx := Ctx) (F := F) (Rand := Rand) (Γ := Γ) (Server := Server) (T := T) k ℓ).Queries 1 :=
    fun _ => trivial
  let π := hashed Y Rand Γ Key f₀ B index point ctx
  have keys := queries_keys (π := π) low one (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) A moves qS qH qU star
  have hider := queries_hider (π := π) low one (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) A moves qS qH qU star
  have binder := queries_binder (π := π) low one (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) A moves qS qH qU star
  refine secure (π := π) high nonzero star hM typo hC A hA
    (fun J k => prfAdv_hashPRF_left _ (.hybrid (F := domainPRF) one (fun r => (keys r).mono le') J k))
    (fun J i => hideAdv_hashCom _ fun r => (hider J i r).mono le') (by positivity) ((bindAdv_hashCom _ binder).trans ?_)
  rw [← div_div]
  gcongr
  refine (Nat.cast_le.2 (Nat.choose_le_choose 2 le)).trans ?_
  rw [Nat.cast_choose_two]
  have : (0 : ℝ) ≤ Q := by positivity
  change Q * (Q - 1) / 2 ≤ _
  nlinarith

/-- For 3 of 3 servers with one corrupt, values of 128 bits, commitments of 256 bits, `2⁶⁴` moves and `2¹⁰` honest
recoveries, the terms after the first add up to less than `2⁻⁴⁷`. -/
theorem secure_hashed_example (three : card Server = 3) (one : #M = 1) {ctx : Sets Server 3 → Server → Ctx}
    (hF : card F = 2 ^ 128) (hV : card V = 2 ^ 128) (hK : card Key = 2 ^ 128) (hR : card Rand = 2 ^ 128)
    (hΓ : card Γ = 2 ^ 256) (nonzero : ∀ k, point k ≠ 0) (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw)
    (hC : card C ≤ 2 ^ 10)
    (A : (game (Key := Key) (hashed Y Rand Γ Key 1 B index point ctx) V domainPRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A qS (2 ^ 64) (2 ^ 10)) (moves : ∀ key st, (A key st).Queries (2 ^ 64)) :
    Scheme.Game.advantage A ≤ (qS / 2 : ℕ) / card D + 1 / 2 ^ 47 := by
  have := secure_hashed (by norm_num) nonzero ⟨M, one⟩ (Subset.refl _) typo hC A hA moves
  simp only [three, one, hF, hV, hK, hR, hΓ] at this
  refine this.trans ?_
  simp only [add_assoc]
  gcongr
  norm_num [Nat.choose]

end OneRound.Sharing
