import GyreHelped.Main
import GyreHelped.Witness.Bound
/-! # The small terms of the bound on real links, in numbers

`Places.Unforgeable65` at the counts of a long-term key: up to 128 helpers and 128 holders, the lock field of `q^11` elements, `2^67`
attempts handed off under each key (`2^64` signatures take about `2^66.5`), `2^128` calls of each hash and `2^64` batches under all
keys. A read of one place of a stream is one call, and the calls of honest parties count. At most `2^20` key generations start, and
`R` of them count. Let each named solver of MLWE have advantage at most `μ`, each named solver of the KEM and a failure of
decapsulation at most `η`, and let the term on the matrix be at most `2^-200`. Then the bound is the forgers of the stock signer,
`3 n R μ`, at most `2^38 η`, `(R + 1) 2^-123` and `N_n²/2^249`. Here `N_n` caps the nonces that the adversary asks of a party, used or
not, for batches and hand-offs under all keys together, and the caps on attempts and batches do not bound it. The last term is `2^-121` at `N_n = 2^64` and
`2^-115` at `2^67`. The term in `μ` has `2^68.6` parts for one key. At the work of `2^128` calls it passes 1 on ML-DSA-65's own instance,
so these counts have content at the masks' width alone (`Own.terms`; code/calc/security/gyre-helped-work.py prices both). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels Common.Regularity GyreHelped.Engine GyreHelped.Links.Places
open scoped BigOperators

theorem luck_le (p : Setup) (hN : p.N ≤ 128) {Qc Qb Rk : ℕ} (a : Qc ≤ 2 ^ 128) (b : Qb ≤ 2 ^ 64) (c : Rk ≤ 2 ^ 20) :
    luck p Qc Qb Rk ≤ 1 / 2 ^ 239 := by
  have a' : (Qc : ℝ) ≤ 2 ^ 128 := by exact_mod_cast a
  have b' : (Qb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b
  have c' : (Rk : ℝ) ≤ 2 ^ 20 := by exact_mod_cast c
  have n' : (p.N : ℝ) ≤ 128 := by exact_mod_cast hN
  unfold luck Setup.eps
  calc _ ≤ (2 ^ 64 + 2 * 2 ^ 20) * ((2 ^ 24 + 256 + 3124 * 128) / (q : ℝ) ^ 16) + 2 ^ 128 / (q : ℝ) ^ 16 := by gcongr
    _ ≤ _ := by norm_num [q]

set_option exponentiation.threshold 600 in
/-- **The small terms on real links.** -/
theorem total (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Places.Adversary p lock κ) (R n Q Nn Qc QG Qb Rk passes : ℕ) (μ η : ℝ) (hp : p.Ok)
    (hF : Fintype.card lock.F = q ^ 11) (hℓ : lock.ℓ * sl.d ≤ 3124) (hc : Counted cap H E sl (Places.lift 𝒜) Q Nn Qc QG Qb Rk) (hL : 6 ≤ passes)
    (sizes : p.M ≤ 128 ∧ p.N ≤ 128) (runs : cap.runs ≤ 2 ^ 20)
    (counts : n ≤ 2 ^ 67 ∧ Q ≤ 2 ^ 128 ∧ Qc ≤ 2 ^ 128 ∧ QG ≤ 2 ^ 128 ∧ Qb ≤ 2 ^ 64 ∧ Rk ≤ 2 ^ 20)
    (matrix : 𝔼 rho, min 1 (7 / 4 * fine (E rho)) ≤ 1 / 2 ^ 200) :
    let W : World := .plain H E
    let B₁ (g : ℕ) := Layer.toOnline H E p.T
      (Bare.toLayer H E lock p.Cs (Engine.Lazy.toBare H E sl g n (Places.simulator cap H E sl 𝒜)))
    let B₂ (g : ℕ) := Online.toWrapped H E (B₁ g)
    let K := Places.onKem cap H E sl (Lazy.wins H E sl R n) 𝒜
    (∀ g < R, ∀ τ < n, |W.mlwe65 (Ladder.widenM widening (Online.lieTest H E true (B₁ g) τ))| ≤ μ ∧
      |W.mlwe65 (Ladder.widenM widening (Online.lieTest H E false (B₁ g) τ))| ≤ μ ∧
      |W.mlwe65 (Ladder.widenM widening (prep.test H E passes (B₂ g) τ))| ≤ μ) →
    (∀ m, κ.kem.cca Env.closed (Kem.opener (net p lock).host K m) ≤ η) → κ.failure ≤ η →
    Kem.chance (net p lock).host false (Net.onKem cap.runs (Links.ends H E sl cap.n (HeldWins H E sl R n) (Places.lift 𝒜))) ≤
      ∑ g ∈ range R, W.euf65 true passes (prep.toStock H E passes (B₂ g)) + R * (n * (3 * μ)) +
        2 * Fintype.card ((net p lock).Link cap.runs) * η + (R + 1) / 2 ^ 123 + (Nn : ℝ) ^ 2 / 2 ^ 249 := by
  intro W B₁ B₂ K hμ hη hf
  have h := placesUnforgeable65' p lock sl κ cap H E 𝒜 R n Q Nn Qc QG Qb Rk passes hp hℓ hc hL
  obtain ⟨c1, c2, c4, c5, c6, c7⟩ := counts
  have links : Fintype.card ((net p lock).Link cap.runs) ≤ 2 ^ 37 := by
    refine (Fintype.card_subtype_le _).trans ?_
    have e : Fintype.card (net p lock).P = p.M + p.N := Fintype.card_fin _
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, e]
    calc _ ≤ 2 ^ 20 * (2 * (256 * 256)) := by gcongr <;> omega
      _ = _ := by norm_num
  have n' : (n : ℝ) ≤ 2 ^ 67 := by exact_mod_cast c1
  have Q' : (Q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c2
  have G' : (QG : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c5
  have l' : (Fintype.card ((net p lock).Link cap.runs) : ℝ) ≤ 2 ^ 37 := by exact_mod_cast links
  have P' : (#(net p lock).honest : ℝ) ≤ 256 := by
    have : #(net p lock).honest ≤ p.M + p.N := (card_le_univ _).trans (Fintype.card_fin _).le
    exact_mod_cast this.trans (by omega)
  have m1 := GyreHelped.Witness.matrix_le n 67 200 c1 _ matrix
  have m2 : (n : ℝ) / 2 ^ 299 ≤ 2 ^ 67 / 2 ^ 299 := by gcongr
  have m3 : 2 * (QG : ℝ) / Fintype.card lock.F ≤ 3 / 2 ^ 125 := by
    rw [hF, Nat.cast_pow]
    calc _ ≤ 2 * 2 ^ 128 / (q : ℝ) ^ 11 := by gcongr
      _ ≤ _ := by norm_num [q]
  have m4 := luck_le p sizes.2 c4 c6 c7
  have k1 : ∑ m, κ.kem.cca Env.closed (Kem.opener (net p lock).host K m) ≤ Fintype.card ((net p lock).Link cap.runs) * η :=
    (sum_le_card_nsmul _ _ _ fun m _ => hη m).trans_eq (by rw [card_univ, nsmul_eq_mul])
  have k2 : (Fintype.card ((net p lock).Link cap.runs) : ℝ) * κ.failure ≤ Fintype.card ((net p lock).Link cap.runs) * η := by gcongr
  have k3 : (4 * (Q : ℝ) + (Fintype.card ((net p lock).Link cap.runs) : ℝ) ^ 2) / 2 ^ 256 ≤ (4 * 2 ^ 128 + (2 ^ 37) ^ 2) / 2 ^ 256 := by
    gcongr
  have k4 : (#(net p lock).honest : ℝ) * (Nn : ℝ) ^ 2 / 2 ^ 257 ≤ (Nn : ℝ) ^ 2 / 2 ^ 249 :=
    calc _ ≤ 256 * (Nn : ℝ) ^ 2 / 2 ^ 257 := by gcongr
      _ = _ := by ring
  have k5 : (Q : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have s := sum_le_sum (s := range R) fun g hg => add_le_add (add_le_add (add_le_add (add_le_add
    (le_refl (W.euf65 true passes (prep.toStock H E passes (B₂ g))))
    (GyreHelped.Witness.sum_three_le n _ _ _ μ (hμ g (mem_range.1 hg)))) m1) m2) m3
  refine h.trans ((add_le_add (add_le_add s m4) (add_le_add (add_le_add (add_le_add (add_le_add k1 k2) k3) k4) k5)).trans ?_)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have r : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have e : (R : ℝ) * (2 ^ 67 / 2 ^ 200) + R * (2 ^ 67 / 2 ^ 299) + R * (3 / 2 ^ 125) ≤ R / 2 ^ 123 := by
    rw [← mul_add, ← mul_add, div_eq_mul_one_div (R : ℝ)]; gcongr; norm_num
  have e' : (1 : ℝ) / 2 ^ 239 + (4 * 2 ^ 128 + (2 ^ 37) ^ 2) / 2 ^ 256 + (2 ^ 128) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 123 := by norm_num
  rw [add_div]
  linarith
end GyreHelped.Links.Witness
