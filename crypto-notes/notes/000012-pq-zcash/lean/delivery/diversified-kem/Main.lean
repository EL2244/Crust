/- The composed statements. -/
import SharpSlack
import Joint
import IntegerNoise
import Moment
import Pack
import Sampler
import VectorTests
import Binding
set_option linter.deprecated false
namespace DiversifiedKem
open Finset

/-- Decoding: z = (q/2) C(mu) + N mod q, centred; S holds the four largest sizes -/
theorem decoding (mu : ℕ → Bool) (hmu : ∀ j, 247 ≤ j → mu j = false) (z N : ℕ → ℤ)
    (hz : ∀ i, i < 256 →
      -2 ^ 31 ≤ z i ∧ z i < 2 ^ 31 ∧ (z i - (2 ^ 31 * bit (loopC mu i) + N i)) % 2 ^ 32 = 0)
    (S : Finset ℕ) (hS : S.card = 4) (htop : ∀ i ∈ S, ∀ j, j < 256 → j ∉ S → |N j| ≤ |N i|)
    (hB : ∑ i ∈ S, |N i| ≤ 2 ^ 32 - 2 ^ 12) : loopDec (fun i => inp (z i)) = mu := by
  funext j
  rw [loopDec_eq, dec_noise mu 6 z N hz (top4 256 _ N S hS htop hB) j, pos6]
  split_ifs with h
  · rfl
  · exact (hmu j (by omega)).symm

/-- twice (xi - o): errors doubled, roundings doubled and centred -/
noncomputable def xi2 (O : Ora Rq) (dk : W) (d : Ix) (G : (Fin 4 → Rq) × (Fin 4 → Rq) × Rq)
    (r s e e1 : Fin 4 → P) (e2 : P) : P :=
  form r s (fun j i => 2 * e j i + (2 * ebZ coq O dk d j i - 1))
    (fun k i => 2 * e1 k i + (2 * euZ coq O dk d G k i - 1))
    (fun i => 2 * e2 i + (2 * evZ coq O dk d G i - 1))

/-- with S the four largest, "their sizes sum to at most B" is Small4 -/
theorem top4_iff (n : ℕ) (B : ℤ) (N : ℕ → ℤ) (S : Finset ℕ) (hn : S ⊆ range n) (hS : S.card = 4)
    (htop : ∀ i ∈ S, ∀ j, j < n → j ∉ S → |N j| ≤ |N i|) : Small4 n B N ↔ ∑ i ∈ S, |N i| ≤ B := by
  refine ⟨fun h => ?_, top4 n B N S hS htop⟩
  obtain ⟨a, U, ha, rfl, hU⟩ := Finset.card_eq_succ.mp hS
  obtain ⟨b, c, d, h1, h2, h3, rfl⟩ := Finset.card_eq_three.mp hU
  have hb : b ∉ ({c, d} : Finset ℕ) := by simp [h1, h2]
  rw [sum_insert ha, sum_insert hb, sum_pair h3]
  simp only [mem_insert, mem_singleton, not_or] at ha
  have := h a b c d (mem_range.mp (hn (by simp))) (mem_range.mp (hn (by simp)))
    (mem_range.mp (hn (by simp))) (mem_range.mp (hn (by simp))) ha.1 ha.2.1 ha.2.2 h1 h2 h3
  linarith

/-- Bad coins (no seed is read) give a signed four-set with <kappa, xi - o> above q - 2^12 - 131586,
given the assumed one-norm bound for r and for s. -/
theorem bad_gives_four (O : Ora Rq) (dk : W) (d : Ix) (G : (Fin 4 → Rq) × (Fin 4 → Rq) × Rq)
    (r s e e1 : Fin 4 → P) (e2 : P)
    (nr : ∑ j, l1 (r j) ≤ 1024 * 31 + 16 * 72) (ns : ∑ k, l1 (s k) ≤ 1024 * 31 + 16 * 72)
    (hb : ¬ Small4 256 (2 ^ 32 - 2 ^ 12) (ext0 (xiZ coq O dk d G r s e e1 e2))) :
    let x := ext0 (xi2 O dk d G r s e e1 e2)
    ∃ i j k l, i < 256 ∧ j < 256 ∧ k < 256 ∧ l < 256 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∃ a b c f : Bool,
        2 * (2 ^ 32 - 2 ^ 12 - 131586) < sg a (x i) + sg b (x j) + sg c (x k) + sg f (x l) :=
  threshold 256 2 (2 ^ 32 - 2 ^ 12) 65793 (by norm_num) _ _ (ext0 (o2 r s))
    (fun i hi => by
      simp only [ext0, dif_pos hi]
      exact ⟨halves _ _ _ _ _ _ _ _ _, (o2_le r s _).trans (by omega)⟩) hb

/-- the same with r and s from the narrow sampler (any tables, any words): no norm hypothesis -/
theorem bad_gives_four_nar (O : Ora Rq) (dk : W) (d : Ix) (G : (Fin 4 → Rq) × (Fin 4 → Rq) × Rq)
    (C1 C2 xr Yr xs Ys : ℕ → ℕ) (e e1 : Fin 4 → P) (e2 : P)
    (hb : ¬ Small4 256 (2 ^ 32 - 2 ^ 12)
      (ext0 (xiZ coq O dk d G (nar C1 C2 xr Yr) (nar C1 C2 xs Ys) e e1 e2))) :
    let x := ext0 (xi2 O dk d G (nar C1 C2 xr Yr) (nar C1 C2 xs Ys) e e1 e2)
    ∃ i j k l, i < 256 ∧ j < 256 ∧ k < 256 ∧ l < 256 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∃ a b c f : Bool,
        2 * (2 ^ 32 - 2 ^ 12 - 131586) < sg a (x i) + sg b (x j) + sg c (x k) + sg f (x l) :=
  bad_gives_four O dk d G _ _ e e1 e2 (nar_l1 _ _ _ _) (nar_l1 _ _ _ _) hb

/-- Any failure of Dec on an honest pair gives a signed four-set with <kappa, xi - o> above
q - 2^12 - 131586, given the assumed one-norm bounds for r and s; 131586 < 2^17.1 below. -/
theorem failure_gives_four (O : Ora Rq) (dk : W) (d : Ix) (mu : Seed) (ad : W) (cx : Ix → Option W)
    (hmu : ∀ j, 247 ≤ j → mu j = false) (r s e e1 : Fin 4 → P) (e2 : P)
    (hs : ∀ k, ofZ coq (s k) = O.S dk k) (he : ∀ j, ofZ coq (e j) = O.E dk d (O.F dk d) j)
    (hr : ∀ j, ofZ coq (r j) = (coins coq O dk d mu ad).1 j)
    (h1 : ∀ k, ofZ coq (e1 k) = (coins coq O dk d mu ad).2.1 k)
    (h2 : ofZ coq e2 = (coins coq O dk d mu ad).2.2)
    (nr : ∑ j, l1 (r j) ≤ 1024 * 31 + 16 * 72) (ns : ∑ k, l1 (s k) ≤ 1024 * 31 + 16 * 72)
    (hf : Dec coq O dk (Enc coq O (Addr coq O dk d) mu ad (cx d)).1 ad cx
      ≠ some (d, mu, (Enc coq O (Addr coq O dk d) mu ad (cx d)).2)) :
    let x := ext0 (xi2 O dk d (coins coq O dk d mu ad) r s e e1 e2)
    ∃ i j k l, i < 256 ∧ j < 256 ∧ k < 256 ∧ l < 256 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∃ a b c f : Bool,
        2 * (2 ^ 32 - 2 ^ 12 - 131586) < sg a (x i) + sg b (x j) + sg c (x k) + sg f (x l) :=
  bad_gives_four O dk d _ r s e e1 e2 nr ns
    (fun hN => hf (good_accepts_Z O dk d mu ad cx hmu r s e e1 e2 hs he hr h1 h2 hN))
theorem digits : (131586 : ℕ) ^ 10 < 2 ^ 171 := by norm_num

#print axioms decoding
#print axioms top4_iff
#print axioms bad_gives_four
#print axioms bad_gives_four_nar
#print axioms failure_gives_four
#print axioms digits
end DiversifiedKem
