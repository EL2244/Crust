import ExactSeeds.Joined.Witness.SetupShort
import ExactSeeds.Prep.Witness.Nine
/-! # The batch among nine holders gives output with high chance -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.Proof.Batch
open scoped ENNReal BigOperators

theorem kept_lines (k : ℕ) (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20) :
    #(@filter _ (fun s : Fq => window k s ≠ 0) (fun _ => propDecidable _) univ) + 1040385 = 8380417 := by
  have e : ∀ s : Fq, window k s ≠ 0 ↔ 2 ^ 20 ≤ s.val + k ∧ s.val + k < 2 ^ 23 := fun s => by
    have : s.val < 8380417 := ZMod.val_lt s
    unfold window; omega
  have c : #{s : Fq | window k s ≠ 0} + 1040385 = 8380417 := by
    simp only [e]; rw [card_shift q k (2 ^ 20) (2 ^ 23) h2 (by show _ ≤ 8380417 + k; omega)]; norm_num
  convert c
theorem lines_short (k n N : ℕ) (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20) (hn : n = 2720) (hN : N = 2048) :
    mean (unif (Fin n → Fq)) (fun s => ind (counted (window k · ≠ 0) s < N)) ≤ 1 / 2 ^ 38 :=
  short_tail (n := n) (N := N) (fun s : Fq => window k s ≠ 0) (ZMod.card q) (kept_lines k h1 h2) (by omega)
    (by rw [hn, hN]; decide +kernel)
theorem digits_short (b n m : ℕ) (hn : n = 2 * m) (hm : m = 26 ∨ m = 34 ∨ m = 15) :
    mean (unif (Fin n → Fp)) (fun s => ind (counted (fun s : Fp => shown b (s.val + 3) ≠ none) s < m)) ≤ 1 / 2 ^ 38 := by
  have e (s : Fp) : shown b (s.val + 3) ≠ none ↔ 64 ≤ s.val + 3 ∧ s.val + 3 < 1024 := by
    have := ZMod.val_lt s
    unfold shown
    split_ifs <;> simp <;> omega
  have c : #{s : Fp | shown b (s.val + 3) ≠ none} + 61 = 1021 := by
    simp only [e]; rw [card_shift 1021 3 64 1024 (by omega) (by omega)]
  exact short_tail _ (ZMod.card 1021) (by convert c) (by omega) (by rw [hn]; rcases hm with rfl | rfl | rfl <;> decide +kernel)
/-- With 2,720 lines for two kept parts and a fresh part, and two lines for each digit, all parts are filled but for `2⁻³⁵`. -/
theorem fills_often {N : ℕ} (G : Batch.Program N) (r : BatchReq N) (k : G.k = 8191) (lines : G.lines r = 2720)
    (parts : 768 * r.kept + 512 * r.fresh = 2048) (digits : ∀ u, G.digits r u = 2 * ((G.lay u.1).slots * made r u.1))
    (slots : ∀ P, (G.lay P).slots * made r P = 26 ∨ (G.lay P).slots * made r P = 34 ∨ (G.lay P).slots * made r P = 15) :
    mean (openings G r) (fun o => ind (¬ ∀ P, ∀ i < made r P, o.Fills G r P i)) ≤ 1 / 2 ^ 35 := by
  refine (short_chance G r).trans ((add_le_add (lines_short _ _ _ k.ge (k.trans_le (by norm_num)) lines parts)
    (sum_le_card_nsmul _ _ (1 / 2 ^ 38) fun u _ => digits_short _ _ _ (digits u) (slots u.1))).trans ?_)
  rw [card_univ, show Fintype.card Use = 6 by decide, nsmul_eq_mul,
    ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_one]
  norm_num
open Prep.Witness in
/-- **The attempt of the first request gives output** but for a chance of `2⁻³⁵` over uniform openings. -/
theorem first_gives (κ : Key) :
    mean (openings κ.design.batch (request false)) (fun o => ind (¬ o.Gives κ.design.batch 0 (request false) .low 0)) ≤
      1 / 2 ^ 35 :=
  (mean_ind_mono _ fun _ _ h fills => h ⟨fills .low 0 Nat.one_pos, fun _ => ⟨fun _ => fills .kept 0 (by decide : 0 < 2),
    fun _ => fills .fresh 0 Nat.one_pos⟩⟩).trans (fills_often _ _ rfl rfl rfl (fun _ => rfl) fun
      | .low => .inl rfl
      | .kept => .inr (.inl rfl)
      | .fresh => .inr (.inr rfl))
end ExactSeeds.Joined.Witness
