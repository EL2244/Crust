import LowerBounds.Aggregate.Proof.Low
/-! # The pass rate, and the chance of a returned value, for a good key and oracle -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000

theorem boxShare_pos : 0 < boxShare :=
  mul_pos (pow_pos (by norm_num) _) (pow_pos (div_pos (by norm_num) (by norm_num [q])) _)

theorem cell_le_box : cellShare ≤ 8 * boxShare := by
  have h : (523777 ^ 1536 * 1048576 ^ 1280 : ℕ) ≤ 8 * (1048183 ^ 1280 * 523383 ^ 1536) := by decide +kernel
  have h' := (Nat.cast_le (α := ℝ)).2 h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  have hq : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos (by norm_num [q]) _
  have h2 : (0 : ℝ) < 1048576 ^ 1280 := pow_pos (by norm_num) _
  rw [cellShare, boxShare, div_pow, div_pow, div_pow, div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ hq (mul_pos h2 hq),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' hq.le

theorem cellShare_le : 2 * cellShare ≤ 1 / 2 ^ 6000 := by
  have h : (2 * 523777 ^ 1536 * 2 ^ 6000 : ℕ) ≤ 8380417 ^ 1536 := by decide +kernel
  have h' := (Nat.cast_le (α := ℝ)).2 h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [cellShare, div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos (by norm_num [q]) _) (pow_pos two_pos _), one_mul]
  exact h'

theorem boxShare_ge : 1953 / 10000 ≤ 2 ^ 6144 * boxShare := by
  have h : (1953 * (1048576 ^ 1280 * 8380417 ^ 1536) : ℕ) ≤ 2 ^ 6144 * (1048183 ^ 1280 * 523383 ^ 1536) * 10000 := by
    decide +kernel
  have h' := (Nat.cast_le (α := ℝ)).2 h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [boxShare, div_pow, div_pow, div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (by norm_num)
    (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num [q]) _))]
  exact h'

theorem card_W1 : (Fintype.card W1 : ℝ) = 2 ^ 6144 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]

theorem Pr_eq_sum {Z T : Type} [Fintype Z] [Fintype T] (f : Z → T) (E : T → Z → Prop) :
    (Pr fun z => E (f z) z) = ∑ x, Pr fun z => f z = x ∧ E x z := by
  simp only [Pr_eq_Ex]
  rw [← Ex_sum]
  congr 1; funext z
  rw [sum_eq_single (f z)]
  · simp
  · exact fun x _ hx => if_neg fun e => hx e.1.symm
  · simp

theorem Signer.rate_eq {K P Y W C S : Type} [Fintype Y] [Fintype W] (G : Signer K P Y W C S) (k : K) (h : W → C) :
    G.rate k h = ∑ x, Pr fun y => G.commit k y = x ∧ (G.respond k y (h x)).isSome :=
  Pr_eq_sum (G.commit k) fun x y => (G.respond k y (h x)).isSome

theorem Signer.Pr_gives {K P Y W C S : Type} [Fintype Y] (G : Signer K P Y W C S) (k : K) (h : W → C) (x : W) :
    (Pr fun y => ∃ s, G.attempt k h y = some s ∧ G.point (G.pub k) s = x) ≤
      Pr fun y => G.commit k y = x ∧ (G.respond k y (h x)).isSome :=
  Pr_mono fun y ⟨s, h1, h2⟩ => by
    have hx : G.commit k y = x := (G.correct k y _ s h1).1.symm.trans h2
    exact ⟨hx, by rw [← hx]; exact Option.isSome_iff_exists.2 ⟨s, h1⟩⟩

theorem signer_commit : signer.commit = commit := by simp only [signer]
theorem signer_respond : signer.respond = respond := by simp only [signer]

/-- A key and an oracle are good if the matrix is regular and `c t₀` is short on average over the values `w₁`. -/
def Good (k : Key) (h : W1 → Seed) : Prop :=
  fine k.A ≤ 1 / 2 ^ 100 ∧ (Ex fun x => load k.t (k.ball (h x))) ≤ 1879 / 1000

theorem err_bounds {k : Key} (hk : fine k.A ≤ 1 / 2 ^ 100) :
    0 ≤ cellShare * fine k.A ∧ cellShare * fine k.A ≤ boxShare / 2 ^ 97 := by
  have h0 := Main.meanFine.1 k.A
  have c0 : 0 ≤ cellShare := pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _
  refine ⟨mul_nonneg c0 h0, (mul_le_mul cell_le_box hk h0 (by linarith [boxShare_pos])).trans (le_of_eq (by ring))⟩

theorem rate_ge {k : Key} {h : W1 → Seed} (g : Good k h) : 2 ^ 6144 * boxShare * (629 / 10000) ≤ signer.rate k h := by
  obtain ⟨e0, e1⟩ := err_bounds g.1
  have e := Signer.rate_eq signer k h
  rw [signer_commit, signer_respond] at e
  have s := sum_le_sum (s := univ) fun x _ => (pass_bounds k (h x) x e0).1
  have a : ∑ x, load k.t (k.ball (h x)) ≤ 1879 / 1000 * 2 ^ 6144 := by
    rw [← card_W1]; exact (div_le_iff₀ (by rw [card_W1]; exact pow_pos two_pos _)).1 g.2
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    card_W1, ← e] at s
  have b := boxShare_pos
  have p : (0 : ℝ) < 2 ^ 6144 := pow_pos two_pos _
  generalize (2 : ℝ) ^ 6144 = n at *
  generalize ∑ x, load k.t (k.ball (h x)) = σ at *
  generalize cellShare * fine k.A = ε at *
  have h1 := mul_le_mul_of_nonneg_left a b.le
  have h2 := mul_le_mul_of_nonneg_left e1 p.le
  have h3 := mul_pos p b
  refine le_trans ?_ s
  norm_num at h2 ⊢
  nlinarith

theorem returns_le {k : Key} {h : W1 → Seed} (g : Good k h) (L : ℕ) (x : W1) : signer.returns L k h x ≤ 1 / 2 ^ 6140 := by
  obtain ⟨e0, e1⟩ := err_bounds g.1
  have b := boxShare_pos
  have p : (0 : ℝ) < 2 ^ 6140 := pow_pos two_pos _
  have hα : 0 < 2 ^ 6144 * boxShare * (629 / 10000) := mul_pos (mul_pos (pow_pos two_pos _) b) (by norm_num)
  have one : (Pr fun y => ∃ s, signer.attempt k h y = some s ∧ signer.point (signer.pub k) s = x) ≤
      boxShare + cellShare * fine k.A := by
    have := Signer.Pr_gives signer k h x
    rw [signer_commit, signer_respond] at this
    exact this.trans (pass_bounds k (h x) x e0).2
  refine (signer.Pr_sign k h _ hα (rate_ge g) one L).trans ?_
  rw [div_le_div_iff₀ hα p, show (2 : ℝ) ^ 6144 = 2 ^ 6140 * 16 by rw [show 6144 = 6140 + 4 from rfl, pow_add]; norm_num]
  generalize (2 : ℝ) ^ 6140 = n at *
  generalize cellShare * fine k.A = ε at *
  have h2 := mul_le_mul_of_nonneg_left e1 p.le
  have h3 := mul_pos p b
  norm_num at h2 ⊢
  nlinarith

theorem rate_ge_82 {k : Key} {h : W1 → Seed} (g : Good k h) : 1 / 82 ≤ signer.rate k h := by
  have := mul_le_mul_of_nonneg_right boxShare_ge (show (0 : ℝ) ≤ 629 / 10000 by norm_num)
  exact le_trans (le_trans (by norm_num) this) (rate_ge g)
end LowerBounds.Aggregate.MLDSA
