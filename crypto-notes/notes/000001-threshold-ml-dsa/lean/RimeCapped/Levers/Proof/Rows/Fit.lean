import RimeCapped.Levers.Proof.Rows.Plan
/-! # Each row meets the premises -/
namespace RimeCapped.Levers.Rows
open Classical Finset Function Real Common Levers.Row Num RimeCapped.Rows

/-- The 256 candidates are distinct if I has 8 places or more. -/
theorem moves_inj {I : Finset Place} (h : 8 ≤ #I) (a : Vec 6 ℤ) : Injective (Levers.moves I a) := fun n n' e => by
  let key (p : Place) := toLex (-|2 * within (a p) - 1|, p)
  have lt {p p'} (hp : p ∈ I) (c : key p < key p') : nearer I a p < nearer I a p' :=
    card_lt_card ⟨fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans c⟩, fun s => by simpa using s (mem_filter.2 ⟨hp, c⟩)⟩
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 8
  swap
  · have big (m : Fin 256) : m.val.testBit i = false := Nat.testBit_lt_two_pow (m.2.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hi) : 2 ^ 8 ≤ _))
    rw [big, big]
  obtain ⟨p, hp, rfl⟩ := surj_on_of_inj_on_of_card_le (s := I) (t := range #I) (fun p _ => nearer I a p)
    (fun p hp => mem_range.2 (card_lt_card (filter_ssubset.2 ⟨p, hp, lt_irrefl _⟩))) (fun p p' hp hp' c => by
      rcases lt_trichotomy (key p) (key p') with l | l | l
      exacts [absurd c (lt hp l).ne, congrArg (fun x => (ofLex x).2) l, absurd c (lt hp' l).ne']) (by simp) i (mem_range.2 (by omega))
  have := congrFun e p
  simp only [Levers.moves, hp, true_and] at this
  have ne : (if 0 < within (a p) then 1 else -1 : ZMod 16) ≠ 0 := by split_ifs <;> decide
  cases c : n.val.testBit (nearer I a p) <;> cases c' : n'.val.testBit (nearer I a p) <;>
    simp only [c, c', Bool.false_eq_true, if_false, if_true] at this
  exacts [rfl, absurd this.symm ne, absurd this ne, rfl]

/-- Plain facts on the integers. -/
theorem plain : ∀ r ∈ rows, (1 ≤ r.ns ∧ r.ns ≤ r.K ∧ r.m ≤ 256 ∧ (r.L.toPNat' * r.L'.toPNat' : ℕ) ∣ 523776 ∧ (r.L0.toPNat' : ℕ) ∣ 523776) ∧
    (0 < r.b1 ∧ 0 < r.bW ∧ r.bW ≤ r.bA ∧ r.bA < r.bB) ∧ (r.f1 ≤ 1024 ∧ r.f2 ≤ 1024) ∧ (0 < r.X1 ∧ 0 < r.X2 ∧ 0 < r.chi ∧ 0 < r.lm) ∧
    (2 ≤ r.picked.R ∧ 4 ≤ r.picked.a ∧ 0 ≤ r.picked.Γ0) ∧ (0 < r.counts.length ∧ r.counts.getD (r.counts.length - 1) 0 = 0) ∧
    (2 ≤ r.m ∧ r.nk ≤ r.ng ∧ r.ng ≤ 2 ^ 12 ∧ (r.ng / r.nk : ℚ) ≤ expDown (r.lm / 2 ^ 16) ∧
      (r.nk < r.ng → 1 < r.nk * (expDown (r.lm / 2 ^ 16) - 1))) := by decide +kernel
theorem piece_widths : ∀ r ∈ rows, ((1 + r.a1 / 2 ^ 15 : ℚ) ≤ r.X1 ∧ (1 + r.a2 / 2 ^ 15 : ℚ) ≤ r.X2) ∧
    (2 ^ 20 / r.X1 + (1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48 : ℚ) < 2 ^ 18 ∧
    (2 ^ 20 / r.X2 + (1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40 : ℚ) < 2 ^ 18 := by decide +kernel
theorem level_mono {ρ : Row} {n : ℕ} (h : ∀ z < n, ρ.level z ≤ ρ.level (z + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ρ.level a ≤ ρ.level b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (h b (by omega))
theorem expDown_lm (r : Ints) : (expDown (r.lm / 2 ^ 16) : ℝ) ≤ exp (r.lm / 2 ^ 16) := by
  have := expDown_le (x := r.lm / 2 ^ 16) (by have : (0 : ℚ) ≤ r.lm / 2 ^ 16 := by positivity
                                              linarith [show (0 : ℚ) < 2 ^ 64 by norm_num])
  push_cast at this; exact this

theorem rowsFit_of (hs : Smooth) (hc : Coarse) (hf : Fine) (hl : Levels) (hk : Costs) : RowsFit := by
  intro r hr t ht n f
  obtain ⟨p1, ⟨v1, v0, v2, v3⟩, ⟨s1, s2⟩, ⟨x1, x2, x3, x4⟩, ⟨o2, o3, o4⟩, ⟨c1, c2⟩, m2, k1, k2, k3, k4⟩ := plain r hr
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := piece_widths r hr
  obtain ⟨g0, k0, -⟩ := counts_pos r hr
  have eg : ((r.row t).g : ℕ) = r.ng := PNat.toPNat'_coe g0
  have ek : ((r.row t).k : ℕ) = r.nk := PNat.toPNat'_coe k0
  have lv := hl r hr t n f
  have v1' : (0 : ℝ) < r.b1 := by exact_mod_cast v1
  have v0' : (0 : ℝ) < r.bW := by exact_mod_cast v0
  have v2' : (r.bW : ℝ) ≤ r.bA := by exact_mod_cast v2
  have v3' : (r.bA : ℝ) < r.bB := by exact_mod_cast v3
  have share {k : ℕ} (h : k ≤ 1024) : (0 : ℝ) ≤ 1 - k / 2 ^ 10 ∧ (1 : ℝ) - k / 2 ^ 10 ≤ 1 := by
    have : (k : ℝ) ≤ 1024 := by exact_mod_cast h
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith
  have x1' : (0 : ℝ) < r.X1 := by exact_mod_cast x1
  have x2' : (0 : ℝ) < r.X2 := by exact_mod_cast x2
  have o1' : (4 : ℝ) ≤ r.picked.a := by exact_mod_cast o3
  have o2' : (2 : ℝ) ≤ r.picked.R := by exact_mod_cast o2
  have M := expDown_lm r
  refine ⟨p1, ⟨⟨?_, le_rfl⟩, ?_, ?_, ?_⟩, hc r hr t, hf r hr t, ⟨share s1, share s2, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨?_, ?_, ?_⟩, ⟨?_, half_pow_le (by norm_num)⟩, ⟨?_, ?_⟩, ?_, ?_, hs r hr t n f⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, (hk r hr t n f).1⟩,
    ⟨sqrt_nonneg _, lv⟩, fun I a => ⟨moves_inj ?_ a, fun _ p hp => if_neg fun c => hp c.1⟩, ⟨?_, eg ▸ k2, ?_, fun c => ?_, ht.share⟩, ht.passes, ht.admits,
    fun x s h => ⟨(ht.check x s h).1, fun z hz => ?_⟩⟩
  · exact div_pos (by positivity) v1'
  · exact div_pos (by positivity) (by linarith)
  · exact div_lt_div_of_pos_left (by positivity) (by linarith) v3'
  · exact div_le_div_of_nonneg_left (by positivity) v0' v2'
  · show (0 : ℝ) ≤ 1 / 4; norm_num
  · intro h; have : (1 / 4 : ℝ) = 0 := h; norm_num at this
  · show (0 : ℝ) < 490; norm_num
  · dsimp only; positivity
  · dsimp only; positivity
  · exact sqrt_pos.2 (by positivity)
  · exact sqrt_pos.2 (by positivity)
  · show (0 : ℝ) < r.chi; exact_mod_cast x3
  · dsimp only; positivity
  · dsimp only; positivity
  · rw [if_neg (by simp)]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact piece_ok x1 w1 (by have := (Rat.cast_lt (K := ℝ)).2 w3; push_cast at this; exact this)
    · exact piece_ok x2 w2 (by have := (Rat.cast_lt (K := ℝ)).2 w4; push_cast at this; exact this)
  · show (0 : ℝ) < 0.14; norm_num
  · show (0.14 : ℝ) < 1; norm_num
  · show (0.14 : ℝ) ≤ 1 - 1 / 4; norm_num
  · exact div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  · show (0 : ℝ) < 1 / 2 ^ 8; norm_num
  · show (1 : ℝ) / 2 ^ 8 < 1; norm_num
  · show (0 : ℝ) < 110; norm_num
  · exact div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  · exact one_lt_exp_iff.2 (div_pos (by exact_mod_cast x4) (by positivity))
  · show (2 : ℝ) ≤ r.picked.a; linarith
  · show (1 : ℝ) < r.picked.R; linarith
  · show (1 : ℝ) < r.picked.a * (1 - 1 / r.picked.R)
    have : (1 : ℝ) / r.picked.R ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) o2'
    nlinarith
  · show (0 : ℝ) ≤ r.picked.Γ0; exact_mod_cast o4
  · show (0 : ℝ) ≤ 1 / 2 ^ 57; norm_num
  · rw [card_places (ρ := r.row t) I]; show 8 ≤ 5 * r.m; omega
  · exact (PNat.coe_le_coe ..).1 (by rw [eg, ek]; exact k1)
  · have := (Rat.cast_le (K := ℝ)).2 k3
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at this
    rw [eg, ek]; exact this.trans M
  · have c' : r.nk < r.ng := by rw [← eg, ← ek]; exact (PNat.coe_lt_coe ..).2 c
    have := (Rat.cast_lt (K := ℝ)).2 (k4 c')
    push_cast at this
    rw [ek]; exact this.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right M 1) (Nat.cast_nonneg _))
  · by_cases hz' : z < r.counts.length
    · exact (ht.check x s h).2 z hz'
    · have k := (ht.check x s h).2 (r.counts.length - 1) (by omega)
      have m := level_mono (n := 40) (fun z hz => (lv z hz).1) (a := r.counts.length - 1) (b := z) (by omega) (le_of_lt hz)
      refine (card_le_card fun i hi => ?_).trans (k.trans ((le_of_eq c2).trans (Nat.zero_le _)))
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact fun y hy => ⟨(hi y hy).1, m.trans_lt (hi y hy).2⟩
end RimeCapped.Levers.Rows
