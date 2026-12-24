import RimeCapped.Levers.Proof.Any.Rows.Plan
/-! # Each row meets the premises -/
namespace RimeCapped.Levers.Any.Rows
open Classical Finset Real Common Levers.Row
open RimeCapped.Num
open RimeCapped.Rows (half_pow_le)
open Levers.Rows (level_mono moves_inj expDown_lm)

/-- Plain facts on the integers. -/
theorem plain : ∀ r ∈ rows, (1 ≤ r.ns ∧ r.ns ≤ r.K ∧ r.m ≤ 256 ∧ (r.L.toPNat' * r.L'.toPNat' : ℕ) ∣ 523776 ∧ (r.L0.toPNat' : ℕ) ∣ 523776) ∧
    (0 < r.b1 ∧ 0 < r.bW ∧ r.bW ≤ r.bA ∧ r.bA < r.bB) ∧ (r.f1 ≤ 1024 ∧ r.f2 ≤ 1024) ∧ (0 < r.chi ∧ 0 < r.lm) ∧
    (2 ≤ r.picked.R ∧ 4 ≤ r.picked.a ∧ 0 ≤ r.picked.Γ0) ∧ (0 < r.counts.length ∧ r.counts.getD (r.counts.length - 1) 0 = 0) ∧
    (r.shape.N ≤ 2 ^ 16 ∧ 1 ≤ r.T ∧ r.T < r.shape.N ∧ (r.shape.N - r.T + 1) * (r.shape.N - 1).choose (r.T - 1) ≤ 2 ^ r.shape.ℓ) ∧
    (∀ k ∈ r.shape.sizes.map (·.1), 1 ≤ k ∧ k ≤ r.shape.N - r.T ∧ 0 < (r.shape.sizes.lookup k).elim 0 (·.1)) ∧
    0 < r.shape.gam ∧ 2 ≤ r.m ∧ r.nk ≤ r.ng ∧ r.ng ≤ 2 ^ 12 ∧ (r.ng / r.nk : ℚ) ≤ expDown (r.lm / 2 ^ 16) ∧
      (r.nk < r.ng → 1 < r.nk * (expDown (r.lm / 2 ^ 16) - 1)) := by decide +kernel
theorem precision : ∀ r ∈ rows, 1 / (r.shape.gam / 2 ^ 8 : ℚ) + ∑ k ∈ (r.shape.sizes.map (·.1)).toFinset,
    (((r.shape.N - r.T + 1).choose k : ℕ) / (((r.shape.sizes.lookup k).elim 0 (·.1) : ℕ) / 2 ^ 8) : ℚ) ≤ 1 := by decide +kernel
/-- The conditions on one part, for the variance v, the number a of the test of norms and the budget. -/
def PartOk (r : Ints) (v : ℚ) (a : ℕ) (pool : ℚ) : Prop :=
  1 ≤ r.shape.m0 ∧ 0 ≤ pool ∧ 1 + a / 2 ^ 15 ≤ v ∧ 1 / v + (r.shape.N - r.T + 1 : ℕ) * pool < 2 ^ 18
instance (r : Ints) (v : ℚ) (a : ℕ) (pool : ℚ) : Decidable (PartOk r v a pool) := by unfold PartOk; infer_instance
theorem parts_ok : ∀ r ∈ rows, PartOk r (r.X1 / 2 ^ 20) r.a1 ((1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48) ∧
    PartOk r (r.X2 / 2 ^ 20) r.a2 ((1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40) := by decide +kernel
theorem PartOk.sound {r : Ints} {v : ℚ} {a : ℕ} {pool : ℚ} (h : PartOk r v a pool) {pool' u : ℝ} (e : pool' = pool) (eu : u = v) :
    let m : ℝ := r.shape.m0; let ϑ : ℝ := a / 2 ^ 16 / (m * u)
    (0 < √u ∧ 0 < √(m * u) ∧ 0 ≤ ϑ ∧ √(m * u) ^ 2 = m * √u ^ 2) ∧
    (1 + 2 * ϑ * √(m * u) ^ 2 ≤ 2 ^ 20 * √(m * u) ^ 2 ∧ 1 / √(m * u) ^ 2 + pool' < 2 ^ 18) ∧
    1 + 2 * (ϑ * √(m * u) ^ 2) ≤ √u ^ 2 ∧ 1 / √u ^ 2 + (r.shape.N - r.T + 1 : ℕ) * pool' < 2 ^ 18 := by
  subst eu
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : (1 : ℝ) ≤ r.shape.m0 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ pool := by exact_mod_cast h2
  have h3' : (1 + a / 2 ^ 15 : ℝ) ≤ v := by have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have h4' : (1 / v + (r.shape.N - r.T + 1 : ℕ) * pool : ℝ) < 2 ^ 18 := by exact_mod_cast h4
  have g : (1 : ℝ) ≤ (r.shape.N - r.T + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 _
  intro m ϑ
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have v1 : (1 : ℝ) ≤ v := by linarith
  have mv : (v : ℝ) ≤ m * v := le_mul_of_one_le_left (by linarith) h1'
  have p : (0 : ℝ) < m * v := by linarith
  have k : ϑ * (m * v) = a / 2 ^ 16 := div_mul_cancel₀ _ p.ne'
  have i : 1 / (m * v) ≤ 1 / (v : ℝ) := one_div_le_one_div_of_le (by linarith) mv
  rw [e, sq_sqrt p.le, sq_sqrt (by linarith), mul_assoc, k]
  exact ⟨⟨sqrt_pos.2 (by linarith), sqrt_pos.2 p, div_nonneg (by positivity) p.le, rfl⟩,
    ⟨by linarith, by linarith [le_mul_of_one_le_left h2' g]⟩, by linarith, h4'⟩

variable (hs : Smooth) (hc : Coarse) (hf : Fine) (hl : Levels) (hk : Clip) {r : Ints} (hr : r ∈ rows) {t : Programs r} (ht : t.Sound)
include hr
theorem parts (t : Programs r) : PartOk r (r.X1 / 2 ^ 20) r.a1 ((1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48) ∧
    (r.row t).pool1 = ((1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48 : ℚ) ∧
    PartOk r (r.X2 / 2 ^ 20) r.a2 ((1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40) ∧ (r.row t).pool2 = ((1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40 : ℚ) :=
  ⟨(parts_ok r hr).1, by push_cast; rfl, (parts_ok r hr).2, by push_cast; rfl⟩
theorem variances (t : Programs r) : (0 < (r.row t).V0 ∧ (r.row t).V0 ≤ (r.row t).V1) ∧ 0 < (r.row t).VB ∧ (r.row t).VB < (r.row t).VA ∧ (r.row t).VA ≤ (r.row t).VW := by
  obtain ⟨-, ⟨v1, v0, v2, v3⟩, -⟩ := plain r hr
  have v0' : (0 : ℝ) < r.bW := by exact_mod_cast v0
  have v2' : (r.bW : ℝ) ≤ r.bA := by exact_mod_cast v2
  have v3' : (r.bA : ℝ) < r.bB := by exact_mod_cast v3
  exact ⟨⟨div_pos (by positivity) (by exact_mod_cast v1), le_rfl⟩, div_pos (by positivity) (by linarith), div_lt_div_of_pos_left (by positivity) (by linarith) v3',
    div_le_div_of_nonneg_left (by positivity) v0' v2'⟩
omit hr in
theorem eta_mem (t : Programs r) : 0 ≤ (r.row t).η ∧ (r.row t).η ≤ 1 / 4 ∧ ((r.row t).η = 0 → r.f1 = 1024 ∧ r.f2 = 1024) := by
  show 0 ≤ (if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4 : ℝ) ∧ (if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4 : ℝ) ≤ 1 / 4 ∧
    ((if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4 : ℝ) = 0 → _)
  split_ifs with h
  exacts [⟨le_rfl, by norm_num, fun _ => h⟩, ⟨by norm_num, le_rfl, fun e => by norm_num at e⟩]
include hl ht in
/-- The last level of the check has the count 0, so it bounds the hits at all higher levels. -/
theorem hits (x : Centre) (s) (h : t.check x s) (z : ℕ) (hz : z < 40) :
    #{i | ∀ y ∈ s i, t.admits y.1 y.2 ∧ (r.row t).level z < (r.row t).nu y.1 y.2 x} ≤ (r.row t).count z := by
  obtain ⟨-, -, -, -, -, ⟨c1, c2⟩, -⟩ := plain r hr
  by_cases hz' : z < r.counts.length
  · exact (ht.check x s h).2 z hz'
  have k := (ht.check x s h).2 (r.counts.length - 1) (by omega)
  have m := level_mono (n := 40) (fun z hz => (hl r hr t 0 0 z hz).1) (a := r.counts.length - 1) (b := z) (by omega) hz.le
  refine (card_le_card fun i hi => ?_).trans (k.trans ((le_of_eq c2).trans (Nat.zero_le _)))
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact fun y hy => ⟨(hi y hy).1, m.trans_lt (hi y hy).2⟩

include hs hc hf hl hk ht in
theorem row_fit (n f : ℝ) : Levers.Fit (r.row t) (r.choice n f) := by
  obtain ⟨p1, -, ⟨s1, s2⟩, ⟨x3, x4⟩, ⟨o2, o3, o4⟩, -, -, -, -, m2, k1, k2, k3, k4⟩ := plain r hr
  obtain ⟨g0, k0, -⟩ := counts_pos r hr
  have eg : ((r.row t).g : ℕ) = r.ng := PNat.toPNat'_coe g0
  have ek : ((r.row t).k : ℕ) = r.nk := PNat.toPNat'_coe k0
  have M := expDown_lm r.toInts
  obtain ⟨w1, e1, w2, e2⟩ := parts hr t
  obtain ⟨⟨-, a1, a2, -⟩, a3, -⟩ := w1.sound (u := r.X1 / 2 ^ 20) e1 (by push_cast; rfl)
  obtain ⟨⟨-, b1, b2, -⟩, b3, -⟩ := w2.sound (u := r.X2 / 2 ^ 20) e2 (by push_cast; rfl)
  obtain ⟨η0, η1, η2⟩ := eta_mem t
  obtain ⟨c1, c2, c3⟩ := hc r hr t
  have share {k : ℕ} (h : k ≤ 1024) : (0 : ℝ) ≤ 1 - k / 2 ^ 10 ∧ (1 : ℝ) - k / 2 ^ 10 ≤ 1 := by
    have : (k : ℝ) ≤ 1024 := by exact_mod_cast h
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith
  have o1' : (4 : ℝ) ≤ r.picked.a := by exact_mod_cast o3
  have o2' : (2 : ℝ) ≤ r.picked.R := by exact_mod_cast o2
  refine ⟨p1, variances hr t, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ⟨fun p => c2 p _ le_rfl, c3⟩⟩, hf r hr t,
    ⟨share s1, share s2, η0, fun h => ?_, ?_, ?_, ?_⟩, ⟨a1, b1, ?_, a2, b2, ?_⟩,
    ⟨⟨?_, ?_, ?_⟩, ⟨?_, half_pow_le (by norm_num)⟩, ⟨?_, ?_⟩, ?_, ?_, hs r hr t n f⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, hk r hr t n f⟩,
    ⟨?_, fun z hz => ?_⟩, fun I a => ⟨moves_inj ?_ a, fun _ p hp => if_neg fun c => hp c.1⟩, ⟨?_, eg ▸ k2, ?_, fun c => ?_, ht.share⟩, ht.passes, ht.admits, fun x s h => ⟨(ht.check _ s h).1, fun z hz => ?_⟩⟩
  · simpa only [zero_mul, sub_zero] using c1
  · show (1 - r.f1 / 2 ^ 10 : ℝ) = 0 ∧ (1 - r.f2 / 2 ^ 10 : ℝ) = 0
    rw [(η2 h).1, (η2 h).2]; norm_num
  · show (0 : ℝ) < 490; norm_num
  · rw [e1]; exact_mod_cast w1.2.1
  · rw [e2]; exact_mod_cast w2.2.1
  · show (0 : ℝ) < r.chi; exact_mod_cast x3
  · rw [if_neg Bool.false_ne_true]
    exact List.forall_mem_cons.2 ⟨a3, List.forall_mem_singleton.2 b3⟩
  · show (0 : ℝ) < 0.14; norm_num
  · show (0.14 : ℝ) < 1; norm_num
  · show (0.14 : ℝ) ≤ _; linarith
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
  · show (0 : ℝ) ≤ ite _ _ _
    split_ifs
    exacts [add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), sqrt_nonneg _]
  · obtain ⟨l1, l2, l3, l4⟩ := hl r hr t n f z hz
    exact ⟨l1, l2, l3, l4.trans (half_pow_le (Nat.le_add_right _ _))⟩
  · rw [card_places (ρ := r.row t) I]; show 8 ≤ 5 * r.m; omega
  · exact (PNat.coe_le_coe ..).1 (by rw [eg, ek]; exact k1)
  · have := (Rat.cast_le (K := ℝ)).2 k3
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at this
    rw [eg, ek]; exact le_trans this M
  · have c' : r.nk < r.ng := by rw [← eg, ← ek]; exact (PNat.coe_lt_coe ..).2 c
    have := (Rat.cast_lt (K := ℝ)).2 (k4 c')
    push_cast at this
    rw [ek]; exact lt_of_lt_of_le this (mul_le_mul_of_nonneg_left (sub_le_sub_right M 1) (Nat.cast_nonneg r.nk))
  · convert hits hl hr ht _ s h z hz
    rfl
omit hr

theorem pieces_of {a b c a' b' c' : ℝ} {h k : ℕ} (e : h = k) (p : 1 + 2 * b ≤ a ^ 2 ∧ 1 / a ^ 2 + k * c < 2 ^ 18) (q : 1 + 2 * b' ≤ a' ^ 2 ∧ 1 / a' ^ 2 + k * c' < 2 ^ 18) :
    ∀ x ∈ [(a, b, c), (a', b', c')], 1 + 2 * x.2.1 ≤ x.1 ^ 2 ∧ 1 / x.1 ^ 2 + h * x.2.2 < 2 ^ 18 :=
  e ▸ List.forall_mem_cons.2 ⟨e ▸ p, List.forall_mem_singleton.2 (e ▸ q)⟩
theorem rowsFit_of (hs : Smooth) (hc : Coarse) (hf : Fine) (hl : Levels) (hk : Clip) (hv : Rests) : RowsFit := by
  intro r hr t ht C n f
  obtain ⟨-, -, -, -, -, -, ⟨n1, n2, n3, n4⟩, sz, γ0, -⟩ := plain r hr
  obtain ⟨w1, e1, w2, e2⟩ := parts hr t
  obtain ⟨⟨a1, -, -, a2⟩, -, a3⟩ := w1.sound (u := r.X1 / 2 ^ 20) e1 (by push_cast; rfl)
  obtain ⟨⟨b1, -, -, b2⟩, -, b3⟩ := w2.sound (u := r.X2 / 2 ^ 20) e2 (by push_cast; rfl)
  obtain ⟨η0, -⟩ := eta_mem t
  obtain ⟨-, c2, c3⟩ := hc r hr t
  obtain ⟨-, v1, v2, v3⟩ := variances hr t
  refine ⟨⟨row_fit hs hc hf hl hk hr ht n f, Bool.false_ne_true, ?_, n1⟩, ⟨n2, n3, fun k hk => ?_⟩, ⟨a1, b1, ?_, ?_, fun i S hi => ?_⟩, ?_,
    fun h hh => ?_, ⟨n4, fun z hz => (hl r hr t n f z hz).2.2.2⟩, fun x s h => ⟨(ht.check x s h).1, fun z hz => ?_⟩⟩
  · show (0.14 : ℝ) ≤ 1 / 2; norm_num
  · obtain ⟨k1, k2, k3⟩ := sz k (List.mem_toFinset.1 hk)
    exact ⟨k1, k2, div_pos (Nat.cast_pos.2 k3) (by norm_num)⟩
  · exact div_pos (Nat.cast_pos.2 γ0) (by norm_num)
  · have k := (Rat.cast_le (K := ℝ)).2 (precision r hr)
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sum, Rat.cast_one, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at k
    exact k
  · rw [hv r hr t C i S hi]; exact ⟨a2, b2⟩
  · rw [if_neg Bool.false_ne_true]
    exact pieces_of rfl a3 b3
  · have h1 (p) : (r.row t).byRow (r.row t).VA (r.row t).VW p ≤ h * (r.row t).byRow (r.row t).VA (r.row t).VW p :=
      le_mul_of_one_le_left (by unfold byRow; split_ifs <;> linarith) (by exact_mod_cast (mem_Icc.1 hh).1)
    exact List.forall_mem_cons.2 ⟨⟨fun p => c2 p _ (sub_le_sub (h1 p) ((zero_mul (r.row t).VB).trans_le (mul_nonneg η0 v1.le))), c3⟩,
      List.forall_mem_singleton.2 ⟨fun p => c2 p _ (sub_le_sub_right (h1 p) _), c3⟩⟩
  · convert hits hl hr ht x s h z hz
    rfl
end RimeCapped.Levers.Any.Rows
