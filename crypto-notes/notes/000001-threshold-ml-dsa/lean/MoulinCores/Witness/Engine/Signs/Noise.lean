import MoulinCores.Statement.Joined
import MoulinCores.Witness.Engine.Honest.Batch
import Moulin.Proof.Games.Eng.Draw

/-! # Noise from chains can sum to zero and avoid void terms -/
noncomputable section
namespace MoulinCores.Run.Signs.Noise
open Finset Function Classical Common Moulin.Sampler Shared.Games.Engine

/-! ## The support of a chain -/
theorem two_c_lt {s : ℝ} {K n : ℕ} : 2 * c s K n 1 < 256 ^ n := by
  have a := (zero_mem (s := s) (K := K) (n := n)).1
  have z : 0 < 1 / Z s K := one_div_pos.2 (one_pos.trans_le one_le_Z)
  by_contra h
  rw [Nat.sub_eq_zero_of_le (not_lt.1 h), Nat.cast_zero, zero_div] at a
  exact absurd a (not_le.2 z)
theorem m_pos {k : ℕ} (h : k ≤ 52) : 1 ≤ m 13.2 155 16 k := by
  have one (k : ℕ) : r 13.2 k ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  have z : Z 13.2 155 ≤ 311 := by
    have := sum_le_sum (s := Icc 1 155) fun k _ => one k
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul] at this
    unfold Z; norm_num at this ⊢; linarith
  have low : (1 : ℝ) / 3 ^ 8 ≤ r 13.2 k := by
    have k' : (k : ℝ) ≤ 52 := by exact_mod_cast h
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : Real.exp 8 ≤ 3 ^ 8 := by
      rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    refine le_trans ?_ (Real.exp_le_exp.2 (show (-8 : ℝ) ≤ _ by rw [le_div_iff₀ (by norm_num)]; nlinarith))
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) e
  rw [m, Nat.one_le_floor_iff, le_div_iff₀ (one_pos.trans_le one_le_Z)]
  nlinarith [show (256 : ℝ) ^ 16 ≥ 311 * 3 ^ 8 by norm_num]
theorem mem_draw {z : ℤ} (h : z.natAbs ≤ 52) : z ∈ (draw 13.2 155 16).support := by
  obtain ⟨u, lt, size⟩ : ∃ u, 2 * u + 1 < 256 ^ 16 ∧ sizeOf 13.2 155 16 u = z.natAbs := by
    have top := two_c_lt (s := 13.2) (K := 155) (n := 16)
    have le := c_anti (s := 13.2) (K := 155) (n := 16) (show 1 ≤ z.natAbs + 1 by omega)
    refine ⟨c 13.2 155 16 (z.natAbs + 1), by
      have : (256 : ℕ) ^ 16 = 2 * (128 * 256 ^ 15) := by norm_num
      generalize 128 * 256 ^ 15 = M at this; omega, le_antisymm ?_ ?_⟩
    · by_contra n
      have a := size_high (s := 13.2) (K := 155) (n := 16) (c 13.2 155 16 (z.natAbs + 1)) (by omega)
      exact absurd (c_anti (s := 13.2) (K := 155) (n := 16) (show z.natAbs + 1 ≤ _ by omega)) (not_le.2 a)
    · by_contra n
      have a := size_low (s := 13.2) (K := 155) (n := 16) (c 13.2 155 16 (z.natAbs + 1))
      have b := c_anti (s := 13.2) (K := 155) (n := 16) (show sizeOf 13.2 155 16 (c 13.2 155 16 (z.natAbs + 1)) + 1 ≤ z.natAbs by omega)
      have d := c_succ (s := 13.2) (K := 155) (n := 16) (show z.natAbs ≤ 155 by omega)
      have := m_pos h
      omega
  rw [PMF.mem_support_iff, draw_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have : 0 < #{x ∈ range (256 ^ 16) | signed 13.2 155 16 x = z} := by
    refine card_pos.2 ⟨2 * u + if z < 0 then 1 else 0, mem_filter.2 ⟨mem_range.2 (by split_ifs <;> omega), ?_⟩⟩
    unfold signed
    split_ifs with a b b
    · rw [show (2 * u + 1) / 2 = u by omega, size]; omega
    · omega
    · omega
    · rw [show (2 * u + 0) / 2 = u by omega, size]; omega
  exact div_pos (Nat.cast_pos.2 this) (pow_pos (by norm_num) _)
theorem mem_fold {p : PMF ℤ} (zero : (0 : ℤ) ∈ p.support) (ws : List ℕ) {acc : PMF ℤ} {v : ℤ} (hv : v ∈ acc.support) :
    v ∈ (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc).support ∧ ∀ k ∈ ws, ∀ x ∈ p.support,
      v + k * x ∈ (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc).support := by
  induction ws generalizing acc v with
  | nil => exact ⟨hv, nofun⟩
  | cons a ws ih =>
    have one {x} (hx : x ∈ p.support) : v + a * x ∈ (do let v ← acc; let x ← p; pure (v + a * x) : PMF ℤ).support :=
      (PMF.mem_support_bind_iff ..).2 ⟨v, hv, (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
    have same := one zero
    rw [mul_zero, add_zero] at same
    refine ⟨(ih same).1, fun k hk x hx => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    exacts [(ih (one hx)).1, (ih same).2 k hk x hx]
theorem mem_weight {d : ℕ × ℕ} {i : ℕ} (h : 1 ≤ i ∧ i ≤ d.1) {x : ℤ} (hx : x.natAbs ≤ 52) : (w i : ℤ) * x ∈ (wide d).support := by
  have := (mem_fold (mem_draw (z := 0) (by simp)) (weights d.1 d.2) (acc := pure 0) (v := 0) ((PMF.mem_support_pure_iff ..).2 rfl)).2 (w i)
    (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range'_1.2 (by omega), rfl⟩)) x (mem_draw hx)
  rwa [zero_add] at this
/-- A rounded draw may lie from one below to two above the floor of its centre. -/
theorem exists_rounded {d : ℕ × ℕ} (h : 7 ≤ d.1) (A : ℤ) {δ : ℤ} (lo : -1 ≤ δ) (hi : δ ≤ 2) :
    ∃ e ∈ (wide d).support, (A + e + 2 ^ 16) / 2 ^ 17 = A / 2 ^ 17 + δ := by
  obtain ⟨x, hx, e⟩ : ∃ x : ℤ, x.natAbs ≤ 52 ∧ (A + 13201 * x + 2 ^ 16) / 2 ^ 17 = A / 2 ^ 17 + δ := by
    refine ⟨(δ * 2 ^ 17 - A % 2 ^ 17 - 2 ^ 16 + 13200) / 13201, ?_⟩
    norm_num; omega
  exact ⟨_, mem_weight (i := 6) ⟨by omega, by omega⟩ hx, e⟩

/-! ## One place -/
theorem place {n : ℕ} {ι : Type} (S : Finset ι) (ne : S.Nonempty) (a : ι → ZMod (2 ^ n)) (sum : ∑ j ∈ S, a j = 0) {o : ℤ} (ho : |o| ≤ 1) :
    ∃ δ : ι → ℤ, (∀ j, -1 ≤ δ j ∧ δ j ≤ 2) ∧ ∑ j ∈ S, (((q * (a j).val : ℤ) / 2 ^ n + δ j : ℤ) : Fq) = o := by
  have pos : (0 : ℤ) < 2 ^ n := by positivity
  obtain ⟨k, hk⟩ : ((2 ^ n : ℕ) : ℤ) ∣ ∑ j ∈ S, ((a j).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using sum
  push_cast at hk
  set t : ℤ := q * k - ∑ j ∈ S, (q * (a j).val : ℤ) / 2 ^ n with ht
  have rest : 2 ^ n * t = ∑ j ∈ S, (q * (a j).val : ℤ) % 2 ^ n := by
    rw [ht, mul_sub, mul_sum, mul_left_comm, ← hk, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => (Int.emod_def ..).symm
  have t0 : 0 ≤ t := (mul_nonneg_iff_of_pos_left pos).1 (rest ▸ sum_nonneg fun j _ => Int.emod_nonneg _ pos.ne')
  have t1 : t ≤ #S := le_of_mul_le_mul_left (by
    rw [rest, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun j _ => (Int.emod_lt_of_pos _ pos).le) pos
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq (s := S) (n := t.toNat) (by omega)
  obtain ⟨j₀, h₀⟩ := ne
  have ab := abs_le.1 ho
  refine ⟨fun j => (if j ∈ T then 1 else 0) + if j = j₀ then o else 0, fun j => by dsimp only; split_ifs <;> omega, ?_⟩
  have one : ∑ j ∈ S, (if j ∈ T then (1 : ℤ) else 0) = t := by
    rw [sum_ite_mem, inter_eq_right.2 sub, sum_const, card, nsmul_eq_mul, mul_one]; omega
  rw [← Int.cast_sum, sum_add_distrib, sum_add_distrib, one, sum_ite_eq', if_pos h₀, ht, ← add_assoc, add_sub_cancel,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]

/-! ## Short chains are narrow -/
theorem width_short {d : ℕ × ℕ} (h : d.1 ≤ 6) (last : d.2 ≤ w (d.1 + 1)) : width d ^ 2 ≤ 13.2 ^ 2 * (7 * 90481 ^ 2) := by
  have small (k : ℕ) (hk : k ≤ 7) : w k ≤ 90481 := by interval_cases k <;> decide
  have len : (weights d.1 d.2).length ≤ 7 := by rw [weights, List.length_append, List.length_map, List.length_range']; split <;> simp <;> omega
  have all : ∀ x ∈ (weights d.1 d.2).map fun k : ℕ => (k : ℝ) ^ 2, x ≤ 90481 ^ 2 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have : k ≤ 90481 := by
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
        exact small i (by have := List.mem_range'_1.1 hi; omega)
      · split_ifs at hk
        · cases hk
        · rw [List.mem_singleton.1 hk]; exact last.trans (small _ (by omega))
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast this) 2
  have s := List.sum_le_card_nsmul _ _ all
  rw [List.length_map, nsmul_eq_mul] at s
  have l : ((weights d.1 d.2).length : ℝ) ≤ 7 := by exact_mod_cast len
  rw [width, spread, mul_pow, Real.sq_sqrt (List.sum_nonneg fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; positivity)]
  gcongr
  exact s.trans (by gcongr)
theorem long {p : Profile} {d : Chains} {N : Counts} (h : d.Serve p N) : 7 ≤ d.first.1 := by
  obtain ⟨ok, fit, dev, -⟩ := h
  by_contra c
  have a := width_short (d := d.first) (by omega) fit.1.2.2
  have wd := ok.widths.1
  rw [dev] at wd
  simp only [deviation, Chains.dev] at wd
  have s₁ : (1 : ℝ) ≤ p.sure := by exact_mod_cast le_max_left 1 (p.T - p.f)
  have s₂ : (p.sure : ℝ) ≤ 256 := by
    have := ok.sizes.2.1
    exact_mod_cast (max_le (by omega) (by omega) : p.sure ≤ 256)
  have sm : 0 ≤ smoothing p.k := by unfold smoothing; positivity
  have lo : (32 * 1183 ^ 2 : ℝ) / 256 ≤ (smoothing p.k + 32 * 1183 ^ 2) / p.sure := by gcongr; linarith
  have sq := (Real.sqrt_le_left (le_trans (Real.sqrt_nonneg _) wd)).1 wd
  rw [div_pow] at sq
  have : width d.first ^ 2 / (2 ^ 17) ^ 2 ≤ 13.2 ^ 2 * (7 * 90481 ^ 2) / (2 ^ 17) ^ 2 := by gcongr
  exact absurd (lo.trans (sq.trans this)) (by norm_num)

/-- **The noises.** If the shares sum to zero, the chains can give first parts that sum to zero modulo `q`, and second parts of zeros and ones under which no term is void. -/
theorem noises {p : Profile} {d : Chains} {N : Counts} (h : d.Serve p N) (S : Finset p.Party) (ne : S.Nonempty) (a : p.Party → Vec 5 Short)
    (sum : ∑ j ∈ S, a j = 0) (A : Mat) (b : p.Party → Vec 6 Fq) : ∃ y : p.Party → Pair, (∀ j, y j ∈ (d.draw (a j)).support) ∧
      ∑ j ∈ S, modq (y j).1 = 0 ∧ (∀ j i, (y j).2 i = 0 ∨ (y j).2 i = 1) ∧ ∀ j i, (b j + Common.image A (y j)) i ≠ -1 := by
  choose δ bd e₁ using fun i => place (n := 17) S ne (a · i) ((Finset.sum_apply i S a).symm.trans (congrFun sum i)) (o := 0) (by simp)
  choose e he e₂ using fun j i => exists_rounded (long h) (q * (a j i).val : ℤ) (bd i j).1 (bd i j).2
  obtain ⟨y₁, h₁⟩ : ∃ y₁ : p.Party → Vec 5 ℤ, ∀ j, y₁ j = fun i => (q * (a j i).val + e j i + 2 ^ 16) / 2 ^ 17 := ⟨_, fun _ => rfl⟩
  have one (v : Fq) : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ v + x ≠ -1 := by
    by_cases z : v = -1
    · exact ⟨1, .inr rfl, by rw [z]; decide⟩
    · exact ⟨0, .inl rfl, by simpa using z⟩
  choose y₂ two off using fun j (i : Fin (6 * 256)) => one ((b j + A.app (modq (y₁ j))) i)
  refine ⟨fun j => (y₁ j, y₂ j), fun j => ?_, funext fun i => ?_, fun j i => two j i, fun j i => ?_⟩
  · refine (PMF.mem_support_bind_iff ..).2 ⟨e j, Honest.mem_each (he j), (PMF.mem_support_bind_iff ..).2 ⟨y₂ j, Honest.mem_each fun i => ?_,
      (PMF.mem_support_pure_iff ..).2 (congrArg (·, y₂ j) (h₁ j))⟩⟩
    have := mem_weight (d := d.second) (i := 1) ⟨le_rfl, h.2.1.2.1⟩ (x := y₂ j i) (by rcases two j i with z | z <;> simp [z])
    simpa [w] using this
  · rw [Finset.sum_apply]
    exact (sum_congr rfl fun j _ => congrArg Int.cast ((congrFun (h₁ j) i).trans (e₂ j i))).trans ((e₁ i).trans Int.cast_zero)
  · have := off j i
    rwa [Pi.add_apply, add_assoc] at this

end MoulinCores.Run.Signs.Noise
