import MoulinTables.Witness.Engine.Top.World
import Moulin.Proof.Games.Eng.Draw

/-! # Noise from long chains can cancel -/
noncomputable section
namespace MoulinTables.Top
open Finset Function Classical Common Moulin.Sampler Shared.Games.Engine
open MoulinCores (width)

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
theorem mem_wide {d : ℕ × ℕ} (h : 7 ≤ d.1) {x : ℤ} (hx : x.natAbs ≤ 52) : 13201 * x ∈ (wide d).support := by
  have := (mem_fold (mem_draw (z := 0) (by simp)) (weights d.1 d.2) (acc := pure 0) (v := 0) ((PMF.mem_support_pure_iff ..).2 rfl)).2 13201
    (List.mem_append_left _ (List.mem_map.2 ⟨6, List.mem_range'_1.2 (by omega), by decide⟩)) x (mem_draw hx)
  rwa [zero_add] at this
/-- A draw may lie from one below to two above the floor of its centre. -/
theorem mem_rounded {n : ℕ} (hn : n = 16 ∨ n = 17 ∨ n = 18) {d : ℕ × ℕ} (h : 7 ≤ d.1) (a : ℕ) {δ : ℤ} (lo : -1 ≤ δ) (hi : δ ≤ 2) :
    (q * a : ℤ) / 2 ^ n + δ ∈ (rounded n d a).support := by
  have key (A : ℤ) : ∃ x : ℤ, x.natAbs ≤ 52 ∧ (A + 13201 * x + 2 ^ (n - 1)) / 2 ^ n = A / 2 ^ n + δ := by
    refine ⟨(δ * 2 ^ n - A % 2 ^ n - 2 ^ (n - 1) + 13200) / 13201, ?_⟩
    rcases hn with rfl | rfl | rfl <;> norm_num <;> omega
  obtain ⟨x, hx, e⟩ := key (q * a)
  exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_wide h hx, e⟩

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

theorem mem_each {α : Type} {m : ℕ} {l : Fin m → PMF α} {x : Fin m → α} (h : ∀ i, x i ∈ (l i).support) : x ∈ (each m l).support := by
  induction m with
  | zero => exact (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim ..)
  | succ m ih =>
    rw [each_succ]
    exact (PMF.mem_support_bind_iff ..).2 ⟨x 0, h 0, (PMF.mem_support_bind_iff ..).2 ⟨Fin.tail x, ih fun i => h i.succ,
      (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail x).symm⟩⟩

theorem cancels : Cancels := by
  intro n d ι wide narrow a₁ a₂ o hn ho l₁ l₂ h₁ h₂
  choose δ₁ b₁ e₁ using fun i => place (wide i) (h₁ i).1 (a₁ · i) (h₁ i).2 (ho i)
  choose δ₂ b₂ e₂ using fun i => place (narrow i) (h₂ i).1 (a₂ · i) (h₂ i).2 (o := 0) (by simp)
  refine ⟨fun j => (fun i => (q * (a₁ j i).val : ℤ) / 2 ^ n + δ₁ i j, fun i => (q * (a₂ j i).val : ℤ) / 2 ^ (n - 1) + δ₂ i j), fun j => ?_, e₁,
    fun i => (e₂ i).trans Int.cast_zero⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun i => mem_rounded (by omega) l₁ _ (b₁ i j).1 (b₁ i j).2,
    (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun i => mem_rounded (by omega) l₂ _ (b₂ i j).1 (b₂ i j).2, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩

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
theorem long : Long := by
  intro n d m₁ m₂ hn fit b₁ b₂ h₁ h₂
  have one {e : ℕ × ℕ} {k m : ℕ} (hk : 16 ≤ k) (hm : m ≤ 256) (last : e.2 ≤ w (e.1 + 1)) (h : (1200 : ℝ) ^ 2 ≤ m * (width e / 2 ^ k) ^ 2) : 7 ≤ e.1 := by
    by_contra c
    have a := width_short (by omega) last
    have m' : (m : ℝ) ≤ 256 := by exact_mod_cast hm
    have p : (2 : ℝ) ^ 16 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
    have : (m : ℝ) * (width e / 2 ^ k) ^ 2 ≤ 256 * (13.2 ^ 2 * (7 * 90481 ^ 2) / (2 ^ 16) ^ 2) := by rw [div_pow]; gcongr
    exact absurd (h.trans this) (by norm_num)
  exact ⟨one (k := n) (by omega) b₁ fit.1.2.2 (le_trans (by norm_num) h₁), one (k := n - 1) (by omega) b₂ fit.2.2.2 h₂⟩

end MoulinTables.Top
