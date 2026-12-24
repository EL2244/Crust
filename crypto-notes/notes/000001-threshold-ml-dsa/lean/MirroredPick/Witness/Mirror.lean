import MirroredPick.Proof.Mirror
/-! # The mirror at the numbers of a row, and controls

The row is that of `K = 16` on the radices 4, 4: `ϰ = 4`, `n = 13`, `l = 4` and `T = 17`. -/
noncomputable section
namespace MirroredPick.Witness
open Classical Finset Common
open scoped ENNReal

/-- The row. -/
def row16 : Row := ⟨13, 4, 17, 4⟩
/-- A kit whose shift is near the top of the zone. -/
def highKit : Kit := ⟨((524243 * 2 ^ 40 - 1 : ℕ) : ZMod P), 0⟩
/-- A kit whose shift is near the bottom of the zone: sixteen low inputs at their ends. -/
def lowKit : Kit := ⟨0, 524243 * 2 ^ 40⟩
/-- A nonce on the row, with no low inputs in the point. -/
def nonce (L : ℕ → ℕ) (kit : ℕ → Kit) : Nonce := ⟨row16, 4, [4], L, kit, 0⟩

variable {L : ℕ → ℕ} {kit : ℕ → Kit}

theorem K_eq : (nonce L kit).K = 16 := rfl
theorem U_eq : (nonce L kit).U = 524243 * 2 ^ 40 := show row16.U = _ by decide
theorem line_eq : (nonce L kit).line = 524243 * 2 ^ 51 := show row16.line = _ by decide
theorem zone_eq : (nonce L kit).zone = 524243 * 129 * 2 ^ 34 := show row16.zone = _ by decide
theorem c_eq : (nonce L kit).c = 524243 * 129 * 2 ^ 33 := show row16.c = _ by decide
theorem start_eq : (nonce L kit).start = -(524243 * 2 ^ 39) :=
  show (0 : ℕ) - ((row16.T - 1) * (row16.U / 2 ^ (row16.l + 1)) : ℕ) = (_ : ℤ) by decide

theorem ok (h : ∀ i, kit i = highKit ∨ kit i = lowKit) : (nonce L kit).Ok := by
  refine ⟨show row16.Ok by unfold Row.Ok; decide, show 1 ≤ 4 by decide, show ∀ b ∈ [4], 2 ≤ b by decide, fun i => ?_,
    Nat.zero_le _⟩
  show (kit i).s ≤ (row16.T - 1) * (row16.U / 2 ^ row16.l + 2 ^ 34 + 2 ^ 15)
  rcases h i with e | e <;> rw [e] <;> decide

theorem high_ne : highKit.v ≠ -1 := by
  intro c
  have : ((524243 * 2 ^ 40 : ℕ) : ZMod P) = 0 := by
    rw [show 524243 * 2 ^ 40 = 524243 * 2 ^ 40 - 1 + 1 by norm_num, Nat.cast_add, Nat.cast_one]
    exact eq_neg_iff_add_eq_zero.1 c
  exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff ..).1 this)) (by rw [P_eq]; norm_num)

theorem shift_high (a : ℤ) : highKit.shift (nonce L kit).toRow a = 524243 * 129 * 2 ^ 33 - 1 - a := by
  have : highKit.v.val = 524243 * 2 ^ 40 - 1 := ZMod.val_cast_of_lt (by rw [P_eq]; norm_num)
  rw [Kit.shift, this, U_eq, c_eq]
  simp only [highKit]
  omega

theorem shift_low (a : ℤ) : lowKit.shift (nonce L kit).toRow a = 524243 * 129 * 2 ^ 33 - 524243 * 2 ^ 41 - a := by
  rw [Kit.shift, U_eq, c_eq]
  simp only [lowKit, ZMod.val_zero]
  omega

/-- Under the sign 1 a verdict says above exactly past a shift. -/
theorem look_one {ν : Nonce} {u : ℤ} {v} (hv : v ∈ (ν.verdicts 1 u).support) {i : ℕ} (hi : i ≤ ν.K) :
    ∃ a ∈ ((ν.kit i).second ν.toRow (u - ν.S i)).support, (ν.look v i = true ↔ (ν.kit i).Zero ν.toRow (u - ν.S i) a) := by
  have h := each_support hv (Fin.ofNat _ i)
  simp only [Nonce.val_ofNat hi] at h
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 h
  simp only [Units.val_one, one_mul, iff_true] at ha e
  exact ⟨a, ha, by rw [Nonce.look, ← e, decide_eq_true_eq]⟩

theorem look_one' {ν : Nonce} (hν : ν.Ok) {u : ℤ} (hu : u ≤ ν.line + ν.c) (hw : ¬ ν.Wrap u) {v}
    (hv : v ∈ (ν.verdicts 1 u).support) {i : ℕ} (hi : i ≤ ν.K) :
    ∃ a : ℤ, 0 ≤ a ∧ a < 2 ^ 34 ∧ (ν.look v i = true ↔ (ν.kit i).shift ν.toRow a < u - ν.S i) := by
  obtain ⟨a, ha, e⟩ := look_one hv hi
  exact ⟨a, (Kit.second_range ha).1, (Kit.second_range ha).2,
    e.trans (Kit.zero_iff hν.1 (hν.2.2.2.1 i) (Nonce.in_range hν hu hw hi) ha)⟩

theorem game_mem {ν : Nonce} {y : ℤ} (hy : y ∈ (interval 0 (ν.line - 1)).support) {v}
    (hv : v ∈ (ν.verdicts 1 (ν.point 1 y)).support) :
    (ν.point 1 y, search ν.b₁ ν.bs (ν.look v)) ∈ ν.game.support :=
  (PMF.mem_support_bind_iff ..).2 ⟨1, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨y, hy,
    (PMF.mem_support_bind_iff ..).2 ⟨v, hv, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩

theorem not_wrap {u : ℤ} (h : (nonce L kit).S 16 - u ≤ 524243 * 2 ^ 51) : ¬ (nonce L kit).Wrap u := by
  rw [Nonce.Wrap, not_lt, ← Int.cast_sub, range_iff, line_eq, K_eq, show (nonce L kit).ϰ = 4 from rfl]
  push_cast
  omega

theorem S_const (m k : ℕ) : (nonce (fun _ => m) kit).S k = k * m := by simp [Nonce.S, nonce]

/-- Sixteen intervals of `RΛ/32` each, with all shifts near the top of the zone. -/
def even : Nonce := nonce (fun _ => 524243 * 2 ^ 46) fun _ => highKit

/-- The row has `ζ = RΛ/1,016`, rounded. The nonce meets the premises of the equalities, so each challenge has the mass
1/32 and high the mass 1/2. -/
theorem row_met : even.Ok ∧ 1016 * even.zone ≤ even.line ∧ even.line < 1017 * even.zone ∧
    (∀ k ∈ Icc 1 16, even.mass (.pass k) = 1 / 32) ∧ even.mass .high = 1 / 2 := by
  have h : even.Ok := ok fun _ => .inl rfl
  have S : even.S even.K = 524243 * 2 ^ 50 := S_const ..
  obtain ⟨a, b⟩ := (masses even h).2.2 (fun k _ => by show row16.zone < 524243 * 2 ^ 46; decide)
    (by rw [S]; decide)
  refine ⟨h, by decide, by decide, fun k hk => ?_, ?_⟩
  · rw [a k hk, show even.line = 524243 * 2 ^ 51 from line_eq, show even.L k = 524243 * 2 ^ 46 from rfl]; norm_num
  · rw [b, S, show even.line = 524243 * 2 ^ 51 from line_eq]; norm_num

/-- Control: under the sign 1 the first challenge gains at least a cell over its length. -/
theorem one_sign_fails :
    (even.L 1 + even.U : ℝ≥0∞) / even.line ≤
      (even.under 1).toOuterMeasure {z | z.2.1 = .pass 1 ∧ ¬ even.Cross z.1 ∧ ¬ even.Wrap z.1} := by
  have h : even.Ok := ok fun _ => .inl rfl
  have l : even.line = 524243 * 2 ^ 51 := line_eq
  rw [← mean_ind, Nonce.mean_under]
  refine le_trans ?_ (mean_mono _ (g := fun y : ℤ => ind (y < (even.L 1 + even.U : ℕ))) fun y hy => ?_)
  · rw [interval, mean_map', mean_unif, Fintype.card_fin, Nat.sub_add_cancel (by rw [l]; norm_num)]
    simp only [zero_add, Nat.cast_lt, ind, sum_boole, Fin.card_filter_val_lt]
    rw [min_eq_right (by decide), Nat.cast_add]
  by_cases c : y < (even.L 1 + even.U : ℕ)
  swap
  · rw [ind_neg c]; exact zero_le
  rw [ind_pos c]
  refine le_mean _ fun v hv => (ind_pos ?_).ge
  have y0 := (mem_interval.1 hy).1
  have u : even.point 1 y = y + -(524243 * 2 ^ 39) := start_eq ▸ Nonce.point_one y
  rw [show even.L 1 + even.U = 524243 * 2 ^ 46 + 524243 * 2 ^ 40 by decide] at c
  have w : ¬ even.Wrap (even.point 1 y) :=
    not_wrap (by have : even.S 16 = 16 * (524243 * 2 ^ 46 : ℕ) := S_const ..; change even.S 16 - _ ≤ _; omega)
  refine ⟨?_, fun ⟨k, _, c, _⟩ => absurd c (by show ¬ 524243 * 2 ^ 46 ≤ row16.zone; decide), w⟩
  have pat : ∀ i ∈ Icc 1 16, even.look v i = decide (i < 1) := fun i hi => by
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi
    obtain ⟨a, a0, a1, e⟩ := look_one' h (Nonce.point_range h hy).2 w hv i2
    have s : even.S i = i * (524243 * 2 ^ 46 : ℕ) := S_const ..
    have x : (even.kit i).shift even.toRow a = _ := shift_high a
    rw [decide_eq_false (by omega), ← Bool.not_eq_true, e, x, s, u]
    omega
  show (search even.b₁ even.bs (even.look v)).1 = _
  rw [search_congr h.2.2.1 pat]
  exact search_ordered h.2.2.1 (by decide)

/-- The second interval is empty, and the shifts at its ends point apart. -/
def short : Nonce := nonce (fun k => if k = 2 then 0 else 524243 * 2 ^ 46) fun i => if i = 1 then lowKit else highKit

/-- Control: without the clause on Cross an empty interval has mass. -/
theorem cross_needed : short.Ok ∧ short.L 2 = 0 ∧ ∃ z ∈ short.game.support, z.2.1 = .pass 2 ∧ ¬ short.Wrap z.1 := by
  have h : short.Ok := ok fun i => by split_ifs <;> simp
  have hy : (524243 * 2 ^ 46 + 524243 * 2 ^ 39 : ℤ) ∈ (interval 0 (short.line - 1)).support :=
    mem_interval.2 (by decide)
  have u : short.point 1 (524243 * 2 ^ 46 + 524243 * 2 ^ 39) = 524243 * 2 ^ 46 := by decide
  obtain ⟨v, hv⟩ := (short.verdicts 1 (short.point 1 (524243 * 2 ^ 46 + 524243 * 2 ^ 39))).support_nonempty
  have w : ¬ short.Wrap (short.point 1 (524243 * 2 ^ 46 + 524243 * 2 ^ 39)) := not_wrap (by decide)
  have s1 : short.S 1 = 524243 * 2 ^ 46 := by decide
  refine ⟨h, rfl, _, game_mem hy hv, ?_, w⟩
  have pat : ∀ i ∈ Icc 1 16, short.look v i = decide (i < 2) := fun i hi => by
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi
    obtain ⟨a, a0, a1, e⟩ := look_one' h (Nonce.point_range h hy).2 w hv i2
    by_cases c : i = 1
    · subst c
      have x : (short.kit 1).shift short.toRow a = _ := shift_low a
      rw [decide_eq_true (by omega), e, x, s1, u]
      omega
    · have x : (short.kit i).shift short.toRow a = 524243 * 129 * 2 ^ 33 - 1 - a := by
        rw [show short.kit i = highKit from if_neg c]; exact shift_high a
      have := Nonce.S_mono (ν := short) i1
      rw [decide_eq_false (by omega), ← Bool.not_eq_true, e, x, u]
      omega
  show (search short.b₁ short.bs (short.look v)).1 = _
  rw [search_congr h.2.2.1 pat]
  exact search_ordered h.2.2.1 (by decide)

/-- Sixteen intervals of `RΛ/4` each, which fill the whole circle. -/
def long : Nonce := nonce (fun _ => 524243 * 2 ^ 49) fun _ => highKit

/-- Control: without the clause on Wrap a pattern falls out of order. -/
theorem wrap_needed : long.Ok ∧ ∃ z ∈ long.game.support, z.2.1 = .refused ∧ ¬ long.Cross z.1 := by
  have h : long.Ok := ok fun _ => .inl rfl
  have hy : (524243 * 2 ^ 50 : ℤ) ∈ (interval 0 (long.line - 1)).support := mem_interval.2 (by decide)
  have u : long.point 1 (524243 * 2 ^ 50) = 524243 * 2 ^ 50 - 524243 * 2 ^ 39 := by decide
  obtain ⟨v, hv⟩ := (long.verdicts 1 (long.point 1 (524243 * 2 ^ 50))).support_nonempty
  refine ⟨h, _, game_mem hy hv, ?_, fun ⟨k, _, c, _⟩ => absurd c (by show ¬ 524243 * 2 ^ 49 ≤ row16.zone; decide)⟩
  have hκ := h.2.2.2.1 0
  have four : long.look v 4 = false := by
    obtain ⟨a, ha, e⟩ := look_one hv (i := 4) (by decide)
    have x : (long.kit 4).shift long.toRow a = _ := shift_high a
    have s : long.S 4 = 524243 * 2 ^ 51 := by decide
    have := Kit.second_range ha
    rw [← Bool.not_eq_true, e, Kit.zero_iff h.1 (h.2.2.2.1 4) (by rw [s, u]; decide) ha, x, s, u]
    omega
  have twelve : long.look v 12 = true := by
    obtain ⟨a, ha, e⟩ := look_one hv (i := 12) (by decide)
    have s : long.S 12 = 3 * (524243 * 2 ^ 51) := by decide
    rw [s, u] at ha e
    have m (d : ℤ) : highKit.masked long.toRow d = highKit.masked long.toRow (d + P) := by simp [Kit.masked]
    change a ∈ (highKit.second long.toRow _).support at ha
    rw [Kit.second, m] at ha
    have z := (Kit.zero_iff h.1 hκ (by decide) ha).2 (by
      have x : highKit.shift long.toRow a = _ := shift_high a
      have := Kit.second_range ha
      change highKit.shift long.toRow a < _
      rw [x, P_int]; omega)
    rw [e]
    change highKit.Zero long.toRow _ a at z ⊢
    rw [Kit.Zero, if_neg high_ne] at z ⊢
    rwa [m]
  show (level (long.look v) 0 4 4 _).1 = _
  rcases level_cases (long.look v) 0 4 4 _ with e | ⟨j, -, pat, -⟩
  · exact e
  · have a := pat 1 (by decide)
    have b := pat 3 (by decide)
    rw [show 0 + 1 * 4 = 4 from rfl, four] at a
    rw [show 0 + 3 * 4 = 12 from rfl, twelve] at b
    simp only [false_eq_decide_iff, true_eq_decide_iff] at a b
    omega

end MirroredPick.Witness
