import Ml87.Glaze.Groups.Proof.Relation.Key
-- A copy of `Ml87.Glaze.Joined.Proof.Relation.Sound` for keys on small groups.
/-! # A matrix that meets all laws and holds a short direction meets the relation -/
noncomputable section
namespace Glaze.Game.Joined.Relation
open Finset JointTest Classical
open Argument (lift)

theorem read_cases {t : Spoken} {v : ℕ → Score} (h : ∀ i : Fin 215, v (603 + i) ^ 2 - v (603 + i) = 0) (i : ℕ) (hi : i < 215) : readBit t v i = 0 ∨ readBit t v i = 1 := by
  have e : v (603 + i) = 0 ∨ v (603 + i) = 1 := bit_cases (h ⟨i, hi⟩)
  unfold readBit
  rcases e with e | e <;> rw [e] <;> cases t.bits _ <;> norm_num
theorem one_hot {J : ℕ → Score} (hb : ∀ i < 63, J i = 0 ∨ J i = 1) (h : ∑ i ∈ range 63, J i - 1 = 0) : ∃ σ < 63, ∀ i < 63, J i = if i = σ then 1 else 0 := by
  have e : ∑ i ∈ range 63, J i = #{i ∈ range 63 | J i = 1} := by
    rw [card_filter]; push_cast
    exact sum_congr rfl fun i hi => by rcases hb i (mem_range.1 hi) with e | e <;> simp [e]
  have c : (#{i ∈ range 63 | J i = 1} : ℤ) = 1 := lift (by push_cast; rw [← e]; exact h) (by
    have := card_filter_le (range 63) (J · = 1); rw [card_range] at this; omega)
  obtain ⟨σ, hσ⟩ := card_eq_one.1 (by exact_mod_cast c)
  have m (i) : i < 63 ∧ J i = 1 ↔ i = σ := by simpa only [mem_filter, mem_range, mem_singleton] using Finset.ext_iff.1 hσ i
  refine ⟨σ, ((m σ).2 rfl).1, fun i hi => ?_⟩
  split_ifs with d
  · exact ((m i).2 d).2
  · exact (hb i hi).resolve_right fun e => d ((m i).1 ⟨hi, e⟩)
theorem cut_eq {v : ℕ → Score} {κ : Fin 128 → ℤ} {c : Chal} {f : Fin 257 → Score} (hk : ∀ j : Fin 128, v j = hat κ j) (dual : ∀ j : Fin 128, v (136 + j) = dualOf c f j) :
    ∑ j ∈ range 128, v j * v (136 + j) = ∑ t, (polyMul (selfAdjoint κ) c t : ℤ) * f t.castSucc := by
  rw [inner_eq, ← Fin.sum_univ_eq_sum_range fun j => v j * v (136 + j)]; simp only [hk, dual, dualOf]

variable {L : Line} {t : Spoken} {v β : ℕ → Score} (bits : ∀ i < 215, β i = 0 ∨ β i = 1)
include bits
theorem ranged_mem (first n : ℕ) (R : ℤ) (h : 0 ≤ R := by norm_num) (a : first + n ≤ 215 := by omega) : ∃ x : ℤ, 0 ≤ x ∧ x ≤ R ∧ weigh β first n R = x :=
  weigh_mem first n h fun i _ => bits _ (by omega)
variable (h : ∀ l, value L t v β l = 0)
include h
theorem shell_eq : ∃ σ < 63, (∀ i < 63, β (17 + i) = if i = σ then 1 else 0) ∧ shell ((v 271).val + t.shown.shifts.1) ((v 134).val + t.shown.shifts.2) = σ := by
  obtain ⟨σ, hσ, hot⟩ := one_hot (J := fun i => β (17 + i)) (fun i _ => bits _ (by omega)) (h .one)
  refine ⟨σ, hσ, hot, ?_⟩
  have back (x : ZMod 32) : ((x.val : Score).val : ZMod 32) = x := by rw [ZMod.val_cast_of_lt (x.val_lt.trans (by norm_num)), ZMod.natCast_zmod_val]
  have top := h .top; have a := h .index; have b := h .index'
  have one := sum_high hσ hot 1
  simp only [Pi.one_apply, one_mul] at one
  rw [value, one, sub_eq_zero] at top
  rw [value, sum_low hot, top, sub_eq_zero] at a
  rw [value, sum_high hσ hot, top, sub_eq_zero] at b
  split_ifs at a b with d
  · rw [mul_zero, add_zero] at a
    rw [← a, back, sub_add_cancel, shell, ZMod.val_cast_of_lt (by omega), if_pos d]
  · rw [zero_add, mul_one] at a; rw [mul_one] at b
    rw [← a, ← b, back, back, sub_add_cancel, sub_add_cancel, shell, if_neg (by decide), ZMod.val_cast_of_lt (by omega)]; omega
theorem radius_mem {σ : ℕ} (hσ : σ < 63) (hot : ∀ i < 63, β (17 + i) = if i = σ then 1 else 0) :
    ((v 133).val : ℤ) - lowEnd σ ∈ Set.Ico 0 (2 ^ 13) ∧ highEnd σ - (v 133).val ∈ Set.Ico 0 (2 ^ 13) := by
  obtain ⟨x, x0, x1, ex⟩ := ranged_mem bits 80 13 (2 ^ 13 - 1)
  obtain ⟨y, y0, y1, ey⟩ := ranged_mem bits 93 13 (2 ^ 13 - 1)
  have a := h (.ends false); have b := h (.ends true)
  rw [value, sum_all hσ hot, ex] at a
  rw [value, sum_all hσ hot, ey] at b
  have e := Argument.ends_mem hσ
  have r : ((v 133).val : ℤ) = lowEnd σ + x := by
    rw [← Argument.val_cast (z := lowEnd σ + x) (by omega) (by omega), show v 133 = (lowEnd σ + x : ℤ) by push_cast; linear_combination a]
  have s : highEnd σ = lowEnd σ + x + y := lift (by push_cast; linear_combination a + b) (by omega)
  simp only [Set.mem_Ico]; omega

variable {e : Entry}
theorem room_eq (row : L ∈ lines) (short : Short e.κ) (hk : ∀ j : Fin 128, v j = hat e.κ j) (hc : ∀ k, |t.shown.pick.2 k| ≤ 1) :
    0 ≤ e.room L t.shown.pick.2 ∧ v 132 = (e.room L t.shown.pick.2).sqrt := by
  obtain ⟨x, x0, x1, ex⟩ := ranged_mem bits 106 17 (2 ^ 17 - 1)
  obtain ⟨y, y0, y1, ey⟩ := ranged_mem bits 123 17 (2 ^ 17 - 1)
  have a := h .pad; have b := h .root
  simp only [value, ex, ey, hk, ← length_eq] at a b
  have top : ∑ k, polyMul (selfAdjoint e.κ) t.shown.pick.2 k ^ 2 ≤ 256 * 122344 ^ 2 := by
    simpa using sum_le_card_nsmul univ (fun k => polyMul (selfAdjoint e.κ) t.shown.pick.2 k ^ 2) (122344 ^ 2) fun k _ =>
      sq_le_sq' (abs_le.1 (Argument.abs_polyMul_le short hc k)).1 (abs_le.1 (Argument.abs_polyMul_le short hc k)).2
  have low : 0 ≤ ∑ k, polyMul (selfAdjoint e.κ) t.shown.pick.2 k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold Entry.room
  generalize ∑ k, polyMul (selfAdjoint e.κ) t.shown.pick.2 k ^ 2 = N at *
  have b2 : L.b ^ 2 ≤ 45200 ^ 2 := pow_le_pow_left₀ (b_mem row).1 (b_mem row).2.le 2
  have b0 := sq_nonneg L.b
  have s2 : (x + y) ^ 2 ≤ 262144 ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have s0 := sq_nonneg (x + y)
  have q : 4 * (L.b ^ 2 - N - x) = (x + y) ^ 2 := lift (by push_cast; linear_combination -4 * a + (2 * v 132 + x + y) * b) (by omega)
  obtain ⟨σ, hσ⟩ : Even (x + y) := ((Int.even_pow (n := 2)).1 ⟨2 * (L.b ^ 2 - N - x), by rw [← q]; ring⟩).1
  have r : L.b ^ 2 - N = σ ^ 2 + x := by rw [hσ] at q; linarith
  have := sq_nonneg σ
  refine ⟨by omega, ?_⟩
  rw [Argument.sqrt_eq (x := σ) (by omega) (by omega) (by omega)]
  refine mul_left_cancel₀ (by exact_mod_cast small_ne (n := 2) (by norm_num) (by norm_num) : (2 : Score) ≠ 0) ?_
  have := congrArg (Int.cast (R := Score)) hσ
  push_cast at this
  linear_combination b + this

variable (hd : e.d ∈ Set.Icc 1 6) (ha : ∀ i : Fin 257, (e.a i : Score) = e.d * v (272 + i)) (len : ∑ i, e.a i ^ 2 < 16476570255361)
include hd ha len
theorem norm_mem : ∑ i, e.a i ^ 2 ∈ Set.Ioc (e.d ^ 2 * (4101 ^ 2 - 2 ^ 17) : ℤ) (e.d ^ 2 * 4101 ^ 2) := by
  obtain ⟨x, x0, x1, ex⟩ := ranged_mem bits 0 17 (2 ^ 17 - 1)
  have a := h .norm
  rw [value, ex] at a
  have p : 0 ≤ ∑ i, e.a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have c : ((∑ i, e.a i ^ 2 - e.d ^ 2 * (4101 ^ 2 - x) : ℤ) : Score) = 0 := by
    push_cast; simp only [ha, mul_pow, ← mul_sum]; linear_combination (e.d : Score) ^ 2 * a
  obtain ⟨d1, d6⟩ : (1 : ℤ) ≤ e.d ∧ (e.d : ℤ) ≤ 6 := by exact_mod_cast hd
  rw [Set.mem_Ioc]
  generalize (e.d : ℤ) = d at *
  interval_cases d <;> (have := lift c (by omega); omega)
theorem top_eq (row : L ∈ lines) {R : Rotation} {w : Twist R} (hO : t.shown.O = w.1.rounded) (T : Tame w.1.rounded) (short : Short e.κ) (hk : ∀ j : Fin 128, v j = hat e.κ j)
    (hc : ∀ k, |t.shown.pick.2 k| ≤ 1) : |e.top L w t.shown.pick.2| ≤ L.N₁ ∧ v 269 = e.top L w t.shown.pick.2 := by
  obtain ⟨room, pad⟩ := room_eq bits h row short hk hc
  obtain ⟨d1, d6⟩ : (1 : ℤ) ≤ e.d ∧ (e.d : ℤ) ≤ 6 := by exact_mod_cast hd
  have N := N₁_mem row
  obtain ⟨x, x0, x1, ex⟩ := ranged_mem bits 162 20 (2 ^ 20 - 1)
  obtain ⟨y, y0, y1, ey⟩ := ranged_mem bits 140 22 (2 * L.N₁) (by omega)
  have a := h .cut; have b := h .quotient
  rw [value, ex, cut_eq hk fun j => sub_eq_zero.1 (h (.dual j)), sub_eq_zero.1 (h .last), pad] at a
  rw [value, ey] at b
  have F (i) : ((∑ l, w.1.rounded i l * e.a l : ℤ) : Score) = e.d * turned v t.shown.O i := by
    simp only [turned, hO, mul_sum, Int.cast_sum, Int.cast_mul, ha, mul_left_comm]
  unfold Entry.top
  set k : Fin 257 → ℤ := Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint e.κ) t.shown.pick.2) (e.room L t.shown.pick.2).sqrt with hk'
  have inner : |∑ i, k i * ∑ l, w.1.rounded i l * e.a l| ≤ 45200 * (8450 * (6 * 4101)) := by
    refine abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by norm_num)
    have n := (norm_mem bits h hd ha len).2
    have : (e.d : ℤ) ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ (by omega) d6 2
    have b2 : L.b ^ 2 ≤ 45200 ^ 2 := pow_le_pow_left₀ (b_mem row).1 (b_mem row).2.le 2
    have root := (Argument.sqrt_mem room).2.1
    rw [mul_pow]
    refine mul_le_mul ?_ (by linarith [T e.a]) (by positivity) (by norm_num)
    rw [Fin.sum_univ_castSucc]
    simp only [hk', Fin.snoc_castSucc, Fin.snoc_last]
    unfold Entry.room at root ⊢
    omega
  have c : ((∑ i, k i * ∑ l, w.1.rounded i l * e.a l - e.d * (2 ^ 20 * (y - L.N₁) + x - 2 ^ 19) : ℤ) : Score) = 0 := by
    rw [Int.cast_sub, Int.cast_sum]
    simp only [Int.cast_mul, F]
    rw [Fin.sum_univ_castSucc]
    simp only [hk', Fin.snoc_castSucc, Fin.snoc_last, mul_left_comm _ (e.d : Score), ← mul_sum]
    generalize Fin.last 256 = z at a ⊢
    push_cast
    linear_combination (e.d : Score) * a + 2 ^ 20 * e.d * b
  have q : (∑ i, k i * ∑ l, w.1.rounded i l * e.a l + 2 ^ 19 * e.d) / (2 ^ 20 * e.d) = y - L.N₁ := by
    rw [abs_le] at inner
    generalize (e.d : ℤ) = d at *
    interval_cases d <;> (have := lift c (by omega); omega)
  simp only [q, abs_le]
  exact ⟨by omega, by push_cast; linear_combination b⟩

omit bits h hd ha len
/-- The first half of the claim. -/
theorem sound {Γ : Setting} (s : FullClaim Γ) (y : Sheet) (on : Γ.line s.row ∈ lines) (T : Tame s.w.1.rounded) (hc : ∀ k, |s.pick.2 k| ≤ 1) (t : Spoken) (w : Spot .block → Score) (x : Leaf)
    (ht : t.shown = s.shown) (h : Solves Γ (κ := .block) t w) (held : Carries y.hat y.ν w) (leaf : leafOf w = some x) (own : y.leaf s.n = some x) :
    y.Proves x s (w (spot 133)).val := by
  rw [solves_iff] at h
  have bits := read_cases (t := t) (v := fun n => w (spot n)) fun i => h (.bit i)
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 leaf
  replace hd : ShortAt (direction w) d := by
    unfold anyOf at hd
    split_ifs at hd with p
    exact Option.some.inj hd ▸ p.choose_spec
  have ha (i : Fin 257) : (numerators (direction w) d i : Score) = d * w (spot (272 + i)) := ZMod.coe_valMinAbs _
  have len : ∑ i, numerators (direction w) d i ^ 2 < 16476570255361 := hd.2
  have norm (κ) := norm_mem (e := ⟨κ, numerators (direction w) d, d, (w (spot 271)).val, (w (spot 134)).val⟩) bits h hd.1 ha len
  refine ⟨own, (norm 0).2.trans_eq (mul_pow ..).symm, funext fun j => ?_, funext fun j => ?_, fun κ short hat => ?_⟩
  · have := h (.link j)
    rw [value, ht, sub_eq_zero] at this
    simpa only [linkOf, FullClaim.shown, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this.symm
  · have := h (.tie j)
    simp only [value, ht, sub_eq_zero, held.1, held.2] at this
    exact this.symm
  · have hk (j : Fin 128) : w (spot j) = Joined.hat κ j := by rw [hat, held.1]
    have c : t.shown.pick.2 = s.pick.2 := by rw [ht]; rfl
    have row : t.shown.row = s.row := by rw [ht]; rfl
    obtain ⟨σ, hσ, hot, shell⟩ := shell_eq bits h
    have rad := radius_mem bits h hσ hot
    set e : Entry := ⟨κ, numerators (direction w) d, d, (w (spot 271)).val, (w (spot 134)).val⟩
    have room := room_eq (e := e) bits h (row ▸ on) short hk (c ▸ hc)
    have top := top_eq (e := e) (w := s.w) bits h hd.1 ha len (row ▸ on) (by rw [ht]; rfl) T short hk (c ▸ hc)
    obtain ⟨z, z0, z1, ez⟩ := ranged_mem bits 182 33 (2 * (Γ.line t.shown.row).slack) (by unfold Line.slack; positivity)
    have score := h .score
    rw [value, ez, top.2] at score
    rw [← shell] at rad
    simp only [ht] at room top rad score z1
    refine ⟨⟨short, hd.1, norm κ, room.1, top.1⟩, rad.1, rad.2, z - (Γ.line s.row).slack, abs_le.2 ⟨by omega, sub_le_iff_le_add.2 (z1.trans_eq (two_mul _))⟩, ?_⟩
    simp only [Entry.score, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [FullClaim.shown] at score
    rw [Fin.val_ofNat]
    linear_combination score

end Glaze.Game.Joined.Relation
