import Ml87.Glaze.Centred.Game.Proof.Argument.LiftTools
-- A copy of `Glaze.Centred.Game.Proof.Argument.LiftSound` at the constants of ML-DSA-87.
/-! # A matrix that meets all constraints holds a leaf that meets the relation -/
noncomputable section
namespace Glaze.Game.Argument
open Finset Classical JointTest

theorem lift {x y : ℤ} (h : ((x - y : ℤ) : Score) = 0) (b : -16476570255361 < x - y ∧ x - y < 16476570255361) : x = y :=
  sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h) (abs_lt.2 b))
theorem valMinAbs_mem (x : Score) : -8238285127680 ≤ x.valMinAbs ∧ x.valMinAbs ≤ 8238285127680 := by
  have : x.valMinAbs.natAbs ≤ 8238285127680 := x.natAbs_valMinAbs_le
  omega
theorem valMinAbs_cast {z : ℤ} (h : |z| ≤ 8238285127680) : (z : Score).valMinAbs = z :=
  lift (by simp) (by have := valMinAbs_mem z; have := abs_le.1 h; omega)
theorem val_cast {z : ℤ} (a : 0 ≤ z) (b : z < 16476570255361) : ((z : Score).val : ℤ) = z := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt a b

/-- What the rules say of the least representatives of the entries. -/
structure Ranges (Z : ℕ → ℤ) : Prop where
  small : ∀ n, -8238285127680 ≤ Z n ∧ Z n ≤ 8238285127680
  digit : ∀ n, n < 1088 ∨ 1232 ≤ n ∧ n < 1696 → |Z n| ≤ 4
  bit : ∀ n, 1696 ≤ n → n < 1760 → Z n = 0 ∨ Z n = 1
  off : ∀ u < 32, Z (1760 + u) = 0 ∨ Z (1728 + u) = 1
theorem Rules.ranges {v : ℕ → Score} (h : Rules v) : Ranges fun n => (v n).valMinAbs := by
  have is {x : Score} (z : ℤ) (e : x = z) (b : |z| ≤ 4 := by norm_num) : x.valMinAbs = z := e ▸ valMinAbs_cast (by omega)
  have sq {x : Score} (z : ℤ) (e : x ^ 2 - z ^ 2 = 0) (b : |z| ≤ 4 := by norm_num) : |x.valMinAbs| ≤ 4 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 e) with e | e
    · rwa [is z e b]
    · rwa [is (-z) (by simpa using e) (by rwa [abs_neg]), abs_neg]
  refine ⟨fun n => valMinAbs_mem _, fun n hn => ?_, fun n a b => ?_, fun u hu => ?_⟩
  · have := h.digit n hn
    simp only [mul_eq_zero] at this
    obtain (((e | e) | e) | e) | e := this
    · simp [e]
    · exact sq 1 (by rw [← e]; norm_num)
    · exact sq 2 (by rw [← e]; norm_num)
    · exact sq 3 (by rw [← e]; norm_num)
    · exact sq 4 (by rw [← e]; norm_num)
  · exact (mul_eq_zero.1 (h.bit n a b)).imp (fun e => is 0 (by simpa using e)) fun e => is 1 (by simpa [sub_eq_zero] using e)
  · exact (mul_eq_zero.1 (h.off u hu)).imp (fun e => is 0 (by simpa using e)) fun e => is 1 (by simpa using (sub_eq_zero.1 e).symm)

theorem reach_values : (reach 3 : ℤ) = 364 ∧ (reach 4 : ℤ) = 3280 ∧ (reach 5 : ℤ) = 29524 ∧ (reach 6 : ℤ) = 265720 ∧
    (reach 8 : ℤ) = 21523360 ∧ (reach 10 : ℤ) = 1743392200 := by norm_num [reach]
theorem sum_hot {S : Type} [CommRing S] {J : ℕ → S} {m τ : ℕ} (h : ∀ t < m, J t = if t = τ then 1 else 0) (g : ℕ → S) :
    ∑ t ∈ range m, g t * J t = if τ < m then g τ else 0 := by
  rw [sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht), mul_ite, mul_one, mul_zero], sum_ite_eq']
  simp only [mem_range]
/-- The values that integer entries hold. -/
def entryOf (Z : ℕ → ℤ) : Entry := ⟨fun t => Z (1104 + t), fun t => dir Z t, Z 1088, Z 1089⟩
theorem key_eq (Z : ℕ → ℤ) : keyAt Z = selfAdjoint (entryOf Z).κ := by
  funext t; unfold keyAt selfAdjoint; split_ifs <;> rfl

variable {Z : ℕ → ℤ} (R : Ranges Z)
include R
theorem Ranges.dig_le (n m : ℕ) (a : 1232 ≤ n := by omega) (b : n + m ≤ 1696 := by omega) : -reach m ≤ dig Z n m ∧ dig Z n m ≤ reach m :=
  abs_le.1 (abs_sum_le fun k hk => R.digit _ (by omega))
theorem Ranges.dir_le {t : ℕ} (h : t < 257) : |dir Z t| ≤ 3280 :=
  (abs_sum_le fun k hk => R.digit _ (by omega)).trans_eq reach_values.2.1

variable {ρ : Row} {c : Chal} {Rot : Rotation} {ω : Twist Rot} {lam ℓ : Fin 4 → ℤ} {o : ℤ}
  (L : ∀ l, ((value Z ρ c ω.rounded ω.shift ω.shift' lam o ℓ l : ℤ) : Score) = 0)
include L
theorem short : Short (entryOf Z).κ := fun t => by
  obtain ⟨r3, -, r5, -⟩ := reach_values
  have a := R.small (1104 + t); have e := L (.kappa t)
  show |Z (1104 + t)| ≤ _
  rw [value] at e
  split_ifs at e ⊢ with h
  · have := R.dig_le 1232 5
    rw [lift e (by omega), abs_le]; omega
  · have := R.dig_le (1234 + 3 * t) 3
    rw [lift e (by omega), abs_le]; omega
theorem norm_le : ∑ t, (entryOf Z).a t ^ 2 ≤ 4101 ^ 2 := by
  have a : ∑ t ∈ range 257, dir Z t ^ 2 ≤ 257 * 3280 ^ 2 := by
    simpa using sum_le_card_nsmul (range 257) (fun t => dir Z t ^ 2) (3280 ^ 2) fun t ht =>
      sq_le_sq' (abs_le.1 (R.dir_le (mem_range.1 ht))).1 (abs_le.1 (R.dir_le (mem_range.1 ht))).2
  have b : 0 ≤ ∑ t ∈ range 257, dir Z t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have d := R.dig_le 1632 8
  have r := reach_values.2.2.2.2.1
  have := lift (L .norm) (by omega)
  rw [show ∑ t, (entryOf Z).a t ^ 2 = _ from Fin.sum_univ_eq_sum_range (fun t => dir Z t ^ 2) 257]
  omega
theorem one_hot (b : Bool) : ∃ τ < 32, (∀ t < 32, Z (base b + t) = if t = τ then 1 else 0) ∧
    Z (if b then 1089 else 1088) = ((τ : ZMod 32) - if b then ω.shift' else ω.shift).val := by
  have bit (t) (h : t ∈ range 32) : Z (base b + t) = 0 ∨ Z (base b + t) = 1 := by
    rw [mem_range] at h; apply R.bit <;> (unfold base; split_ifs <;> omega)
  have pos (t) (h : t ∈ range 32) : 0 ≤ Z (base b + t) := by have := bit t h; omega
  have a : ∑ t ∈ range 32, Z (base b + t) ≤ 32 := by
    simpa using sum_le_card_nsmul (range 32) (fun t => Z (base b + t)) 1 fun t h => by have := bit t h; omega
  have a' := sum_nonneg pos
  have e := lift (L (.one b)) (by omega)
  obtain ⟨τ, h, n⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  have hot (t) (ht : t < 32) : Z (base b + t) = if t = τ then 1 else 0 := by
    have := bit τ h; have := pos t (mem_range.2 ht)
    split_ifs with d
    · subst d; omega
    · have := add_le_sum pos (mem_range.2 ht) h d; omega
  refine ⟨τ, mem_range.1 h, hot, ?_⟩
  have i := L (.index b)
  rw [value, sum_hot hot, if_pos (mem_range.1 h)] at i
  have := R.small (if b then 1089 else 1088); have := ((τ : ZMod 32) - if b then ω.shift' else ω.shift).val_lt
  exact (lift i (by omega)).symm
theorem endOf_eq (e : ℕ → ℤ) : endOf Z e = e ((entryOf Z).shell ω) := by
  obtain ⟨τ, h, J, i⟩ := one_hot R L false
  obtain ⟨τ', h', J', i'⟩ := one_hot R L true
  simp only [base, if_true, Bool.false_eq_true, if_false] at J i J' i'
  have off (u) (hu : u < 32) : Z (1760 + u) = Z (1760 + τ') * if u = τ' then 1 else 0 := by
    have := R.off u hu; have := J' u hu
    split_ifs at this ⊢ with d
    · rw [d, mul_one]
    · omega
  have sum (g : ℕ → ℤ) : ∑ u ∈ range 32, g u * Z (1760 + u) = g τ' * Z (1760 + τ') := by
    rw [sum_congr rfl fun u hu => by rw [off u (mem_range.1 hu), ← mul_assoc], sum_hot (fun _ _ => rfl), if_pos h']
  have s := L .split
  have := sum 1
  simp only [Pi.one_apply, one_mul] at this
  have a := R.small (1760 + τ'); have b : Z 1727 = _ := J 31 (by omega)
  rw [value, this] at s
  rw [endOf, sum_hot fun t ht => J t (by omega), sum, lift s (by split_ifs at b <;> omega), b]
  simp only [Entry.shell, entryOf, shell, i, i', Int.cast_natCast, ZMod.natCast_zmod_val, sub_add_cancel, ZMod.val_cast_of_lt h,
    ZMod.val_cast_of_lt h', Int.cast_id]
  split_ifs <;> first | omega | simp
theorem radius_mem : Z 2049 - lowEnd ((entryOf Z).shell ω) ∈ Set.Icc 0 6560 ∧ highEnd ((entryOf Z).shell ω) - Z 2049 ∈ Set.Icc 0 6560 := by
  have a := L (.ends false); have b := L (.ends true)
  simp only [value, endOf_eq R L] at a b
  have := ends_mem (s := (entryOf Z).shell ω) (Prem.shell_lt _ _)
  have := R.dig_le 1640 4; have := R.dig_le 1644 4; have := R.small 2049; have := reach_values.2.1
  have := lift a (by omega); have := lift b (by omega)
  simp only [Set.mem_Icc]; omega

variable (hc : ∀ k, |c k| ≤ 1)
include hc
theorem product_eq (t : Fin 256) : Z (1792 + t) = polyMul (selfAdjoint (entryOf Z).κ) c t := by
  have a := L (.product t)
  simp only [value, key_eq, Int.cast_id] at a
  have := abs_le.1 (abs_polyMul_le (short R L) hc t); have := R.small (1792 + t)
  exact lift a (by omega)
theorem room_eq : 0 ≤ (entryOf Z).room ρ c ∧ ((entryOf Z).room ρ c).sqrt = Z 2048 ∧ len Z ≤ ρ.b ^ 2 := by
  have e : len Z = ρ.b ^ 2 - (entryOf Z).room ρ c + Z 2048 ^ 2 := by
    rw [len, sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun t => Z (1792 + t) ^ 2), Entry.room, sub_sub_cancel]
    simp only [product_eq R L hc]
  have a : ρ.b ^ 2 - (entryOf Z).room ρ c ≤ 256 * 122344 ^ 2 := by
    simpa [Entry.room] using sum_le_card_nsmul univ (fun t => polyMul (selfAdjoint (entryOf Z).κ) c t ^ 2) (122344 ^ 2) fun t _ =>
      sq_le_sq' (abs_le.1 (abs_polyMul_le (short R L) hc t)).1 (abs_le.1 (abs_polyMul_le (short R L) hc t)).2
  have a' : 0 ≤ ρ.b ^ 2 - (entryOf Z).room ρ c := by
    rw [Entry.room, sub_sub_cancel]; exact sum_nonneg fun _ _ => sq_nonneg _
  have := R.dig_le 1648 6; have := R.dig_le 1654 6; have := R.dig_le 1660 6; have := R.small 2048; have := reach_values.2.2.2.1
  have p := lift (L .pad) (by omega)
  have p0 : 0 ≤ Z 2048 := by omega
  have p1 : Z 2048 ^ 2 ≤ 531440 ^ 2 := pow_le_pow_left₀ p0 (by omega) 2
  have p2 := sq_nonneg (Z 2048)
  have b : ρ.b ^ 2 ≤ 65536 ^ 2 := pow_le_pow_left₀ (b_mem ρ).1 (b_mem ρ).2.le 2
  have b' := sq_nonneg ρ.b
  have x := L (.room false); have y := L (.room true)
  simp only [value, Int.cast_id] at x y
  replace x := lift x (by omega)
  replace y := lift y (by omega)
  exact ⟨by omega, sqrt_eq p0 (by omega) (by omega), by omega⟩
theorem top_eq (T : Tame ω.rounded) : (entryOf Z).top ρ ω c = Z 2321 ∧ |Z 2321| ≤ 21523360 := by
  obtain ⟨-, root, le⟩ := room_eq R L hc
  set f : Fin 257 → ℤ := fun i => ∑ t, ω.rounded i t * (entryOf Z).a t with hf
  have tame : ∑ i, f i ^ 2 ≤ (16712 * 4101) ^ 2 := by linarith [T (entryOf Z).a, norm_le R L]
  have rot (i : Fin 257) : Z (2064 + i) = f i := by
    have a := L (.rotate i)
    have fi : |f i| ≤ 16712 * 4101 :=
      abs_le_of_sq_le_sq ((single_le_sum (f := fun i => f i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans tame) (by norm_num)
    have := R.small (2064 + i); have := abs_le.1 fi
    exact lift (y := f i) a (by omega)
  have k (i : Fin 257) : Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint (entryOf Z).κ) c) ((entryOf Z).room ρ c).sqrt i =
      Z (1792 + i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, root]; rfl
    · rw [Fin.snoc_castSucc, ← product_eq R L hc]; rfl
  have inner : |∑ i : Fin 257, Z (1792 + i) * f i| ≤ 2 ^ 16 * (16712 * 4101) := by
    refine abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by norm_num)
    rw [mul_pow, Fin.sum_univ_eq_sum_range (fun t => Z (1792 + t) ^ 2)]
    exact mul_le_mul (le.trans (pow_le_pow_left₀ (b_mem ρ).1 (b_mem ρ).2.le 2)) tame (by positivity) (by norm_num)
  have := R.dig_le 1666 8; have := R.dig_le 1674 6; have := R.small 2321
  obtain ⟨-, -, -, r6, r8, -⟩ := reach_values
  have q := lift (L .quotient) (by omega)
  have x := L .cut
  rw [value, ← Fin.sum_univ_eq_sum_range (fun t => Z (1792 + t) * Z (2064 + t))] at x
  simp only [rot] at x
  rw [abs_le] at inner ⊢
  replace x := lift x (by omega)
  simp only [Entry.top, k]
  show (∑ i : Fin 257, Z (1792 + i) * f i + 265720) / 9 ^ 6 = _ ∧ _
  omega
theorem proves (T : Tame ω.rounded) : (entryOf Z).Proves ρ ω c (Z 2049) (o - Z 1090) := by
  obtain ⟨t, t'⟩ := top_eq R L hc T
  refine ⟨⟨fun t => R.dir_le t.2, short R L, norm_le R L, (room_eq R L hc).1, t ▸ t'⟩, (radius_mem R L).1, (radius_mem R L).2,
    dig Z 1680 10 + 99514690 * Z 1690, ?_, ?_⟩
  · have := R.dig_le 1680 10; have := abs_le.1 (R.digit 1690 (by omega)); have := reach_values.2.2.2.2.2
    rw [abs_le, slack]; omega
  · have := L .score
    rw [value] at this
    rw [t]; push_cast at this ⊢; linear_combination this

omit R L hc
/-- A matrix that meets all constraints holds a leaf that meets the relation. -/
theorem sound {Γ : Setting} (s : FullClaim Γ) (T : Tame s.w.rounded) (hc : ∀ k, |s.c k| ≤ 1) (w : Spot → Score)
    (h : Solves (Γ.row s.size) s.shown w) : (leafOf w).Proves s (w (spot 2049)).val := by
  have R := ((rules_iff w).1 h.1).ranges
  set Z : ℕ → ℤ := fun n => (w (spot n)).valMinAbs with hZ
  have cast (n) : w (spot n) = Z n := (ZMod.coe_valMinAbs _).symm
  have L (l) : ((value Z (Γ.row s.size) s.c s.w.rounded s.w.shift s.w.shift' (fun j => (s.lam j).valMinAbs) s.o.valMinAbs
      (fun j => (s.link j).valMinAbs) l : ℤ) : Score) = 0 := by
    refine (map_value Z (Int.castRingHom Score) ..).trans ?_
    simpa only [eq_intCast, ZMod.coe_valMinAbs, ← cast, eval_form] using h.2 l
  have index (b : Bool) : ((w (spot (if b then 1089 else 1088))).val : ZMod 32) = Z (if b then 1089 else 1088) := by
    obtain ⟨τ, -, -, e⟩ := one_hot R L b
    have := ((τ : ZMod 32) - if b then s.w.shift' else s.w.shift).val_lt
    rw [cast, ← Int.cast_natCast, val_cast (by omega) (by omega)]
  have e : (leafOf w).1 = entryOf Z := by
    simp only [leafOf, entryOf, Entry.mk.injEq]
    refine ⟨rfl, funext fun t => ?_, index false, index true⟩
    rw [← valMinAbs_cast ((R.dir_le t.2).trans (by norm_num))]
    simp only [cast, dir]; push_cast; rfl
  have r : ((w (spot 2049)).val : ℤ) = Z 2049 := by
    have := ends_mem (s := (entryOf Z).shell s.w) (Prem.shell_lt _ _)
    have := (radius_mem R L).1
    rw [Set.mem_Icc] at this
    rw [cast, val_cast (by omega) (by omega)]
  refine ⟨?_, fun j => ?_⟩
  · rw [e, r, show (leafOf w).2.1 = w (spot 1090) from rfl]
    simpa only [ZMod.coe_valMinAbs, ← cast] using proves R L hc T
  · have := h.2 (.link j)
    rw [eval_form, value] at this
    exact sub_eq_zero.1 this

end Glaze.Game.Argument
