import Refine.SeedEngine.Proof.Tree.Base
/-! # The tables of powers are filled -/
noncomputable section
namespace Refine.SeedEngine.Proof.PowerTables
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

theorem get_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · rename_i e; subst e; simp [h]
  · rename_i e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem idx_lt {a b v P : ℕ} (h : a < b) (hv : v < P) : a * P + v < b * P := by
  have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this; omega
theorem shl_spec (W : Words64) (x y : Usize) (hy : y.val < 64) (h : x.val * 2 ^ y.val ≤ Usize.max) :
    x <<< y ⦃ z => z.val = x.val * 2 ^ y.val ⦄ := by
  refine spec_mono (Usize.ShiftLeft_spec x y (by rw [W]; exact hy)) fun z hz => ?_
  rw [hz.1, Nat.shiftLeft_eq]
  refine Nat.mod_eq_of_lt ?_
  have : Usize.max < Usize.size := by
    have := Nat.two_pow_pos Usize.numBits
    simp only [Usize.max, Usize.size] at *
    omega
  omega
theorem max64 (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits]; rw [W]

theorem double_spec (e : alloc.vec.Vec k.K) (power : k.K) (a half : Usize) (h : a.val + 2 * half.val ≤ e.val.length) :
    link.powers.Tables.new_loop0_loop0_loop0 ⟨0#usize, half⟩ e power a half ⦃ r => r.val.length = e.val.length ∧ ∀ j,
      elK r.val[j]! = if a.val + half.val ≤ j ∧ j < a.val + 2 * half.val then elK e.val[j - half.val]! * elK power else elK e.val[j]! ⦄ := by
  unfold link.powers.Tables.new_loop0_loop0_loop0
  refine index_loop _ (fun x (r : alloc.vec.Vec k.K) => r.val.length = e.val.length ∧ ∀ j,
      elK r.val[j]! = if a.val + half.val ≤ j ∧ j < a.val + half.val + x then elK e.val[j - half.val]! * elK power else elK e.val[j]!)
    _ _ _ e (by simp) ⟨rfl, fun j => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro x it it' r hx n ⟨hl, hr⟩
    have := e.property
    simp only [link.powers.Tables.new_loop0_loop0_loop0.body, n, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨k1, h1⟩
    step as ⟨k2, h2⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨y, back, hy, hb⟩
    refine ⟨_, rfl, by simp [hb, hl], fun j => ?_⟩
    have e1 : elK k1 = elK e.val[i.val]! := by
      rw [h1, ← getElem!_pos r.val i.val (by omega), hr, if_neg (by omega)]
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rw [h2, e1, if_pos (by omega)]; congr 3; omega
    · rw [hr]; congr 1; simp only [eq_iff_iff]; omega
  · rintro it it' r n ⟨hl, hr⟩
    simp only [link.powers.Tables.new_loop0_loop0_loop0.body, n, bind_tc_ok]
    refine ⟨_, rfl, hl, fun j => ?_⟩
    rw [hr]; congr 1; simp only [eq_iff_iff]; omega

theorem base_spec (W : Words64) (e : alloc.vec.Vec k.K) (power : k.K) (bits windows width t : Usize) (hw : 0 < width.val)
    (hw' : width.val ≤ 12) (hb : bits.val ≤ windows.val * width.val) (h : (t.val + 1) * windows.val * 2 ^ width.val ≤ e.val.length)
    (one : ∀ w < windows.val, elK e.val[(t.val * windows.val + w) * 2 ^ width.val]! = 1) :
    link.powers.Tables.new_loop0_loop0 ⟨0#usize, bits⟩ windows width e t power ⦃ r => r.val.length = e.val.length ∧
      (∀ j, j < t.val * windows.val * 2 ^ width.val ∨ (t.val + 1) * windows.val * 2 ^ width.val ≤ j → elK r.val[j]! = elK e.val[j]!) ∧
      ∀ w < windows.val, ∀ v < 2 ^ width.val, v * 2 ^ (w * width.val) < 2 ^ bits.val →
        elK r.val[(t.val * windows.val + w) * 2 ^ width.val + v]! = elK power ^ (v * 2 ^ (w * width.val)) ⦄ := by
  unfold link.powers.Tables.new_loop0_loop0
  refine index_loop _ (fun b (s : alloc.vec.Vec k.K × k.K) => elK s.2 = elK power ^ 2 ^ b ∧ s.1.val.length = e.val.length ∧
      (∀ j, j < t.val * windows.val * 2 ^ width.val ∨ (t.val + 1) * windows.val * 2 ^ width.val ≤ j → elK s.1.val[j]! = elK e.val[j]!) ∧
      ∀ w < windows.val, ∀ v < 2 ^ width.val, v * 2 ^ (w * width.val) < 2 ^ b →
        elK s.1.val[(t.val * windows.val + w) * 2 ^ width.val + v]! = elK power ^ (v * 2 ^ (w * width.val)))
    _ _ _ (e, power) (by simp) ⟨by simp, rfl, fun _ _ => rfl, fun w hw v _ hv => ?_⟩ ?_ ?_
  · have : v = 0 := by
      have := Nat.two_pow_pos (w * width.val)
      rcases Nat.eq_zero_or_pos v with e | e
      · exact e
      · have := Nat.mul_pos e this
        simp at hv; omega
    subst this
    simpa using one w hw
  · rintro b it it' ⟨r, p⟩ hx n ⟨hp, hl, hout, hin⟩
    dsimp only at hp hl hout hin
    have he := e.property
    have hP := Nat.two_pow_pos width.val
    have hq : b.val / width.val < windows.val := (Nat.div_lt_iff_lt_mul hw).2 (by omega)
    have hr : b.val % width.val < width.val := Nat.mod_lt _ hw
    have hd : b.val / width.val * width.val + b.val % width.val = b.val := Nat.div_add_mod' _ _
    have hh : 2 * 2 ^ (b.val % width.val) ≤ 2 ^ width.val := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hr
    have h1 : (t.val * windows.val + b.val / width.val + 1) * 2 ^ width.val ≤ (t.val + 1) * windows.val * 2 ^ width.val :=
      Nat.mul_le_mul_right _ (by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hq _)
    have h2 : t.val * windows.val * 2 ^ width.val ≤ (t.val * windows.val + b.val / width.val) * 2 ^ width.val :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have h3 : t.val * windows.val + b.val / width.val + 1 ≤ (t.val * windows.val + b.val / width.val + 1) * 2 ^ width.val :=
      Nat.le_mul_of_pos_right _ hP
    rw [add_mul _ 1, one_mul] at h1 h3
    simp only [link.powers.Tables.new_loop0_loop0.body, n, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2.val = t.val * windows.val + b.val / width.val := by omega
    step with shl_spec W as ⟨a, ha⟩
    step as ⟨i3, hi3⟩
    step with shl_spec W as ⟨half, hhalf⟩
    rw [e2] at ha
    rw [hi3] at hhalf
    have hhalf : half.val = 2 ^ (b.val % width.val) := by simpa using hhalf
    step with double_spec as ⟨r', hl', hr'⟩
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by rw [hp', hp, ← pow_mul, ← pow_succ], hl'.trans hl, fun j hj => ?_, fun w hw v hv hlt => ?_⟩
    · rw [hr', if_neg (by omega), hout j hj]
    · have e2b : 2 ^ b.val = half.val * 2 ^ (b.val / width.val * width.val) := by rw [hhalf, ← pow_add]; congr 1; omega
      rw [hr']
      rcases lt_trichotomy w (b.val / width.val) with c | c | c
      · have := idx_lt (a := t.val * windows.val + w) (b := t.val * windows.val + b.val / width.val) (by omega) hv
        rw [if_neg (by omega)]
        refine hin w hw v hv (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)) ?_)
        rw [← pow_add]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt c)
        rw [Nat.succ_mul] at this; omega
      · subst c
        have hv2 : v < 2 * half.val := by
          rw [pow_succ', e2b, ← mul_assoc] at hlt
          exact Nat.lt_of_mul_lt_mul_right hlt
        split
        · have hm : (v - half.val) * 2 ^ (b.val / width.val * width.val) < 2 ^ b.val := by
            rw [e2b]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          rw [show (t.val * windows.val + b.val / width.val) * 2 ^ width.val + v - half.val =
            (t.val * windows.val + b.val / width.val) * 2 ^ width.val + (v - half.val) by omega, hin _ hw _ (by omega) hm, hp,
            ← pow_add, e2b, ← add_mul]
          congr 2; omega
        · refine hin _ hw v hv ?_
          rw [e2b]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      · have := Nat.mul_le_mul_right (2 ^ width.val)
          (show t.val * windows.val + b.val / width.val + 1 ≤ t.val * windows.val + w by omega)
        rw [add_mul _ 1, one_mul] at this
        rw [if_neg (by omega)]
        refine hin w hw v hv ?_
        have hz : v = 0 := by
          by_contra hz
          have h5 : 2 ^ (w * width.val) ≤ v * 2 ^ (w * width.val) := Nat.le_mul_of_pos_left _ (by omega)
          have h6 : 2 ^ (b.val + 1) ≤ 2 ^ (w * width.val) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt c)
            rw [Nat.succ_mul] at this; omega
          omega
        rw [hz, zero_mul]; exact Nat.two_pow_pos _
  · rintro it it' ⟨r, p⟩ n ⟨hp, hl, hout, hin⟩
    simp only [link.powers.Tables.new_loop0_loop0.body, n, bind_tc_ok]
    exact ⟨_, rfl, hl, hout, hin⟩

theorem bases_spec (W : Words64) (e : alloc.vec.Vec k.K) (bases : Slice k.K) (n bits windows width : Usize) (hw : 0 < width.val)
    (hw' : width.val ≤ 12) (hb : bits.val ≤ windows.val * width.val) (hn : n.val = bases.val.length)
    (h : e.val.length = n.val * windows.val * 2 ^ width.val) (one : ∀ j < e.val.length, elK e.val[j]! = 1) :
    link.powers.Tables.new_loop0 ⟨0#usize, n⟩ bases bits windows width e ⦃ r => r.val.length = e.val.length ∧
      ∀ t < n.val, ∀ w < windows.val, ∀ v < 2 ^ width.val, v * 2 ^ (w * width.val) < 2 ^ bits.val →
        elK r.val[(t * windows.val + w) * 2 ^ width.val + v]! = elK bases.val[t]! ^ (v * 2 ^ (w * width.val)) ⦄ := by
  unfold link.powers.Tables.new_loop0
  refine index_loop _ (fun x (r : alloc.vec.Vec k.K) => r.val.length = e.val.length ∧
      (∀ j, x * windows.val * 2 ^ width.val ≤ j → elK r.val[j]! = elK e.val[j]!) ∧
      ∀ t < x, ∀ w < windows.val, ∀ v < 2 ^ width.val, v * 2 ^ (w * width.val) < 2 ^ bits.val →
        elK r.val[(t * windows.val + w) * 2 ^ width.val + v]! = elK bases.val[t]! ^ (v * 2 ^ (w * width.val)))
    _ _ _ e (by simp) ⟨rfl, fun _ _ => rfl, fun t ht => by simp at ht⟩ ?_ ?_
  · rintro x it it' r hx nx ⟨hl, hout, hin⟩
    have hP := Nat.two_pow_pos width.val
    have h1 : (x.val + 1) * windows.val * 2 ^ width.val ≤ n.val * windows.val * 2 ^ width.val :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)
    simp only [link.powers.Tables.new_loop0.body, nx, bind_tc_ok]
    step as ⟨p, hp⟩
    have hone : ∀ w < windows.val, elK r.val[(x.val * windows.val + w) * 2 ^ width.val]! = 1 := fun w hw => by
      have := idx_lt (a := x.val * windows.val + w) (b := (x.val + 1) * windows.val) (by rw [add_mul, one_mul]; omega) hP
      rw [hout _ (Nat.mul_le_mul_right _ (by omega)), one _ (by omega)]
    step with base_spec W as ⟨r', hl', hout', hin'⟩
    refine ⟨_, rfl, by omega, fun j hj => ?_, fun t ht w hw v hv hlt => ?_⟩
    · have : x.val * windows.val * 2 ^ width.val ≤ (x.val + 1) * windows.val * 2 ^ width.val :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      rw [hout' j (.inr hj), hout j (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with c | rfl
      · have := Nat.mul_le_mul_right windows.val (Nat.succ_le_of_lt c)
        rw [Nat.succ_mul] at this
        rw [hout' _ (.inl (idx_lt (by omega) hv)), hin t c w hw v hv hlt]
      · rw [hin' w hw v hv hlt, hp, getElem!_pos bases.val x.val (by omega)]
  · rintro it it' r nx ⟨hl, hout, hin⟩
    simp only [link.powers.Tables.new_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, hl, hin⟩

theorem newTables_spec (W : Words64) (bases : Slice k.K) (bits numbers : Usize) (hl : bases.val.length ≤ 2 ^ 30)
    (hb : bits.val = 23 ∨ bits.val = 10) :
    link.powers.Tables.new bases bits numbers ⦃ s => Tabled s (elsK bases.val) bits.val ⦄ := by
  have hm := max64 W
  unfold link.powers.Tables.new
  have h0 : (if bits = 23#usize then ok 8192#usize else ok 1024#usize : Result Usize) ⦃ _ => True ⦄ := by split <;> simp
  refine spec_bind h0 fun many _ => ?_
  step as ⟨i, hi⟩
  have h1 : (if numbers < many then ok 1#usize else ok 0#usize : Result Usize) ⦃ r => r.val ≤ 1 ⦄ := by split <;> simp
  refine spec_bind h1 fun i1 hi1 => ?_
  have hi : i.val = (bits.val + 11) / 12 := by simpa using hi
  step as ⟨windows, hwin⟩
  have hw0 : 0 < windows.val := by omega
  step as ⟨width, hwid⟩
  have shape : (bits.val, windows.val, width.val) ∈ [(23, 2, 12), (23, 3, 8), (10, 1, 10), (10, 2, 5)] := by
    have : i1.val = 0 ∨ i1.val = 1 := by omega
    rcases hb with hb | hb <;> rcases this with c | c <;> simp [hwid, hwin, hi, hb, c]
  have facts : 0 < width.val ∧ width.val ≤ 12 ∧ bits.val ≤ windows.val * width.val ∧ windows.val ≤ 3 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at shape
    rcases shape with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
  obtain ⟨f1, f2, f3, f4⟩ := facts
  have g1 : bases.val.length * windows.val ≤ 2 ^ 30 * 3 := Nat.mul_le_mul hl f4
  have g2 : bases.val.length * windows.val * 2 ^ width.val ≤ 2 ^ 30 * 3 * 2 ^ 12 :=
    Nat.mul_le_mul g1 (Nat.pow_le_pow_right (by norm_num) f2)
  step as ⟨i2, hi2⟩
  have hi2 : i2.val = bases.val.length * windows.val := by simpa using hi2
  refine spec_bind (shl_spec W i2 width (by omega) (by rw [hi2]; omega)) fun i3 hi3 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cloneK _)) fun e ⟨he, _⟩ => ?_
  have hlen : e.val.length = bases.val.length * windows.val * 2 ^ width.val := by rw [he, List.length_replicate, hi3, hi2]
  refine spec_bind (bases_spec W e bases _ bits windows width f1 f2 f3 (by simp) (by simpa using hlen) fun j hj => ?_) ?_
  · rw [he] at hj ⊢
    rw [getElem!_pos (List.replicate i3.val k.K.ONE) j hj, List.getElem_replicate, elK_one]
  · rintro r ⟨hr, hin⟩
    simp only [spec_ok]
    refine ⟨shape, by simp [hr, hlen], fun t ht w hw v hv hlt => ?_⟩
    have ht : t < bases.val.length := by simpa using ht
    rw [hin t (by simpa using ht) w hw v hv hlt]
    simp [elsK, getElem!_pos, ht]

end Refine.SeedEngine.Proof.PowerTables
