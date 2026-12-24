import Refine.RimeEarned.Proof.Pack.Put
/-! # Reading digits in groups -/
noncomputable section
namespace Refine.RimeEarned.Packing
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204
set_option linter.unusedSectionVars false

theorem held_lt {B o c k : ℕ} (h : c + o = 8 * k) : B % 256 ^ k / 2 ^ o < 2 ^ c := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, h, ← pow256]; exact Nat.mod_lt _ (by positivity)
theorem held_low {B o c w k : ℕ} (h : c + o = 8 * k) (hw : w ≤ c) : B % 256 ^ k / 2 ^ o % 2 ^ w = B / 2 ^ o % 2 ^ w := by
  rw [pow256, ← h, add_comm, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw)]
/-- The loop that reads bytes until w bits are held, where o bits are used up. -/
theorem fill_spec (b : Slice U8) (o : ℕ) (held : U128) (cnt i w : Usize) (hw : w.val ≤ 64) (hl : o + w.val ≤ 8 * b.val.length)
    (hh : held.val = number (bytes b.val) % 256 ^ i.val / 2 ^ o) (hc : cnt.val + o = 8 * i.val) (h8 : cnt.val < w.val + 8) :
    pack.take_groups_loop0_loop0 b held cnt i w ⦃ h c j => h.val = number (bytes b.val) % 256 ^ j.val / 2 ^ o ∧
      c.val + o = 8 * j.val ∧ w.val ≤ c.val ∧ c.val < w.val + 8 ⦄ := by
  unfold pack.take_groups_loop0_loop0
  refine loop.spec_decr_nat (fun x => w.val - x.2.1.val) (fun x => x.1.val = number (bytes b.val) % 256 ^ x.2.2.val / 2 ^ o ∧
    x.2.1.val + o = 8 * x.2.2.val ∧ x.2.1.val < w.val + 8) _ _ _ ?_ ⟨hh, hc, h8⟩
  rintro ⟨h, c, j⟩ ⟨hh, hc, h8⟩
  dsimp only at hh hc h8
  simp only [pack.take_groups_loop0_loop0.body]
  split
  · next d =>
    have d : c.val < w.val := d
    have hj : j.val < b.val.length := by omega
    have sm : h.val < 2 ^ c.val := hh ▸ held_lt hc
    step as ⟨x, hx⟩
    step as ⟨x1, h1⟩
    step as ⟨x2, h2⟩
    have xl : x1.val < 2 ^ 8 := by rw [h1]; exact x.hBounds
    have : x1.val * 2 ^ c.val < 2 ^ 8 * 2 ^ 64 :=
      Nat.mul_lt_mul_of_lt_of_le xl (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
    have h2' : x2.val = x1.val * 2 ^ c.val := by
      rw [h2, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
    step as ⟨y, hy⟩
    have hy' : y.val = h.val + x1.val * 2 ^ c.val := by rw [hy]; exact or_shift _ _ sm h2'
    step as ⟨j1, e1⟩
    step as ⟨c1, e2⟩
    have e : ((bytes b.val)[j.val]'(by simpa using hj)).val = x1.val := by rw [h1, hx]; simp [bytes]
    have p : 256 ^ j.val = 2 ^ o * 2 ^ c.val := by rw [pow256, ← hc, add_comm, pow_add]
    have n : y.val = number (bytes b.val) % 256 ^ j1.val / 2 ^ o := by
      rw [e1, number_take _ _ (by simpa using hj), e, hy', hh]
      generalize number (bytes b.val) % 256 ^ j.val = X
      rw [p, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_comm]
    exact ⟨n, by omega, by omega, by omega⟩
  · next d =>
    have d : ¬ c.val < w.val := d
    exact (spec_ok _).2 ⟨hh, hc, by omega, h8⟩
theorem digits_next {M n B a : ℕ} (hg : 0 < group M) : (List.range (group M * a)).map (digit M n B) ++
    split M (size M n a) (field M n B a) = (List.range (group M * a + size M n a)).map (digit M n B) := by
  rw [List.range_add, List.map_append, List.map_map, split]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi : i < group M := (List.mem_range.1 hi).trans_le (min_le_left _ _)
  simp [digit, Nat.mul_add_div hg, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
theorem take_groups_spec (b : Slice U8) (M : U32) (n : Usize) (h : Fit M.val) (hn : n.val ≤ 2 ^ 20) (hb : b.val.length = encLen M.val n.val) :
    pack.take_groups b M n ⦃ r => Gives (nats ·.val = ·) r
      (must .malformed (decode (fun v => v.length = n.val ∧ ∀ x ∈ v, x < M.val) (enc M.val) (bytes b.val))) ⦄ := by
  unfold pack.take_groups
  have h1 := h.1
  have h256 := h.2.1
  have h0 := h.2.2.1
  rw [decode_enc (by omega) h0 (by simpa using hb)]
  refine spec_bind (group_spec M h) fun g hg => ?_
  refine spec_bind (width_spec M g (by omega) (h.pow hg.le)) fun full hf => ?_
  have hB := number_lt (bytes b.val)
  rw [bytes_length] at hB
  rw [encLen_eq] at hb
  refine spec_bind (Pₘ := fun x => x.1.val = number (bytes b.val) / 2 ^ total M.val n.val ∧
    (x.2.1 = true ↔ ∀ a < count M.val n.val, field M.val n.val (number (bytes b.val)) a < M.val ^ size M.val n.val a) ∧
    nats x.2.2.val = dec M.val n.val (number (bytes b.val))) ?_ ?_
  · unfold pack.take_groups_loop0
    refine loop.spec_decr_nat (fun x => n.val - x.2.2.2.2.val.length) (fun x => ∃ a ≤ count M.val n.val,
      nats x.2.2.2.2.val = (List.range (min (group M.val * a) n.val)).map (digit M.val n.val (number (bytes b.val))) ∧
      x.1.val = number (bytes b.val) % 256 ^ x.2.2.1.val / 2 ^ off M.val n.val a ∧ x.2.1.val + off M.val n.val a = 8 * x.2.2.1.val ∧
      x.2.1.val < 8 ∧ (x.2.2.2.1 = true ↔ ∀ a' < a, field M.val n.val (number (bytes b.val)) a' < M.val ^ size M.val n.val a')) _ _ _ ?_
      ⟨0, by simp, by simp [nats], by simp [off, Nat.mod_one], by simp [off], by simp, by simp⟩
    rintro ⟨hd, c, i, fine, o⟩ ⟨a, ha, eo, eh, ec, c8, ef⟩
    dsimp only at eo eh ec c8 ef
    have lo : o.val.length = min (group M.val * a) n.val := by simpa using congrArg List.length eo
    have el : o.len.val = o.val.length := by simp
    simp only [pack.take_groups_loop0.body]
    split
    · next d =>
      have d : o.val.length < n.val := by rw [← el]; exact d
      have d' : group M.val * a < n.val := by omega
      have hs := size_at d'
      have sle : size M.val n.val a ≤ group M.val := min_le_left _ _
      have lt := (lt_count h0).2 d'
      have om := off_mono (M := M.val) (n := n.val) (Nat.succ_le_of_lt lt)
      rw [off_count h0, off] at om
      step as ⟨i2, h2⟩
      refine spec_bind (Pₘ := fun s : Usize => s.val = size M.val n.val a) ?_ fun s hs' => ?_
      · split
        · next d2 => have d2 : g.val < i2.val := d2
                     refine (spec_ok _).2 ?_; unfold size; omega
        · next d2 => have d2 : ¬ g.val < i2.val := d2
                     step as ⟨e, he⟩; unfold size; omega
      refine spec_bind (Pₘ := fun w : Usize => w.val = bits M.val (size M.val n.val a)) ?_ fun w hw => ?_
      · split
        · next d2 => refine (spec_ok _).2 ?_; rw [hf, ← d2, hs']
        · exact spec_mono (width_spec M s (by omega) (hs' ▸ h.pow sle)) fun r hr => by rw [hr, hs']
      have w64 := h.bits sle
      step with fill_spec b (off M.val n.val a) hd c i w (by omega) (by omega) eh ec (by omega) as ⟨h1, c1, i1, e1, e2, e3, e4⟩
      step as ⟨i3, h3⟩
      have pw : 2 ^ w.val ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3' : i3.val = 2 ^ w.val := by
        rw [h3, Nat.shiftLeft_eq]; simp only [one_mul]
        exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
      have : 0 < 2 ^ w.val := by positivity
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have h5' : i5.val = field M.val n.val (number (bytes b.val)) a := by
        rw [h5]; refine (Scalar.and_low (k := w.val) (by omega)).trans ?_
        rw [e1, held_low e2 e3, field, hw]
      have fl : i5.val < 2 ^ 64 := by rw [h5', field, ← hw]; exact (Nat.mod_lt _ this).trans_le pw
      step as ⟨i6, h6⟩
      have h6' : i6.val = i5.val := by rw [h6, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt fl
      step with split_group_spec i6 M s o (by omega) (by simp only [alloc.vec.Vec.length]; omega) as ⟨b1, o1, f1, f2⟩
      step as ⟨h2, e5⟩
      step as ⟨c2, e6⟩
      have lo1 : o1.val.length = o.val.length + s.val := by simpa [split] using congrArg List.length f2
      have : 0 < size M.val n.val a := by unfold size; omega
      refine ⟨⟨a + 1, by omega, ?_, ?_, by rw [off]; omega, by omega, ?_⟩, by omega⟩
      · rw [f2, eo, h6', h5', hs', ← hs, min_eq_left d'.le, digits_next h0]
      · rw [e5, e1, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, off, hw]
      · rw [Bool.and_eq_true, ef, f1, h6', h5', hs', Nat.forall_lt_succ_right]
    · next d =>
      have d : ¬ o.val.length < n.val := by rw [← el]; exact d
      obtain rfl := at_count h0 ha (by omega)
      rw [off_count h0] at eh ec
      refine (spec_ok _).2 ⟨?_, ef, ?_⟩
      · show hd.val = _
        rw [eh, show i.val = b.val.length by omega, Nat.mod_eq_of_lt hB]
      · show nats o.val = _
        rw [eo, show min (group M.val * count M.val n.val) n.val = n.val by omega, dec]
  · rintro ⟨hd, fine, o⟩ ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    show (if fine = true then _ else _) ⦃ _ ⦄
    have z : hd = 0#u128 ↔ number (bytes b.val) / 2 ^ total M.val n.val = 0 := by rw [← e1]; scalar_tac
    unfold Good
    split
    · next f =>
      split
      · next d => rw [if_pos ⟨e2.1 f, z.1 d⟩]; exact (spec_ok _).2 e3
      · next d => rw [if_neg fun c => d (z.2 c.2)]; exact (spec_ok _).2 rfl
    · next f => rw [if_neg fun c => f (e2.2 c.1)]; exact (spec_ok _).2 rfl
end Refine.RimeEarned.Packing
