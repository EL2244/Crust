import Refine.SeedEngine.Proof.Draw.TensBase
import Refine.SeedEngine.Proof.Draw.Spread
/-! # Sums by weight join the wide sums -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The 16 bits of x from bit shift on. -/
def half (x : U32) (shift : ℕ) : ℕ := x.val / 2 ^ shift % 2 ^ 16

theorem add_half_spec (target : Slice U64) (src : Slice U32) (shift : Usize) (weight : U32) (hl : target.val.length ≤ src.val.length)
    (hs : shift.val ≤ 16) (hw : weight.val < 2 ^ 10) (hb : ∀ i < target.val.length, (target.val[i]!).val < 2 ^ 63) :
    draw.tens.add_half target src shift weight ⦃ r => r.val.length = target.val.length ∧
      ∀ i < target.val.length, (r.val[i]!).val = (target.val[i]!).val + half src.val[i]! shift.val * weight.val ⦄ := by
  unfold draw.tens.add_half draw.tens.add_half_loop
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = target.val.length ∧ ∀ i < target.val.length,
    (r.val[i]!).val = (target.val[i]!).val + if i < k then half src.val[i]! shift.val * weight.val else 0) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨p1, p2⟩
    have hj : j.val < target.val.length := by simpa using hj
    simp only [draw.tens.add_half_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec x j (by omega) as ⟨i1, e1⟩
    step with Residue.slice_at_spec src j (by omega) as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨y, e8⟩
    have h4 : i4.val = half src.val[j.val]! shift.val := by
      rw [e4, UScalar.val_and, e3, e2, half, Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
    have l4 : i4.val < 2 ^ 16 := h4 ▸ Nat.mod_lt _ (by norm_num)
    have l5 : i4.val * weight.val < 2 ^ 16 * 2 ^ 10 := Nat.mul_lt_mul'' l4 hw
    have h5 : i5.val = i4.val * weight.val := by
      rw [e5, core.num.U32.wrapping_mul_val_eq, UScalar.size, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
    have h1 := p2 _ hj
    rw [if_neg (Nat.lt_irrefl _), add_zero, ← e1] at h1
    have := hb _ hj
    have h7 : i7.val = i1.val + i4.val * weight.val := by
      rw [e7, core.num.U64.wrapping_add_val_eq, e6, U32.cast_U64_val_eq, h5, UScalar.size,
        Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
    refine ⟨_, rfl, by simp [e8, p1], fun i hi => ?_⟩
    by_cases c : i = j.val
    · subst c
      rw [show y.val[j.val]! = i7 by rw [e8]; simp_lists, h7, h1, h4, if_pos (by omega)]
    · rw [show y.val[i]! = x.val[i]! by rw [e8]; simp_lists, p2 i hi]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' x e ⟨p1, p2⟩
    simp only [draw.tens.add_half_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, p1, fun i hi => ?_⟩
    rw [p2 i hi, if_pos (by simpa using hi)]

/-- A loan of count places from place a on, and its end after d was added. -/
theorem loan {wide s s1 : Slice U64} {back back1 : Slice U64 → Slice U64} {a count : ℕ} (ha : a + count ≤ wide.val.length)
    (g1 : s.val = wide.val.drop a) (g3 : ∀ s', (back s').val = wide.val.setSlice! a s'.val) (k1 : s1.val = List.slice 0 count s.val)
    (k3 : ∀ s', (back1 s').val = s.val.setSlice! 0 s'.val) : s1.val.length = count ∧ (∀ i < count, s1.val[i]! = wide.val[a + i]!) ∧
      ∀ {s2 : Slice U64} {d : ℕ → ℕ}, s2.val.length = s1.val.length → (∀ i < s1.val.length, (s2.val[i]!).val = (s1.val[i]!).val + d i) →
        (back (back1 s2)).val.length = wide.val.length ∧
          ∀ n, ((back (back1 s2)).val[n]!).val = (wide.val[n]!).val + if a ≤ n ∧ n < a + count then d (n - a) else 0 := by
  have g2 : s.val.length = wide.val.length - a := by rw [g1, List.length_drop]
  have k2 : s1.val.length = count := by rw [k1]; simp [List.slice]; omega
  have get : ∀ i < count, s1.val[i]! = wide.val[a + i]! := fun i hi => by
    rw [k1, List.getElem!_slice _ _ _ _ (by omega), g1, List.getElem!_drop, Nat.zero_add]
  refine ⟨k2, get, fun {s2 d} m1 m2 => ⟨by rw [g3, List.length_setSlice!], fun n => ?_⟩⟩
  have lb : (back1 s2).val.length = s.val.length := by rw [k3, List.length_setSlice!]
  rw [g3]
  by_cases c : n < a
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, if_neg (by omega), add_zero]
  by_cases d : n < wide.val.length
  swap
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), if_neg (by omega), add_zero]
  rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), k3]
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, m2 _ (by omega), get _ (by omega),
      show a + (n - a) = n by omega]
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), g1, List.getElem!_drop, show a + (n - a) = n by omega, add_zero]

/-- The sum for string number 3 g + k. -/
def cell (s : draw.tens.Sums) (g k : ℕ) : ℕ := if k = 2 then half s.third.val[g]! 0 else half s.both.val[g]! (16 * k)

theorem place_lt {k planes room g : ℕ} (hk : k < planes) (hg : g < room) : k * room + g < planes * room :=
  lt_of_lt_of_le (by omega) (plane_le hk)
theorem in_plane {k j room g count : ℕ} (hg : g < count) (hc : count ≤ room) :
    (j * room ≤ k * room + g ∧ k * room + g < j * room + count) ↔ k = j := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy k j with c | c | c
    · have := plane_le (n := room) c; omega
    · exact c
    · have := plane_le (n := room) c; omega
  · rintro rfl; omega

theorem add_wide (W : Words64) (wide : Slice U64) (first : Usize) (s : draw.tens.Sums) (count : Usize) (weight : U32) {room planes : ℕ}
    (hs : Room s room) (hc : count.val ≤ room) (hl : wide.val.length = planes * room) (hf : first.val + 3 ≤ planes) (hp : planes ≤ 6)
    (hw : weight.val < 2 ^ 10) (hb : ∀ k, first.val ≤ k → k < first.val + 3 → ∀ g < count.val, (wide.val[k * room + g]!).val < 2 ^ 63) :
    draw.tens.add wide first s count weight ⦃ r => r.val.length = wide.val.length ∧ ∀ k < planes, ∀ g < count.val,
      (r.val[k * room + g]!).val = (wide.val[k * room + g]!).val +
        if first.val ≤ k ∧ k < first.val + 3 then cell s g (k - first.val) * weight.val else 0 ⦄ := by
  have um := umax W
  have big := wide.property
  obtain ⟨h1, h2⟩ := hs
  unfold draw.tens.add
  have : count.val ≤ s.both.length := by simp only [alloc.vec.Vec.length]; omega
  step as ⟨both, bb1, bb2⟩
  have : count.val ≤ s.third.length := by simp only [alloc.vec.Vec.length]; omega
  step as ⟨third, t1, t2⟩
  have bb2 : both.val.length = count.val := bb2
  have t2 : third.val.length = count.val := t2
  have gb : ∀ g < count.val, both.val[g]! = s.both.val[g]! := fun g hg => by
    rw [bb1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  have gt : ∀ g < count.val, third.val[g]! = s.third.val[g]! := fun g hg => by
    rw [t1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  have lr : (alloc.vec.Vec.len s.both).val = room := by simpa using h1
  unfold draw.tens.add_loop
  refine index_loop _ (fun j (r : Slice U64) => r.val.length = wide.val.length ∧ ∀ k < planes, ∀ g < count.val,
    (r.val[k * room + g]!).val = (wide.val[k * room + g]!).val +
      if first.val ≤ k ∧ k < first.val + j then cell s g (k - first.val) * weight.val else 0) _ _ _ _ (by simp)
    ⟨rfl, fun k _ g _ => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro j it it' w hj e ⟨l, q⟩
    have hj : j.val < 3 := hj
    have p0 := plane_le (n := room) (show first.val + j.val < planes by omega)
    simp only [draw.tens.add_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [lr, hi] at hi1
    have : i1.val ≤ w.length := by simp only [Slice.length]; omega
    step as ⟨u, back, g1, gl, g3⟩
    have : count.val ≤ u.length := by simp only [Slice.length] at *; omega
    step as ⟨v, back1, k1, _, k3⟩
    obtain ⟨a1, b1, c1⟩ := loan (by omega) g1 g3 k1 k3
    have one : ∀ src : Slice U32, src.val.length = count.val → (∀ g < count.val, half src.val[g]! (16 * (j.val % 2)) = cell s g j.val) →
        (do let i2 ← j % 2#usize
            let i3 ← 16#usize * i2
            let x ← draw.tens.add_half v src i3 weight
            ok (ControlFlow.cont (β := Slice U64) (it', back (back1 x)))) ⦃ r => ∃ s', r = .cont (it', s') ∧
          s'.val.length = wide.val.length ∧ ∀ k < planes, ∀ g < count.val, (s'.val[k * room + g]!).val = (wide.val[k * room + g]!).val +
            if first.val ≤ k ∧ k < first.val + (j.val + 1) then cell s g (k - first.val) * weight.val else 0 ⦄ := fun src ls hs => by
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with add_half_spec v src i3 weight (by omega) (by omega) hw (fun g hg => by
        have hg : g < count.val := a1 ▸ hg
        rw [b1 g hg, hi1, q _ (by omega) g hg, if_neg (by omega), add_zero]; exact hb _ (by omega) (by omega) g hg) as ⟨x, m, n⟩
      obtain ⟨l1, q1⟩ := c1 m n
      refine ⟨_, rfl, l1.trans l, fun k hk g hg => ?_⟩
      rw [q1, q k hk g hg, hi1]
      simp only [in_plane hg hc]
      by_cases c0 : k = first.val + j.val
      · subst c0
        rw [if_neg (by omega), if_pos rfl, if_pos (by omega), add_zero, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, e3, e2, hs g hg]
      · rw [if_neg c0, add_zero]
        exact congrArg _ (if_congr (by omega) rfl rfl)
    split <;> rename_i c
    · have c : j.val < 2 := c
      exact one both bb2 fun g hg => by rw [gb g hg, cell, if_neg (by omega), Nat.mod_eq_of_lt c]
    · have c : j.val = 2 := by have : ¬ j.val < 2 := c; omega
      exact one third t2 fun g hg => by rw [gt g hg, cell, if_pos c, c]
  · rintro it it' w e I
    simp only [draw.tens.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

/-- All sums are zero. -/
def Clear (s : draw.tens.Sums) (room : ℕ) : Prop := Room s room ∧ ∀ g < room, (s.both.val[g]!).val = 0 ∧ (s.third.val[g]!).val = 0

theorem flush_spec (W : Words64) (wide : Slice U64) (s : draw.tens.Sums) (count : Usize) (weight : U32) (own : Bool) {room : ℕ}
    (hs : Room s room) (hc : count.val ≤ room) (hl : wide.val.length = (3 + 3 * own.toNat) * room) (hw : weight.val < 2 ^ 10)
    (hb : ∀ k < 3 + 3 * own.toNat, ∀ g < count.val, (wide.val[k * room + g]!).val < 2 ^ 63) :
    draw.tens.flush wide s count weight own ⦃ r s' => r.val.length = wide.val.length ∧ Clear s' room ∧
      ∀ k < 3 + 3 * own.toNat, ∀ g < count.val,
        (r.val[k * room + g]!).val = (wide.val[k * room + g]!).val + cell s g (k % 3) * if k < 3 then weight.val else 1 ⦄ := by
  have ow := Bool.toNat_le own
  unfold draw.tens.flush
  step with add_wide W wide 0#usize s count weight hs hc hl (by simp) (by omega) hw (fun k _ hk => hb k (by simp at hk; omega))
    as ⟨w1, l1, q1⟩
  have : (if own = true then draw.tens.add w1 3#usize s count 1#u32 else ok w1) ⦃ r => r.val.length = wide.val.length ∧
      ∀ k < 3 + 3 * own.toNat, ∀ g < count.val,
        (r.val[k * room + g]!).val = (wide.val[k * room + g]!).val + cell s g (k % 3) * if k < 3 then weight.val else 1 ⦄ := by
    cases own with
    | false =>
      refine (spec_ok _).2 ⟨l1, fun k hk g hg => ?_⟩
      have hk : k < 3 := by simpa using hk
      rw [q1 k (by omega) g hg, if_pos (by simpa using hk), if_pos hk, Nat.mod_eq_of_lt hk]; rfl
    | true =>
      simp only [if_true]
      refine spec_mono (add_wide W w1 3#usize s count 1#u32 hs hc (l1.trans hl) (by simp) (by simp) (by simp) fun k h1 h2 g hg => ?_)
        fun r ⟨l2, q2⟩ => ⟨l2.trans l1, fun k hk g hg => ?_⟩
      · have h1 : 3 ≤ k := h1
        have h2 : k < 6 := h2
        rw [q1 k (by simpa using h2) g hg, if_neg (by simp; omega), add_zero]; exact hb k (by simpa using h2) g hg
      · have hk' : k < 6 := by simpa using hk
        rw [q2 k hk g hg, q1 k hk g hg]
        by_cases c : k < 3
        · rw [if_pos (by simpa using c), if_neg (by simp; omega), if_pos c, Nat.mod_eq_of_lt c]; rfl
        · rw [if_neg (by simp; omega), if_pos (by simp; omega), if_neg c, add_zero, show k % 3 = k - (3#usize : Usize).val by simp; omega]; rfl
  step with this as ⟨w2, l2, q2⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with core.slice.Slice.fill.spec core.clone.CloneU32 s.both.slice 0#u32 ((spec_ok _).2 rfl) as ⟨z, z1, z2⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU32 s.third.slice 0#u32 ((spec_ok _).2 rfl) as ⟨y, y1, y2⟩
  exact ⟨l2, ⟨⟨z1.trans hs.1, y1.trans hs.2⟩, fun g _ => ⟨by rw [vec_mk_val, z2]; exact Residue.replicate_zero rfl _ _,
    by rw [vec_mk_val, y2]; exact Residue.replicate_zero rfl _ _⟩⟩, q2⟩

theorem ends_spec (held : Slice draw.Held) (i count : Usize) (hi : i.val < held.val.length) :
    draw.tens.ends held i count ⦃ b => (b = false ↔ count.val ≠ 64 ∧ i.val + 1 < held.val.length ∧
      held.val[i.val + 1]!.short = held.val[i.val]!.short) ⦄ := by
  have big := held.property
  have sp : draw.tens.SPAN.val = 64 := by unfold draw.tens.SPAN draw.tens.MOST_SPAN; rfl
  unfold draw.tens.ends
  split
  · rename_i c; exact (spec_ok _).2 (by simp [c, sp])
  rename_i c
  have c : count.val ≠ 64 := fun d => c (UScalar.eq_of_val_eq (d.trans sp.symm))
  step as ⟨i1, h1⟩
  split
  · rename_i d
    have d : i1.val = held.val.length := by rw [d]; simp
    exact (spec_ok _).2 (by simp; omega)
  rename_i d
  have d : i1.val ≠ held.val.length := fun u => d (UScalar.eq_of_val_eq (by rw [u]; simp))
  step as ⟨i3, h3⟩
  step with Residue.slice_at_spec held i3 (by omega) as ⟨x, hx⟩
  step with Residue.slice_at_spec held i hi as ⟨y, hy⟩
  rw [h3] at hx
  rw [← hx, ← hy]
  simp only [bne_eq_false_iff_eq]
  exact ⟨fun e => ⟨c, by omega, e⟩, fun e => e.2.2⟩

end Refine.SeedEngine.Batch.Proof.Draw.Tens
