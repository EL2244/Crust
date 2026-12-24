import Refine.Pingo.Proof.Seeds.Sums
/-! # Points and values from sums -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem range_snoc {α : Type} (f : ℕ → α) (k : ℕ) : (List.range (k + 1)).map f = (List.range k).map f ++ [f k] := by
  rw [List.range_succ, List.map_append]; rfl
theorem sumAt_get (v : List I128) (a : ℕ) (h : a < v.length) : sumAt v a = v[a].val := by rw [sumAt, getElem!_pos v a h]
theorem holds_nil : Holds [] [] := ⟨by simp, rfl⟩
/-- The test on the size of an entry. -/
theorem wide_iff {x : U8} {i2 i3 : U32} (h2 : i2 = UScalar.cast .U32 x) (h3 : i3.val = i2.val + params.STEP_BITS.val) :
    i3 > seeds.NARROW ↔ ¬ x.val ≤ 15 := by
  have : i2.val = x.val := by rw [h2]; simp
  simp only [params.STEP_BITS, seeds.NARROW] at *
  scalar_tac

theorem points_ints (s : seeds.Seeds) (z : seeds.Sums) (m : Slice U8) (hl : m.length < 2 ^ 16)
    (hz : slot (nats m.val) m.length ≤ z.weighed.length) (v) (hv : v.val = []) :
    seeds.Seeds.points_of_loop0 ⟨0#usize, m.len⟩ s z m v 0#usize ⦃ s' z' r a => s' = s ∧ z' = z ∧ a.val = slot (nats m.val) m.length ∧
      Holds r.val ((List.range m.length).map fun e => (intAt (sumAt z.weighed.val) (nats m.val) e : F) * fe s.unscale) ⦄ := by
  unfold seeds.Seeds.points_of_loop0
  have big := @usize_big
  refine index_loop _ (fun k (y : alloc.vec.Vec field.Fe × Usize) => y.2.val = slot (nats m.val) k ∧
    Holds y.1.val ((List.range k).map fun e => (intAt (sumAt z.weighed.val) (nats m.val) e : F) * fe s.unscale)) _ _ _ _ (by simp)
    ⟨rfl, hv ▸ holds_nil⟩ ?_ ?_
  · rintro i it it' ⟨y, a⟩ hi e ⟨h1, h2⟩
    have hi : i.val < m.val.length := by simpa using hi
    have sl := slot_lt (nats m.val) (e := i.val) (by simpa using hi)
    have sb := slot_le (nats m.val) m.length (by simp)
    have yl : y.val.length = i.val := by simpa using h2.length
    rw [nats_length, nats_bang _ _ hi] at sl
    simp only [seeds.Seeds.points_of_loop0.body, e, bind_tc_ok] at *
    have lt : a.val < z.weighed.val.length := by split at sl <;> scalar_tac
    step as ⟨w, hw⟩
    step as ⟨x, hx⟩
    step as ⟨a1, ha1⟩
    step as ⟨k, hk⟩
    step as ⟨k2, hk2⟩
    have : k2.val + params.STEP_BITS.val ≤ U32.max := by rw [hk2]; simp only [params.STEP_BITS]; scalar_tac
    step as ⟨k3, hk3⟩
    have c := wide_iff hk2 hk3
    refine spec_bind (Pₘ := fun (p : Usize × field.Fe) => p.1.val = slot (nats m.val) (i.val + 1) ∧ Is p.2 (intAt (sumAt z.weighed.val) (nats m.val) i.val : ℤ)) ?_ ?_
    · rw [slot_succ _ _ (by simpa using hi), intAt, nats_bang _ _ hi, ← hk, ← h1]
      rw [← hk] at sl
      split
      · rename_i d
        have d := c.1 d
        rw [if_neg d] at sl
        step as ⟨w2, hw2⟩
        step as ⟨f, hf⟩
        have : seeds.CUT.val = 53 := by simp [seeds.CUT]
        step as ⟨t, ht⟩
        have tv : t.val = 2 ^ 53 := by rw [ht, this]; simp [U64.size, U64.numBits]
        step as ⟨f1, hf1⟩
        step as ⟨f2, hf2⟩
        step with add_spec x f2 hx.1 hf2.1 as ⟨x2, hx2⟩
        step as ⟨a3, ha3⟩
        refine ⟨by rw [if_neg d]; omega, hx2.1, ?_⟩
        rw [if_neg d, hx2.2, hf2.2, hf.2, hf1.2, hx.2, tv, sumAt_get _ _ lt, ← ha1, sumAt_get _ _ (by scalar_tac), ← hw, ← hw2]
        push_cast; ring
      · rename_i d
        have d := not_not.1 (mt c.2 d)
        refine (spec_ok _).2 ⟨by rw [if_pos d]; omega, hx.1, ?_⟩
        rw [if_pos d, hx.2, sumAt_get _ _ lt, ← hw]
    · rintro ⟨a2, x1⟩ ⟨g1, g2⟩
      step as ⟨f, hf⟩
      step as ⟨y1, hy1⟩
      exact ⟨_, rfl, g1, by rw [hy1, range_snoc]; exact h2.snoc ⟨hf.1, by rw [hf.2, g2.2]⟩⟩
  · rintro it it' ⟨y, a⟩ e h
    simp only [seeds.Seeds.points_of_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simpa using h⟩

theorem points_fields (s : seeds.Seeds) (z : seeds.Sums) (n a : Usize) (hz : a.val + 5 * n.val ≤ z.weighed.length) (v) (hv : v.val = []) :
    seeds.Seeds.points_of_loop1 ⟨0#usize, n⟩ s z v a ⦃ r =>
      Holds r.val ((List.range n.val).map fun k => (five (sumAt z.weighed.val) (a.val + 5 * k) : F) * fe s.unscale) ⦄ := by
  unfold seeds.Seeds.points_of_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec field.Fe) =>
    Holds y.val ((List.range k).map fun k => (five (sumAt z.weighed.val) (a.val + 5 * k) : F) * fe s.unscale)) _ _ _ _ (by simp)
    (hv ▸ holds_nil) ?_ ?_
  · intro i it it' y hi e h
    have yl : y.val.length = i.val := by simpa using h.length
    have l5 : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
    have := z.weighed.property
    simp only [seeds.Seeds.points_of_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j2, hj2⟩
    step with field_of_spec (alloc.vec.Vec.deref z.weighed) j2 (by rw [Slice.length, deref_val]; scalar_tac) as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    step as ⟨y1, hy1⟩
    exact ⟨_, rfl, by rw [hy1, range_snoc]; exact h.snoc ⟨hf1.1, by rw [hf1.2, hf.2, deref_val, hj2, hj, l5]⟩⟩
  · intro it it' y e h
    simp only [seeds.Seeds.points_of_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem points_of_spec (s : seeds.Seeds) (z : seeds.Sums) (m : Slice U8) (n : Usize) (hl : m.length < 2 ^ 16)
    (hz : extentOf (nats m.val) n.val ≤ z.weighed.length) : seeds.Seeds.points_of s z m n ⦃ r =>
      Holds r.ints.val ((List.range m.length).map fun e => (intAt (sumAt z.weighed.val) (nats m.val) e : F) * fe s.unscale) ∧
      Holds r.fields.val ((List.range n.val).map fun k => (elAt (sumAt z.weighed.val) (nats m.val) k : F) * fe s.unscale) ⦄ := by
  unfold seeds.Seeds.points_of
  rw [extentOf, nats_length] at hz
  step with points_ints s z m hl (le_trans (Nat.le_add_right _ _) hz) _ (with_capacity_val _) as ⟨s', z', v, a, h1, h2, h3, h4⟩
  subst h1 h2
  step with points_fields s' z' n a (h3 ▸ hz) _ (with_capacity_val _) as ⟨v3, h5⟩
  exact ⟨h4, by simpa only [elAt, nats_length, h3] using h5⟩

theorem known_ints (z : seeds.Sums) (m : Slice U8) (hl : m.length < 2 ^ 16) (hz : slot (nats m.val) m.length ≤ z.plain.length)
    (hb : ∀ e < m.length, |intAt (sumAt z.plain.val) (nats m.val) e| < 2 ^ 127) (v) (hv : v.val = []) :
    seeds.Seeds.known_loop0 ⟨0#usize, m.len⟩ m z v 0#usize ⦃ z' r a => z' = z ∧ a.val = slot (nats m.val) m.length ∧
      ints r.val = (List.range m.length).map (intAt (sumAt z.plain.val) (nats m.val)) ⦄ := by
  unfold seeds.Seeds.known_loop0
  have big := @usize_big
  refine index_loop _ (fun k (y : alloc.vec.Vec I128 × Usize) => y.2.val = slot (nats m.val) k ∧
    ints y.1.val = (List.range k).map (intAt (sumAt z.plain.val) (nats m.val))) _ _ _ _ (by simp) ⟨rfl, by rw [hv]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨y, a⟩ hi e ⟨h1, h2⟩
    have hi : i.val < m.val.length := by simpa using hi
    have sl := slot_lt (nats m.val) (e := i.val) (by simpa using hi)
    have sb := slot_le (nats m.val) m.length (by simp)
    have yl : y.val.length = i.val := by simpa using congrArg List.length h2
    have hb := hb i.val hi
    rw [nats_length, nats_bang _ _ hi] at sl
    simp only [seeds.Seeds.known_loop0.body, e, bind_tc_ok] at *
    have lt : a.val < z.plain.val.length := by split at sl <;> scalar_tac
    step as ⟨w, hw⟩
    step as ⟨a1, ha1⟩
    step as ⟨k, hk⟩
    step as ⟨k2, hk2⟩
    have : k2.val + params.STEP_BITS.val ≤ U32.max := by rw [hk2]; simp only [params.STEP_BITS]; scalar_tac
    step as ⟨k3, hk3⟩
    have c := wide_iff hk2 hk3
    refine spec_bind (Pₘ := fun (p : Usize × I128) => p.1.val = slot (nats m.val) (i.val + 1) ∧ p.2.val = intAt (sumAt z.plain.val) (nats m.val) i.val) ?_ ?_
    · rw [intAt, nats_bang _ _ hi, ← hk, ← h1] at hb
      rw [slot_succ _ _ (by simpa using hi), intAt, nats_bang _ _ hi, ← hk, ← h1]
      rw [← hk] at sl
      split
      · rename_i d
        have d := c.1 d
        rw [if_neg d] at sl hb
        step as ⟨w2, hw2⟩
        have : seeds.CUT.val = 53 := by simp [seeds.CUT]
        step as ⟨t, ht, _⟩
        step as ⟨x2, hx2⟩
        step as ⟨a3, ha3⟩
        refine ⟨by rw [if_neg d]; omega, ?_⟩
        rw [sumAt_get _ _ lt, ← ha1, sumAt_get _ _ (by scalar_tac), ← hw, ← hw2] at hb
        rw [if_neg d, sumAt_get _ _ lt, ← ha1, sumAt_get _ _ (by scalar_tac), ← hw, ← hw2, hx2, core.num.I128.wrapping_add_val_eq, ht, this,
          show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits], Int.add_bmod_bmod, Int.shiftLeft_eq, mul_comm]
        rw [abs_lt] at hb
        exact Int.bmod_eq_of_le (by norm_num at hb ⊢; omega) (by norm_num at hb ⊢; omega)
      · rename_i d
        have d := not_not.1 (mt c.2 d)
        exact (spec_ok _).2 ⟨by rw [if_pos d]; omega, by rw [if_pos d, sumAt_get _ _ lt, ← hw]⟩
    · rintro ⟨a2, x1⟩ ⟨g1, g2⟩
      step as ⟨y1, hy1⟩
      exact ⟨_, rfl, g1, by rw [hy1, range_snoc, ← h2, ← g2]; simp [ints]⟩
  · rintro it it' ⟨y, a⟩ e h
    simp only [seeds.Seeds.known_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h⟩

theorem known_fields (z : seeds.Sums) (n a : Usize) (hz : a.val + 5 * n.val ≤ z.plain.length) (v) (hv : v.val = []) :
    seeds.Seeds.known_loop1 ⟨0#usize, n⟩ z v a ⦃ r =>
      Holds r.val ((List.range n.val).map fun k => (five (sumAt z.plain.val) (a.val + 5 * k) : F)) ⦄ := by
  unfold seeds.Seeds.known_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec field.Fe) =>
    Holds y.val ((List.range k).map fun k => (five (sumAt z.plain.val) (a.val + 5 * k) : F))) _ _ _ _ (by simp) (hv ▸ holds_nil) ?_ ?_
  · intro i it it' y hi e h
    have yl : y.val.length = i.val := by simpa using h.length
    have l5 : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
    have := z.plain.property
    simp only [seeds.Seeds.known_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j2, hj2⟩
    step with field_of_spec (alloc.vec.Vec.deref z.plain) j2 (by rw [Slice.length, deref_val]; scalar_tac) as ⟨f, hf⟩
    step as ⟨y1, hy1⟩
    exact ⟨_, rfl, by rw [hy1, range_snoc]; exact h.snoc ⟨hf.1, by rw [hf.2, deref_val, hj2, hj, l5]⟩⟩
  · intro it it' y e h
    simp only [seeds.Seeds.known_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Sd
end Refine.Pingo
