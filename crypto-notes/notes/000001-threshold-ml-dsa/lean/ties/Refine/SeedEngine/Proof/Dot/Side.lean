import Refine.SeedEngine.Proof.Dot.Entry
/-! # Sides of residues -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- Item j of a list with a run written from place a on. -/
theorem get_setSlice {T : Type} [Inhabited T] {l r : List T} {a : ℕ} (h : a + r.length ≤ l.length) (j : ℕ) :
    (l.setSlice! a r)[j]! = if a ≤ j ∧ j < a + r.length then r[j - a]! else l[j]! := by
  split
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · by_cases c : j < a
    · exact List.getElem!_setSlice!_prefix _ _ _ _ c
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
theorem nats_getD (l : List U32) (j : ℕ) : (nats l).getD j 0 = (l[j]!).val := by
  by_cases c : j < l.length
  · simp [nats, List.getD_eq_getElem?_getD, c]
  · simp [nats, List.getD_eq_getElem?_getD, c]
/-- Place j lies in run number k of runs of n. -/
theorem in_run {n k j : ℕ} (hn : 0 < n) : (k * n ≤ j ∧ j < k * n + n) ↔ j / n = k := by
  rw [Nat.div_eq_iff hn]; omega
theorem run_mod {n k j : ℕ} (h : j / n = k) : j - k * n = j % n := by
  have := Nat.div_add_mod j n
  rw [h, Nat.mul_comm] at this; omega

theorem side_row_spec (W : Words64) (values : Slice U32) (v : View) (i inner outer : Usize) (into : Slice U32)
    (hl : values.val.length < 2 ^ 62) (hv : ViewOk v) (hi : i.val ≤ 2 ^ 20) (hb : Size inner) (ho : Size outer)
    (li : into.val.length = inner.val * outer.val) (hz : ∀ j : ℕ, (into.val[j]!).val = 0) :
    terms.dot.side_row_loop ⟨0#usize, inner⟩ values v i outer into ⦃ r => r.val.length = inner.val * outer.val ∧
      ∀ j < inner.val * outer.val, (r.val[j]!).val = sideLane (nats values.val) v outer.val i.val (j / outer.val) (j % outer.val) ⦄ := by
  have M := umax W
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨o1, o2⟩ := ho
  have big := Nat.mul_le_mul b2 o2
  unfold terms.dot.side_row_loop
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = inner.val * outer.val ∧ ∀ j : ℕ, (r.val[j]!).val =
    if j / outer.val < k then sideLane (nats values.val) v outer.val i.val (j / outer.val) (j % outer.val) else 0) _ _ _ into (by simp)
    ⟨li, by simpa using hz⟩ ?_ ?_
  · rintro b it it' s hb e ⟨l, p⟩
    have hw := plane_le (w := outer.val) hb
    simp only [terms.dot.side_row_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    have hn : n.val = (nats values.val).length / outer.val := by simpa using hn
    have : n.val ≤ values.val.length := by rw [hn, nats_length]; exact Nat.div_le_self ..
    refine spec_bind (entry_spec W v i b n hv hi (by omega) (by omega)) fun o ho => ?_
    rw [hn] at ho
    cases o with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, l, fun j => ?_⟩
      rw [p j]
      by_cases c : j / outer.val = b.val
      · rw [if_neg (by omega), if_pos (by omega), c, sideLane, ← ho]; rfl
      · exact if_congr (by omega) rfl rfl
    | some a =>
      have ha : a.val < values.val.length / outer.val := by simpa using entryOf_lt ho.symm
      have hw' := (plane_le (w := outer.val) ha).trans (Nat.div_mul_le_self ..)
      dsimp only
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have e6 : i5.val * outer.val = b.val * outer.val + outer.val := by rw [h5, Nat.add_mul, one_mul]
      step as ⟨i6, h6⟩
      step as ⟨dst, back, g1, g2, g3⟩
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      have e9 : i8.val * outer.val = a.val * outer.val + outer.val := by rw [h8, Nat.add_mul, one_mul]
      step as ⟨i9, h9⟩
      step as ⟨src, g4, g5⟩
      have ls : src.val.length = outer.val := by have : src.val.length = _ := g5; omega
      have lt : dst.val.length = outer.val := by have : dst.val.length = _ := g2; omega
      step as ⟨s2, g6⟩
      have hs : (back s2).val = s.val.setSlice! i4.val src.val := by rw [g3, g6]; simp
      refine ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun j => ?_⟩
      rw [hs, get_setSlice (by omega), ls, h4]
      by_cases c : j / outer.val = b.val
      · have := Nat.mod_lt j o1
        rw [if_pos ((in_run o1).2 c), if_pos (by omega), run_mod c, c, sideLane, ← ho, g4, List.getElem!_slice _ _ _ _ (by omega), h7]
        exact (nats_getD ..).symm
      · rw [if_neg fun h => c ((in_run o1).1 h), p j]
        exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨l, p⟩
    simp only [terms.dot.side_row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun j hj => by rw [p j, if_pos ((Nat.div_lt_iff_lt_mul o1).2 hj)]⟩

theorem side_rows_spec (W : Words64) (values : Slice U32) (v : View) (count : Usize) (d : Dot) (out : Slice U32)
    (hl : values.val.length < 2 ^ 62) (hv : ViewOk v) (hc : count.val ≤ 2 ^ 20) (hb : Size d.inner) (ho : Size d.outer)
    (lo : out.val.length = count.val * (d.inner.val * d.outer.val)) (hz : ∀ j : ℕ, (out.val[j]!).val = 0) :
    terms.dot.side_rows values v count d out ⦃ r => nats r.val = laid (nats values.val) v count.val d.inner.val d.outer.val ⦄ := by
  have M := umax W
  have big := Nat.mul_le_mul hb.2 ho.2
  have pos := Nat.mul_le_mul hb.1 ho.1
  have all := out.property
  unfold terms.dot.side_rows terms.dot.side_rows_loop
  step as ⟨len, hlen⟩
  rw [← hlen] at lo big pos
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = count.val * len.val ∧ ∀ j : ℕ, (r.val[j]!).val =
    if j / len.val < k then sideLane (nats values.val) v d.outer.val (j / len.val) (j % len.val / d.outer.val) (j % len.val % d.outer.val)
    else 0) _ _ _ out (by simp) ⟨lo, by simpa using hz⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p⟩
    have hw := plane_le (w := len.val) hi
    simp only [terms.dot.side_rows_loop.body, e, bind_tc_ok]
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    have e7 : i6.val * len.val = i.val * len.val + len.val := by rw [h6, Nat.add_mul, one_mul]
    step as ⟨i7, h7⟩
    step as ⟨dst, back, g1, g2, g3⟩
    have lt : dst.val.length = len.val := by have : dst.val.length = _ := g2; omega
    refine spec_bind (side_row_spec W values v i d.inner d.outer dst hl hv (by omega) hb ho (lt.trans hlen) fun j => ?_) fun r ⟨r1, r2⟩ => ?_
    · by_cases c : j < len.val
      · rw [g1, List.getElem!_slice _ _ _ _ (by omega), p, if_neg]
        rw [h5, (in_run pos).1 ⟨Nat.le_add_right .., by omega⟩]; omega
      · rw [getElem!_neg dst.val j (by omega)]; rfl
    rw [← hlen] at r1 r2
    have hs : (back r).val = s.val.setSlice! i5.val r.val := by rw [g3]; simp
    refine (spec_ok _).2 ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun j => ?_⟩
    rw [hs, get_setSlice (by omega), r1, h5]
    by_cases c : j / len.val = i.val
    · rw [if_pos ((in_run pos).2 c), if_pos (by omega), run_mod c, c, r2 _ (Nat.mod_lt _ pos)]
    · rw [if_neg fun h => c ((in_run pos).1 h), p j]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨l, p⟩
    simp only [terms.dot.side_rows_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [laid, l, hlen, Nat.mul_assoc]) fun j h1 h2 => ?_⟩
    have hj : j < s.val.length := by simpa using h1
    have := p j
    rw [getElem!_pos s.val j hj, if_pos ((Nat.div_lt_iff_lt_mul pos).2 (l ▸ hj)), hlen, Nat.mul_comm d.inner.val,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ← Nat.div_div_eq_div_mul] at this
    simp only [nats, laid, List.getElem_map, List.getElem_range]
    exact this

theorem side_spec (W : Words64) (values : Slice U32) (v : View) (count : Usize) (d : Dot) (hl : values.val.length < 2 ^ 62) (hv : ViewOk v)
    (hc : count.val ≤ 2 ^ 20) (hb : Size d.inner) (ho : Size d.outer) :
    terms.dot.side values v count d ⦃ r => nats r.val.val = laid (nats values.val) v count.val d.inner.val d.outer.val ⦄ := by
  have M := umax W
  have a1 := Nat.mul_le_mul hc hb.2
  have a2 := Nat.mul_le_mul a1 ho.2
  unfold terms.dot.side
  step as ⟨i, hi⟩
  rw [← hi] at a2
  step as ⟨n, hn⟩
  refine spec_bind (fromElem_spec _ _ rfl n) fun o ho' => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have eo : o.slice.val = List.replicate n.val 0#u32 := ho'
  refine spec_bind (side_rows_spec W values v count d o.slice hl hv hc hb ho (by rw [eo, List.length_replicate, hn, hi, Nat.mul_assoc])
    fun j => ?_) fun r hr => (spec_ok _).2 hr
  rw [eo]
  by_cases c : j < n.val <;> simp [c]

theorem laysOut_holds : LaysOut := fun W => ⟨take_spec W, side_spec W⟩

end Refine.SeedEngine.Batch.Proof.Dots
