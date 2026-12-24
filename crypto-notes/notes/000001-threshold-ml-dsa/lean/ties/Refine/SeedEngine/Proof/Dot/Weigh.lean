import Refine.SeedEngine.Proof.Dot.Residues
import Refine.SeedEngine.Proof.Terms.Weigh
/-! # Terms modulo p, and further parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- The coefficients of some elements in turn. -/
def flat (l : List fp.P) : List U32 := l.flatMap (·.val)
theorem flat_length (l : List fp.P) : (flat l).length = 26 * l.length := Terms.length_flatMap _ 26 _ fun a _ => a.property
theorem flat_get {l : List fp.P} {i k : ℕ} (hi : i < l.length) (hk : k < 26) : (flat l)[26 * i + k]! = (l[i]).val[k]! := by
  have := flat_length l
  rw [← chunk_flatMap (fun a : fp.P => a.val) 26 l (fun a _ => a.property) i hi, ← flat, getElem!_pos _ _ (by omega),
    getElem!_pos _ k (by simp; omega), List.getElem_take, List.getElem_drop]
theorem flat_red {l : List fp.P} (h : RedPs l) : RedS (flat l) := fun x hx => by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  exact h a ha x hx
theorem isS_get {l : List U32} (h : RedS l) (j : ℕ) : IsS l[j]! (resS l[j]!) := ⟨Nat.lt_succ_of_le (red_get h j), rfl⟩
theorem resS_past {l : List U32} {j : ℕ} (h : l.length ≤ j) : resS l[j]! = 0 := by
  rw [getElem!_neg l j (by omega)]; exact Nat.cast_zero

theorem join_spec (W : Words64) (x : store.Data) (n : Usize) (hn : n.val = (psOf x).length) (out : alloc.vec.Vec U32)
    (hl : out.val.length + 26 * n.val < 2 ^ 60) :
    terms.weigh_short_loop0 ⟨0#usize, n⟩ x out ⦃ r => r.val = out.val ++ flat (psOf x) ⦄ := by
  have M := umax W
  unfold terms.weigh_short_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val = out.val ++ flat ((psOf x).take k)) _ _ _ out (by simp) (by simp [flat]) ?_ ?_
  · rintro i it it' r hi e p
    simp only [terms.weigh_short_loop0.body, e, bind_tc_ok]
    refine spec_bind (dataP_spec x) fun s hs => ?_
    have hi' : i.val < s.val.length := by rw [hs]; omega
    step as ⟨a, ha⟩
    have la : a.val.length = 26 := a.property
    have lr : r.val.length ≤ out.val.length + 26 * i.val := by rw [p, List.length_append, flat_length, List.length_take]; omega
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec' _ (fun _ => rfl) r _ (by simp; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, p, ← hs, List.take_succ_eq_append_getElem hi', ← ha]
    simp [flat]
  · rintro it it' r e p
    simp only [terms.weigh_short_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_length] at p⟩

theorem past {x y r : List U32} (rx : RedS x) (hl : y.length ≤ x.length) {n : ℕ} (hn : n = y.length)
    (p : ∀ j < n, IsS r[j]! (resS x[j]! - resS y[j]!)) (p' : ∀ j, n ≤ j → r[j]! = x[j]!) (j : ℕ) : IsS r[j]! (resS x[j]! - resS y[j]!) := by
  by_cases c : j < n
  · exact p j c
  · rw [p' j (by omega), resS_past (l := y) (by omega), sub_zero]; exact isS_get rx j

theorem lessShort_spec (mask : store.Data) (n : Usize) (hn : n.val = (residuesIn mask).length) (x : alloc.vec.Vec U32) (rx : RedS x.val)
    (rm : RedS (residuesIn mask)) (hl : (residuesIn mask).length ≤ x.val.length) :
    terms.weigh_short_loop1 ⟨0#usize, n⟩ mask x ⦃ r => r.val.length = x.val.length ∧
      ∀ j : ℕ, IsS r.val[j]! (resS x.val[j]! - resS (residuesIn mask)[j]!) ⦄ := by
  unfold terms.weigh_short_loop1
  refine spec_mono (write_loop (·.val) _ (fun j v => IsS v (resS x.val[j]! - resS (residuesIn mask)[j]!)) _ x (by omega) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [terms.weigh_short_loop1.body, e, bind_tc_ok]
    refine spec_bind (cell_spec s i (by omega)) fun u hu => ?_
    refine spec_bind (Proof.residues_spec mask) fun t ht => ?_
    refine spec_bind (Residue.slice_at_spec t i (by rw [ht]; omega)) fun w hw => ?_
    rw [p] at hu
    rw [ht] at hw
    refine spec_bind (fp.sub_spec u w (hu ▸ isS_get rx _) (hw ▸ isS_get rm _)) fun c hc => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨_, c, rfl, by simp [hb], by rwa [← hu, ← hw]⟩
  · rintro it it' s e
    simp [terms.weigh_short_loop1.body, e]
  · rintro r ⟨l, p, p'⟩
    exact ⟨l, past rx hl hn p p'⟩

theorem lessWhole_spec (mask : store.Data) (n : Usize) (hn : n.val = 26 * (psOf mask).length) (x : alloc.vec.Vec U32) (rx : RedS x.val)
    (rm : RedPs (psOf mask)) (hl : 26 * (psOf mask).length ≤ x.val.length) :
    terms.weigh_short_loop2 ⟨0#usize, n⟩ mask x ⦃ r => r.val.length = x.val.length ∧
      ∀ j : ℕ, IsS r.val[j]! (resS x.val[j]! - resS (flat (psOf mask))[j]!) ⦄ := by
  have D : fp.DEGREE.val = 26 := by simp [fp.DEGREE]
  unfold terms.weigh_short_loop2
  refine spec_mono (write_loop (·.val) _ (fun j v => IsS v (resS x.val[j]! - resS (flat (psOf mask))[j]!)) _ x (by omega) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [terms.weigh_short_loop2.body, e, bind_tc_ok]
    refine spec_bind (cell_spec s i (by omega)) fun u hu => ?_
    refine spec_bind (dataP_spec mask) fun t ht => ?_
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [D] at ha hb
    have lt : a.val < t.val.length := by rw [ht]; omega
    step as ⟨y, hy⟩
    have ly : y.val.length = 26 := y.property
    step as ⟨w, hw⟩
    have ew : w = (flat (psOf mask))[i.val]! := by
      rw [show i.val = 26 * a.val + b.val by omega, ← ht, flat_get lt (by omega), ← hy, getElem!_pos _ _ (by omega), hw]
    rw [p] at hu
    refine spec_bind (fp.sub_spec u w (hu ▸ isS_get rx _) (ew ▸ isS_get (flat_red rm) _)) fun c hc => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨_, c, rfl, by simp [hb], by rwa [← hu, ← ew]⟩
  · rintro it it' s e
    simp [terms.weigh_short_loop2.body, e]
  · rintro r ⟨l, p, p'⟩
    exact ⟨l, past rx (by rwa [flat_length]) (by rwa [flat_length]) p p'⟩

theorem timesShort_spec (x : alloc.vec.Vec U32) (a : U32) {L} (rx : RedS x.val) (ha : IsS a L) :
    terms.weigh_short_loop3 ⟨0#usize, x.len⟩ a x ⦃ r => r.val.length = x.val.length ∧
      ∀ j < x.val.length, IsS r.val[j]! (resS x.val[j]! * L) ⦄ := by
  unfold terms.weigh_short_loop3
  refine spec_mono (write_loop (·.val) _ (fun j v => IsS v (resS x.val[j]! * L)) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have hi' : i.val < x.val.length := by simpa using hi
    simp only [terms.weigh_short_loop3.body, e, bind_tc_ok]
    refine spec_bind (cell_spec s i (by omega)) fun u hu => ?_
    rw [p] at hu
    refine spec_bind (fp.mul_spec u a (hu ▸ isS_get rx _) ha) fun c hc => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨_, c, rfl, by simp [hb], by rwa [← hu]⟩
  · rintro it it' s e
    simp [terms.weigh_short_loop3.body, e]
  · rintro r ⟨l, p, -⟩
    exact ⟨l, fun i hi => p i (by simpa using hi)⟩

theorem weigh_words (W : Words64) (x mask : store.Data) (w : U32) {L} (hw : IsS w L) {all : List U32}
    (ha : all = residuesIn x ++ flat (psOf x)) (hl : all.length < 2 ^ 60) (rx : RedS all) (r1 : RedS (residuesIn mask)) (r2 : RedPs (psOf mask))
    (l1 : (residuesIn mask).length ≤ all.length) (l2 : 26 * (psOf mask).length ≤ all.length) :
    terms.weigh_short x mask w ⦃ r => ∃ v, r = .Short v ∧ v.val.length = all.length ∧ RedS v.val ∧
      ∀ j < all.length, resS v.val[j]! = L * (resS all[j]! - resS (residuesIn mask)[j]! - resS (flat (psOf mask))[j]!) ⦄ := by
  have M := umax W
  have D : fp.DEGREE.val = 26 := by simp [fp.DEGREE]
  have la : all.length = (residuesIn x).length + 26 * (psOf x).length := by rw [ha, List.length_append, flat_length]
  unfold terms.weigh_short
  refine spec_bind (Proof.residues_spec x) fun s hs => spec_bind (dataP_spec x) fun s1 hs1 => ?_
  have e1 : s.len.val = (residuesIn x).length := by simp [hs]
  have e2 : s1.len.val = (psOf x).length := by simp [hs1]
  have : fp.DEGREE.val * s1.len.val ≤ Usize.max := by rw [D]; omega
  step as ⟨i2, h2⟩
  rw [D] at h2
  step as ⟨i3, h3⟩
  refine spec_bind (Proof.residues_spec x) fun s2 hs2 => ?_
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ s2 (by simp [hs2]; omega)) fun o1 g1 => ?_
  rw [with_capacity_val, List.nil_append, hs2] at g1
  refine spec_bind (dataP_spec x) fun s3 hs3 => ?_
  refine spec_bind (join_spec W x s3.len (by simp [hs3]) o1 (by simp [hs3, g1]; omega)) fun o2 g2 => ?_
  rw [g1, ← ha] at g2
  refine spec_bind (Proof.residues_spec mask) fun s4 hs4 => ?_
  refine spec_bind (lessShort_spec mask s4.len (by simp [hs4]) o2 (g2 ▸ rx) r1 (g2 ▸ l1)) fun o3 ⟨g3, p3⟩ => ?_
  refine spec_bind (dataP_spec mask) fun s5 hs5 => ?_
  have e5 : s5.len.val = (psOf mask).length := by simp [hs5]
  have : fp.DEGREE.val * s5.len.val ≤ Usize.max := by rw [D]; omega
  step as ⟨i7, h7⟩
  rw [g2] at g3 p3
  refine spec_bind (lessWhole_spec mask i7 (by rw [h7, D, e5]) o3 (red_of fun j _ => (p3 j).1) r2 (by omega)) fun o4 ⟨g4, p4⟩ => ?_
  refine spec_bind (timesShort_spec o4 w (red_of fun j _ => (p4 j).1) hw) fun o5 ⟨g5, p5⟩ => ?_
  refine (spec_ok _).2 ⟨o5, rfl, by omega, red_of fun j hj => (p5 j (by omega)).1, fun j hj => ?_⟩
  rw [(p5 j (by omega)).2, (p4 j).2, (p3 j).2, mul_comm]

theorem weighShort_spec (W : Words64) {mask w L} (hw : IsS w L) (x : alloc.vec.Vec U32) {y} (hc : x.val.length < cap) (rx : RedS x.val)
    (hm : MaskShort x.val.length mask y) : terms.weigh_short (.Residues x) mask w ⦃ r => ∃ v, r = .Short v ∧ RedS v.val ∧
      v.val.map resS = List.zipWith (fun a b => L * (a - b)) (x.val.map resS) y ⦄ := by
  rw [cap_eq] at hc
  obtain ⟨e0, r1, l1, ly, ey⟩ : psOf mask = [] ∧ RedS (residuesIn mask) ∧ (residuesIn mask).length ≤ x.val.length ∧ y.length = x.val.length ∧
      ∀ j < x.val.length, y[j]! = resS (residuesIn mask)[j]! := by
    cases mask <;> try exact hm.elim
    · obtain rfl : y = _ := hm
      exact ⟨rfl, nofun, Nat.zero_le _, by simp, fun j hj => by rw [resS_past (Nat.zero_le _)]; simp [hj]⟩
    · obtain ⟨a, b, rfl⟩ := hm
      exact ⟨rfl, b, a.le, by simpa using a, fun j hj => get_map (a ▸ hj)⟩
  refine spec_mono (weigh_words W _ mask w hw (all := x.val) (by simp [residuesIn, psOf, flat]) (by omega) rx r1 (e0 ▸ nofun) l1
    (by simp [e0])) ?_
  rintro _ ⟨v, rfl, lv, rv, p⟩
  refine ⟨v, rfl, rv, (all_of (G := fun _ => True) (by simp [lv, ly]) fun j hj => ⟨trivial, ?_⟩).2⟩
  rw [p j (by omega), get_zip _ (by simp; omega) (by omega), get_map (by omega), ey j (by omega), e0, resS_past (l := flat []) (Nat.zero_le _),
    sub_zero]

theorem cast_inP (x : U32) : (x.val : P26) = inP (resS x) := (map_natCast (AdjoinRoot.of _) x.val).symm
theorem weighWhole_spec (W : Words64) {mask w L} (hw : IsS w L) (x : alloc.vec.Vec fp.P) {y} (hc : x.val.length < cap) (rx : RedPs x.val)
    (hm : MaskWhole x.val.length mask y) : terms.weigh_short (.P x) mask w ⦃ r => ∃ v, r = .Short v ∧ RedS v.val ∧
      v.val.length = 26 * x.val.length ∧ pList x.val.length (nats v.val) = List.zipWith (fun a b => inP L * (a - b)) (elsP x.val) y ⦄ := by
  rw [cap_eq] at hc
  have lf := flat_length x.val
  obtain ⟨e0, r2, l2, ly, ey⟩ : residuesIn mask = [] ∧ RedPs (psOf mask) ∧ (psOf mask).length ≤ x.val.length ∧ y.length = x.val.length ∧
      ∀ i (h : i < y.length), y[i] = ∑ k ∈ range 26, inP (resS (flat (psOf mask))[26 * i + k]!) * genP ^ k := by
    cases mask <;> try exact hm.elim
    · obtain rfl : y = _ := hm
      refine ⟨rfl, nofun, Nat.zero_le _, by simp, fun i h => ?_⟩
      rw [List.getElem_replicate]
      exact (sum_eq_zero fun k _ => by rw [resS_past (Nat.zero_le _), inP, map_zero, zero_mul]).symm
    · obtain ⟨a, b, rfl⟩ := hm
      refine ⟨rfl, b, a.le, by simpa [elsP] using a, fun i h => ?_⟩
      simp only [elsP, List.getElem_map, psOf]
      rw [elP_eq]
      exact sum_congr rfl fun k hk => by rw [flat_get (by simpa [elsP] using h) (mem_range.1 hk), cast_inP]
  refine spec_mono (weigh_words W _ mask w hw (all := flat x.val) (by simp [residuesIn, psOf]) (by omega) (flat_red rx) (e0 ▸ nofun) r2
    (by simp [e0]) (by omega)) ?_
  rintro _ ⟨v, rfl, lv, rv, p⟩
  refine ⟨v, rfl, rv, lv.trans lf, List.ext_getElem (by simp [pList, elsP, ly]) fun i h1 h2 => ?_⟩
  have hi : i < x.val.length := by simpa [pList] using h1
  have cl : (((nats v.val).drop (26 * i)).take 26).length = 26 := chunk_length (by rw [nats_length, lv, lf]) hi
  simp only [pList, elsP, List.getElem_map, List.getElem_range, List.getElem_zipWith]
  rw [pOf_eq, cl, ey, elP_eq, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  have e : (((nats v.val).drop (26 * i)).take 26)[k]! = (v.val[26 * i + k]!).val := by
    rw [getElem!_pos _ k (by omega), getElem!_pos v.val _ (by omega), List.getElem_take, List.getElem_drop]
    simp [nats]
  rw [e, cast_inP, p _ (by omega), e0, resS_past (l := []) (Nat.zero_le _), sub_zero, flat_get hi hk, cast_inP]
  simp only [inP, map_mul, map_sub]
  ring

theorem weighsShort_holds : WeighsShort := fun W _ _ _ hw => ⟨fun x _ => weighShort_spec W hw x, fun x _ => weighWhole_spec W hw x⟩

end Refine.SeedEngine.Batch.Proof.Dots
