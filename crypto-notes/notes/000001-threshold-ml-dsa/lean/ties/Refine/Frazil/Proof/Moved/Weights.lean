import Refine.Frazil.Proof.Moved.Kernels
import Refine.Frazil.Proof.Sources.Weights
import Refine.Frazil.Proof.Draw.Ring
/-! # The columns of weights -/
noncomputable section
namespace Refine.Frazil.Moved
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open frazil.keygen.moved (Masks)
open Refine.SeedEngine.Large (P IsP pointP Fp RedP resP)
open Refine.Frazil.Sources (get_set)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Residue (at_spec slice_at_spec)


/-- The keys serve a row. -/
structure Good (σ : Source) (p : Profile) : Prop where
  words : Words64
  fit : Seeded σ.keys
  listed : Tabled p
  serves : Serves σ.keys.terms p
/-- The weights of a set modulo P, modulo q at -s, and in slot s. -/
def onP (σ : Source) (U : ℕ) : Fp := phi pointP 0 U σ.me
def onQ (σ : Source) (s U : ℕ) : Fq := phi pointQ (-(s : Fq)) U σ.me
def onG (σ : Source) (n s U : ℕ) : GR σ.deg n := phi (pointG σ.deg n) (slotG σ.keys.terms n s) U σ.me
/-- Weight number v of a set, as a number. -/
def weight (σ : Source) (p : Profile) (v U : ℕ) : ℕ :=
  if v = 0 then (onP σ U).val % 2 ^ 25 else if v = 1 then (onP σ U).val / 2 ^ 25 else if v < 3 + movedLanes p then (onQ σ (v - 2) U).val
  else (coordsG σ.deg 32 (onG σ 32 ((v - (3 + movedLanes p)) / σ.deg) U))[(v - (3 + movedLanes p)) % σ.deg]!
/-- The number of columns. -/
def columns (σ : Source) (p : Profile) : ℕ := 3 + movedLanes p + σ.deg * p.slots.val
structure IsOver (σ : Source) (p : Profile) (o : keygen.moved.Weights) : Prop where
  large : WeighsP σ.keys o.p
  long : o.q.val.length = 1 + movedLanes p ∧ ∀ s (h : s < o.q.val.length), WeighsQ σ.keys s o.q.val[s]
  ring : o.ring.val.length = p.slots.val ∧ ∀ s (h : s < o.ring.val.length), WeighsG σ.keys s o.ring.val[s]
  m : o.m.val = σ.deg
variable {σ : Source} {p : Profile}
theorem Good.lanes_le (G : Good σ p) : movedLanes p ≤ 11 := by
  have := G.listed.lanes_le; unfold movedLanes; split <;> omega
theorem Good.degree (G : Good σ p) : Degree σ.deg := (degree_of G.fit.valid).1
theorem Good.slots (G : Good σ p) : σ.keys.terms.slots.val = p.slots.val := by rw [G.serves.2.2]
theorem coords_along {m n : ℕ} (hm : Degree m) (hn : 1 ≤ n) (a : ℕ → ℕ) {c : ℕ} (hc : c < m) :
    (coordsG m n (along (genG m n) m a))[c]! = a c % 2 ^ n := coordsOn_get (monic_G hm n) (degree_G hm hn) a hc
theorem weight_ring (G : Good σ p) (s U : ℕ) {c : ℕ} (hc : c < σ.deg) :
    weight σ p (3 + movedLanes p + (σ.deg * s + c)) U = (coordsG σ.deg 32 (onG σ 32 s U))[c]! := by
  rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.add_zero]
theorem weight_lt (σ : Source) (p : Profile) {v : ℕ} (U : ℕ) (h : v < 3 + movedLanes p) : weight σ p v U < 2 ^ 25 := by
  have a : (onP σ U).val < 506115506930881 := Large.P_eq ▸ ZMod.val_lt _
  have b : (onQ σ (v - 2) U).val < 8380417 := ZMod.val_lt _
  unfold weight; split_ifs <;> omega
/-- The coordinates at the width 32 give the weight at each smaller width. -/
theorem WeighsG.narrow (G : Good σ p) {s : ℕ} {o} (h : WeighsG σ.keys s o) (U : U32) (hU : U.val < 2 ^ σ.keys.terms.n.val) :
    draw.OverRing.of o U ⦃ x => (∀ c < σ.deg, (x.val[c]!).val = weight σ p (3 + movedLanes p + (σ.deg * s + c)) U.val) ∧
      ∀ n ≤ 32, along (genG σ.deg n) σ.deg (fun c => weight σ p (3 + movedLanes p + (σ.deg * s + c)) U.val) = onG σ n s U.val ⦄ := by
  refine spec_mono (h U hU) fun x ⟨_, hx⟩ => ?_
  have e : ∀ c < σ.deg, (x.val[c]!).val = weight σ p (3 + movedLanes p + (σ.deg * s + c)) U.val := fun c hc => by
    have h32 : along (genG σ.deg 32) σ.deg ((nats x.val)[·]!) = onG σ 32 s U.val := hx 32 le_rfl
    rw [weight_ring G s _ hc, ← h32, coords_along G.degree (by norm_num) _ hc, Gr.nats_at, Nat.mod_eq_of_lt (show (x.val[c]!).val < 2 ^ 32 from (x.val[c]!).hBounds)]
  exact ⟨e, fun n hn => (along_congr _ fun c hc => by rw [← e c hc, Gr.nats_at]).trans (hx n hn)⟩

theorem new_spec (G : Good σ p) : keygen.moved.Weights.new p σ.keys ⦃ IsOver σ p ⦄ := by
  have := G.lanes_le
  have := G.listed.sizes
  have := usize_big
  unfold keygen.moved.Weights.new keygen.moved.Weights.new_loop0 keygen.moved.Weights.new_loop1
  rw [fixed_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun n : Usize => n.val = 1 + movedLanes p) ?_ fun n hn => ?_
  · unfold movedLanes at *
    by_cases c : Fixed p <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at *
    · simp
    · step with lanes_on G.listed as ⟨l, hl⟩
      step as ⟨n, hn⟩
      omega
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec sources.OverQ) => v.val.length = j ∧ ∀ s (h : s < v.val.length), WeighsQ σ.keys s v.val[s])
    (fun v => v.val.length = 1 + movedLanes p ∧ ∀ s (h : s < v.val.length), WeighsQ σ.keys s v.val[s]) _ _ _ (by simp) (by simp) ?_ ?_) fun q hq => ?_
  · rintro s it it' v hs e ⟨lv, pv⟩
    simp only [keygen.moved.Weights.new_loop0.body, e, bind_tc_ok]
    refine spec_bind (Sources.overQ_spec G.fit s (by omega)) fun o ho => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, lv], fun t ht => ?_⟩
    simp only [hw, List.getElem_append]
    split
    · exact pv _ _
    · obtain rfl : t = s.val := by simp [hw] at ht; omega
      simpa using ho
  · rintro it it' v e ⟨lv, pv⟩
    simp only [keygen.moved.Weights.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, pv⟩
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec draw.OverRing) => v.val.length = j ∧ ∀ s (h : s < v.val.length), WeighsG σ.keys s v.val[s])
    (fun v => v.val.length = p.slots.val ∧ ∀ s (h : s < v.val.length), WeighsG σ.keys s v.val[s]) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · rintro s it it' v hs e ⟨lv, pv⟩
    simp only [keygen.moved.Weights.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (Draw.ringWeights_holds G.words _ G.fit s (G.slots ▸ hs)) fun o ho => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, lv], fun t ht => ?_⟩
    simp only [hw, List.getElem_append]
    split
    · exact pv _ _
    · obtain rfl : t = s.val := by simp [hw] at ht; omega
      simpa using ho
  · rintro it it' v e ⟨lv, pv⟩
    simp only [keygen.moved.Weights.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lv, pv⟩
  refine spec_bind (Sources.overP_spec G.fit) fun o ho => ?_
  refine spec_bind (Proof.small_on G.listed) fun e he => ?_
  exact (spec_ok _).2 ⟨ho, hq, hr, he.2.1.trans G.serves.deg.symm⟩

/-- Entry k of column v. -/
def cell (w : List Column) (v k : ℕ) : ℕ := ((w[v]!).val[k]!).val
/-- Writes entry k of column v. -/
theorem cell_set (w : Slice Column) (v k : Usize) (x : U32) (hv : v.val < w.val.length) (hk : k.val < 8) {a a1 : Column} {back : Column → Slice Column}
    (ha : a = w.val[v.val]) (hback : back = w.set v) (ha1 : a1 = a.set k x) : (back a1).val.length = w.val.length ∧
      ∀ c d, cell (back a1).val c d = if c = v.val ∧ d = k.val then x.val else cell w.val c d := by
  refine ⟨by simp [hback], fun c d => ?_⟩
  rw [cell, hback, Slice.set_val_eq, get_set _ _ _ _ hv]
  by_cases c1 : c = v.val
  · rw [if_pos c1, ha1, Array.set_val_eq, get_set _ _ _ _ (by simpa using hk)]
    by_cases c2 : d = k.val
    · simp [c1, c2]
    · rw [if_neg c2, if_neg (by tauto), cell, c1, ha, getElem!_pos w.val _ hv]
  · rw [if_neg c1, if_neg (by tauto), cell]
theorem put_planes_spec (x : Column) (k : Usize) (w : Slice Column) (hk : k.val < 8) (hw : w.val.length ≤ 8) :
    keygen.moved.put_planes x k w ⦃ r => r.val.length = w.val.length ∧
      ∀ a b, cell r.val a b = if a < w.val.length ∧ b = k.val then (x.val[a]!).val else cell w.val a b ⦄ := by
  unfold keygen.moved.put_planes keygen.moved.put_planes_loop
  refine index_loop _ (fun j (r : Slice Column) => r.val.length = w.val.length ∧
    ∀ a b, cell r.val a b = if a < j ∧ b = k.val then (x.val[a]!).val else cell w.val a b) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' r hc e ⟨l, q⟩
    have hc : c.val < w.val.length := by simpa using hc
    simp only [keygen.moved.put_planes_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec x c (by simp; omega)) fun y hy => ?_
    step as ⟨a_l1, back_l1, ha_l1, hb_l1⟩
    step as ⟨c_l1, hc_l1⟩
    obtain ⟨l1, q'⟩ := cell_set r c k y (by omega) hk ha_l1 hb_l1 hc_l1
    refine ⟨_, rfl, l1.trans l, fun a b => ?_⟩
    rw [q', q, hy]
    split_ifs <;> first | rfl | omega | (subst_vars; simp_all)
  · rintro it it' r e h
    simp only [keygen.moved.put_planes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
/-- The columns under n hold the weights of U in row k. -/
def Put (σ : Source) (p : Profile) (U k n : ℕ) (w r : List Column) : Prop :=
  r.length = w.length ∧ ∀ a b, cell r a b = if a < n ∧ b = k then weight σ p a U else cell w a b
theorem put_spec (G : Good σ p) {o} (ho : IsOver σ p o) (U : U32) (hU : U.val < 2 ^ σ.keys.terms.n.val) (k : Usize) (hk : k.val < 8)
    (w : Slice Column) (hw : w.val.length = columns σ p) :
    keygen.moved.Weights.put o U k w ⦃ r => Put σ p U.val k.val (columns σ p) w.val r.val ⦄ := by
  have := G.lanes_le
  have := G.listed.sizes
  have hd := G.degree.bounds
  have big := usize_big
  have hm := ho.m
  have hc : σ.deg * p.slots.val ≤ 8 * 9 := Nat.mul_le_mul (by omega) (by omega)
  unfold columns at hw
  unfold keygen.moved.Weights.put keygen.moved.Weights.put_loop0 keygen.moved.Weights.put_loop1
  refine spec_bind (ho.large U hU) fun y hy => ?_
  have hy' : y.val = (onP σ U.val).val := hy.val
  have yP : y.val < 506115506930881 := Large.P_eq ▸ hy.1
  simp only [lift, bind_tc_ok]
  step as ⟨a_l1, back_l1, ha_l1, hb_l1⟩
  step as ⟨c_l1, hc_l1⟩
  obtain ⟨l1, q1⟩ := cell_set w 0#usize k _ (by simp; omega) hk ha_l1 hb_l1 hc_l1
  generalize back_l1 c_l1 = w1 at *
  step as ⟨z, hz⟩
  step as ⟨a_l2, back_l2, ha_l2, hb_l2⟩
  step as ⟨c_l2, hc_l2⟩
  obtain ⟨l2, q2⟩ := cell_set w1 1#usize k _ (by simp; omega) hk ha_l2 hb_l2 hc_l2
  generalize back_l2 c_l2 = w2 at *
  have p2 : Put σ p U.val k.val 2 w.val w2.val := ⟨l2.trans l1, fun a b => by
    have e0 : (UScalar.cast .U32 y &&& 33554431#u32).val = y.val % 2 ^ 25 := by
      rw [Scalar.and_low (k := 25) (by simp), UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
    have e1 : (UScalar.cast .U32 z).val = y.val / 2 ^ 25 := by
      rw [UScalar.cast_val_eq, hz, Nat.shiftRight_eq_div_pow]; simp only [UScalarTy.numBits]; omega
    rw [q2, q1, e0, e1, weight, hy']
    simp only [UScalar.ofNatCore_val_eq]
    split_ifs <;> first | rfl | omega⟩
  refine spec_bind (index_loop _ (fun j (r : Slice Column) => Put σ p U.val k.val (2 + j) w.val r.val)
    (fun r => Put σ p U.val k.val (3 + movedLanes p) w.val r.val) _ _ _ (by simp) (by simpa using p2) ?_ ?_) fun w3 p3 => ?_
  · rintro s it it' r hs e ⟨l, q⟩
    have hs : s.val < o.q.val.length := by simpa using hs
    have := ho.long.1
    simp only [keygen.moved.Weights.put_loop0.body, e, bind_tc_ok]
    step as ⟨oq, hoq⟩
    refine spec_bind (ho.long.2 s.val hs U hU |> (hoq ▸ ·)) fun x hx => ?_
    step as ⟨i, hi⟩
    step as ⟨a_l1, back_l1, ha_l1, hb_l1⟩
    step as ⟨c_l1, hc_l1⟩
    obtain ⟨l1, q'⟩ := cell_set r i k x (by omega) hk ha_l1 hb_l1 hc_l1
    refine ⟨_, rfl, l1.trans l, fun a b => ?_⟩
    rw [q', q]
    by_cases c : a = i.val ∧ b = k.val
    · rw [if_pos c, if_pos (by omega), weight, if_neg (by omega), if_neg (by omega), if_pos (by omega), show a - 2 = s.val by omega, onQ]
      rw [show σ.me = σ.keys.me.val from rfl, ← hx.2, res, ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [keygen.moved.Weights.put_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, ho.long.1, ← Nat.add_assoc] at h⟩
  refine index_loop _ (fun j (r : Slice Column) => Put σ p U.val k.val (3 + movedLanes p + σ.deg * j) w.val r.val) _ _ _ _ (by simp) (by simpa using p3) ?_ ?_
  · rintro s it it' r hs e ⟨l, q⟩
    have hs : s.val < o.ring.val.length := by simpa using hs
    have := ho.long.1
    have hs' : σ.deg * (s.val + 1) ≤ σ.deg * p.slots.val := Nat.mul_le_mul_left _ (by have := ho.ring.1; omega)
    rw [Nat.mul_succ] at hs'
    simp only [keygen.moved.Weights.put_loop1.body, e, bind_tc_ok]
    step as ⟨og, hog⟩
    refine spec_bind (WeighsG.narrow G (ho.ring.2 s.val hs) U hU |> (hog ▸ ·)) fun x ⟨hx, _⟩ => ?_
    step as ⟨i2, h2⟩
    refine spec_bind (Usize.mul_spec (x := o.m) (y := s) (by rw [hm]; omega)) fun i3 h3 => ?_
    rw [hm] at h3
    rw [vec_len_val] at h2
    step as ⟨i4, h4⟩
    step as ⟨s1, back, hs1, l1', hback⟩
    have l1' : s1.val.length = r.val.length - i4.val := by simp [hs1]
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨o.m⟩ s1 (by simp only [Slice.length]; omega) as ⟨s2, back1, hs2, l2', hback1⟩
    have l2' : s2.val.length = σ.deg := by simp only [Slice.length] at l2'; omega
    refine spec_bind (put_planes_spec x k s2 hk (by omega)) fun s3 ⟨l3, q3⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, l], fun a b => ?_⟩
    rw [cell, hback, put_get _ _ _ (by simp [hback1]; omega), hback1, List.length_setSlice!, Nat.mul_succ]
    split
    · rw [put_get _ _ _ (by omega)]
      split
      · rw [Nat.sub_zero, ← cell, q3]
        by_cases c : b = k.val
        · rw [if_pos (by omega), if_pos (by omega), hx _ (by omega)]; congr 1; omega
        · rw [if_neg (by omega), if_neg (by omega), cell, hs2, List.getElem!_slice _ _ _ _ (by omega), hs1, List.getElem!_drop,
            show i4.val + (0 + (a - i4.val)) = a by omega, ← cell, q, if_neg (by omega)]
      · rw [hs1, List.getElem!_drop, show i4.val + (a - i4.val) = a by omega, ← cell, q]
        exact if_congr (by omega) rfl rfl
    · rw [← cell, q]
      by_cases c : a < i4.val
      · exact if_congr (by omega) rfl rfl
      · rw [if_neg (by omega), if_neg (by omega)]
  · rintro it it' r e h
    simp only [keygen.moved.Weights.put_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, ho.ring.1] at h⟩

end Refine.Frazil.Moved
