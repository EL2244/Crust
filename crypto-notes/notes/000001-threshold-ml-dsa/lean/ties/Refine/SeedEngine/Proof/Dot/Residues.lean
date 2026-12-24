import Refine.SeedEngine.Proof.Dot.Sums
/-! # Dots modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem all_sums_spec (W : Words64) (x y : Slice U32) (d : Dot) (out : Slice U32) (hd : DotOk d) (hx : RedS x.val) (hy : RedS y.val)
    (lx : x.val.length = d.rows.val * (d.inner.val * d.outer.val)) (ly : y.val.length = d.cols.val * (d.inner.val * d.outer.val))
    (lo : out.val.length = d.rows.val * d.cols.val * d.outer.val) (hz : ∀ j : ℕ, (out.val[j]!).val = 0) :
    terms.dot.all_sums x y d out ⦃ r => r.val.length = out.val.length ∧ ∀ j < out.val.length, (r.val[j]!).val =
      (∑ t ∈ range d.inner.val, (x.val[j / d.outer.val / d.cols.val * (d.inner.val * d.outer.val) + (t * d.outer.val + j % d.outer.val)]!).val *
        (y.val[j / d.outer.val % d.cols.val * (d.inner.val * d.outer.val) + (t * d.outer.val + j % d.outer.val)]!).val) % 1021 ⦄ := by
  have M := umax W
  obtain ⟨ho, hr, hc, hi⟩ := hd.sizes
  have big := Nat.mul_le_mul hi.2 ho.2
  have big' := Nat.mul_le_mul hr.2 hc.2
  have := x.property
  have := y.property
  have := out.property
  have o1 := ho.1
  have c1 := hc.1
  unfold terms.dot.all_sums terms.dot.all_sums_loop
  step as ⟨len, hlen⟩
  step as ⟨n, hn⟩
  rw [← hlen] at lx ly ⊢
  rw [← hn] at lo
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = out.val.length ∧ ∀ j : ℕ, (r.val[j]!).val = if j / d.outer.val < k then
      (∑ t ∈ range d.inner.val, (x.val[j / d.outer.val / d.cols.val * len.val + (t * d.outer.val + j % d.outer.val)]!).val *
        (y.val[j / d.outer.val % d.cols.val * len.val + (t * d.outer.val + j % d.outer.val)]!).val) % 1021 else 0) _ _ _ out (by simp)
    ⟨rfl, by simpa using hz⟩ ?_ ?_
  · rintro i it it' s hi' e ⟨l, p⟩
    have hw := plane_le (w := d.outer.val) hi'
    have w1 := plane_le (w := len.val) ((Nat.div_lt_iff_lt_mul c1).2 (hn ▸ hi'))
    have w2 := plane_le (w := len.val) (Nat.mod_lt i.val c1)
    simp only [terms.dot.all_sums_loop.body, e, bind_tc_ok]
    step as ⟨i4, h4⟩
    rw [← h4] at w1
    step as ⟨r, hr'⟩
    step as ⟨i5, h5⟩
    rw [← h5] at w2
    step as ⟨c, hc'⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have e8 : i7.val * d.outer.val = i.val * d.outer.val + d.outer.val := by rw [h7, Nat.add_mul, one_mul]
    step as ⟨i8, h8⟩
    step as ⟨dst, back, g1, g2, g3⟩
    step as ⟨i9, h9⟩
    step as ⟨u, g4, g5⟩
    step as ⟨i10, h10⟩
    step as ⟨v, g6, g7⟩
    have ld : dst.val.length = d.outer.val := by have : dst.val.length = _ := g2; omega
    have lu : u.val.length = len.val := by have : u.val.length = _ := g5; omega
    have lv : v.val.length = len.val := by have : v.val.length = _ := g7; omega
    refine spec_bind (sums_spec W dst u v d.inner (g4 ▸ red_slice hx _ _) (g6 ▸ red_slice hy _ _) hi (by rw [lu, ld, hlen])
      (by rw [lv, ld, hlen]) fun o => ?_) fun q ⟨q1, q2⟩ => ?_
    · by_cases b : o < d.outer.val
      · rw [g1, List.getElem!_slice _ _ _ _ (by omega), p, if_neg]
        rw [h6, (in_run o1).1 ⟨Nat.le_add_right .., by omega⟩]; omega
      · rw [getElem!_neg dst.val o (by omega)]; rfl
    rw [ld] at q1 q2
    have hs : (back q).val = s.val.setSlice! i6.val q.val := by rw [g3]; simp
    refine (spec_ok _).2 ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun j => ?_⟩
    rw [hs, get_setSlice (by omega), q1, h6]
    by_cases b : j / d.outer.val = i.val
    · have lt := Nat.mod_lt j o1
      rw [if_pos ((in_run o1).2 b), if_pos (by omega), run_mod b, b, q2 _ lt, prods, ← range_eq_Ico, ← h4, ← h5, ← hr', ← hc']
      refine congrArg (· % 1021) (sum_congr rfl fun t ht => ?_)
      have := plane_le (w := d.outer.val) (mem_range.1 ht)
      rw [g4, g6, List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega)]
    · rw [if_neg fun h => b ((in_run o1).1 h), p j]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨l, p⟩
    simp only [terms.dot.all_sums_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun j hj => by rw [p j, if_pos ((Nat.div_lt_iff_lt_mul o1).2 (lo ▸ hj))]⟩

theorem sideLane_le {l : List U32} (h : RedS l) (v : View) (n i b o : ℕ) : sideLane (nats l) v n i b o ≤ 1020 := by
  unfold sideLane
  cases entryOf v ((nats l).length / n) i b with
  | none => exact Nat.zero_le _
  | some e => rw [Option.elim_some, nats_getD]; exact red_get h _
theorem sideLane_cast (l : List U32) (v : View) (n i b o : ℕ) :
    ((sideLane (nats l) v n i b o : ℕ) : Fs) = sideLane (l.map resS) v n i b o := by
  unfold sideLane
  rw [nats_length, List.length_map]
  cases entryOf v (l.length / n) i b with
  | none => exact Nat.cast_zero
  | some e =>
    rw [Option.elim_some, Option.elim_some]
    by_cases c : e * n + o < l.length <;> simp [nats, resS, List.getD_eq_getElem?_getD, c]
theorem laid_red {l r : List U32} (h : RedS l) {v count inner n} (e : nats r = laid (nats l) v count inner n) : RedS r := fun x hx => by
  have : x.val ∈ laid (nats l) v count inner n := e ▸ List.mem_map_of_mem hx
  obtain ⟨t, -, ht⟩ := List.mem_map.1 this
  exact ht ▸ Nat.lt_succ_of_le (sideLane_le h ..)
theorem laid_get {R : Type} [Zero R] (x : List R) (v : View) {count inner n i b o : ℕ} (hi : i < count) (hb : b < inner) (ho : o < n) :
    (laid x v count inner n).getD (i * (inner * n) + (b * n + o)) 0 = sideLane x v n i b o := by
  have e : i * (inner * n) + (b * n + o) = o + (b + i * inner) * n := by ring
  have lt : o + (b + i * inner) * n < count * inner * n := by
    have := plane_le (w := n) (show b + i * inner < count * inner by have := plane_le (w := inner) hi; omega)
    omega
  rw [e, laid, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, Nat.add_mul_div_right _ _ (by omega),
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho, Nat.zero_add, Nat.add_mul_div_right _ _ (by omega),
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, Nat.zero_add]

theorem residues_spec (W : Words64) (left right : Slice U32) (d : Dot) (hd : DotOk d) (hl : RedS left.val) (hr : RedS right.val)
    (ll : left.val.length < cap) (lr : right.val.length < cap) : terms.dot.residues left right d ⦃ r =>
      RedS r.val ∧ r.val.map resS = dotLanes d (left.val.map resS) (right.val.map resS) ⦄ := by
  have M := umax W
  obtain ⟨ho, hr', hc, hi⟩ := hd.sizes
  have big := Nat.mul_le_mul hr'.2 hc.2
  have lanes := hd.lanes
  rw [cap_eq] at ll lr lanes
  unfold terms.dot.residues
  refine spec_bind (side_spec W left d.left d.rows d (by omega) hd.left hr'.2 hi ho) fun x hx => ?_
  refine spec_bind (side_spec W right d.right d.cols d (by omega) hd.right hc.2 hi ho) fun y hy => ?_
  step as ⟨i, h1⟩
  rw [← h1] at lanes
  step as ⟨n, hn⟩
  refine spec_bind (fromElem_spec _ _ rfl n) fun o eo => ?_
  have eo : o.slice.val = List.replicate n.val 0#u32 := eo
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have lo : o.slice.val.length = d.rows.val * d.cols.val * d.outer.val := by rw [eo, List.length_replicate, hn, h1]
  refine spec_bind (all_sums_spec W x.val.deref y.val.deref d o.slice hd (by rw [deref_val]; exact laid_red hl hx) (by rw [deref_val]; exact laid_red hr hy)
    (by simpa [laid, Nat.mul_assoc] using congrArg List.length hx) (by simpa [laid, Nat.mul_assoc] using congrArg List.length hy) lo
    fun j => by rw [eo]; by_cases c : j < n.val <;> simp [c]) fun r ⟨l, p⟩ => (spec_ok _).2 ?_
  rw [lo] at l p
  show RedS r.val ∧ r.val.map resS = _
  refine ⟨red_of fun j hj => by rw [p j (by omega)]; omega, List.ext_getElem (by simp [dotLanes, l]) fun j h1 h2 => ?_⟩
  have hj : j < r.val.length := by simpa using h1
  have a1 : j / d.outer.val < d.rows.val * d.cols.val := (Nat.div_lt_iff_lt_mul ho.1).2 (l ▸ hj)
  simp only [dotLanes, List.getElem_map, List.getElem_range]
  rw [resS, ← getElem!_pos r.val j hj, p j (l ▸ hj), ZMod.natCast_mod, Nat.cast_sum, dotLane]
  refine sum_congr rfl fun t ht => ?_
  rw [deref_val, deref_val, ← nats_getD, ← nats_getD, hx, hy,
    laid_get _ _ ((Nat.div_lt_iff_lt_mul hc.1).2 a1) (mem_range.1 ht) (Nat.mod_lt _ ho.1),
    laid_get _ _ (Nat.mod_lt _ hc.1) (mem_range.1 ht) (Nat.mod_lt _ ho.1), Nat.cast_mul, sideLane_cast, sideLane_cast]

theorem readShort_spec {s w x} (h : HasShort s w x) {β : Type} {f : Slice U32 → Result β} {post : β → Prop}
    (hf : ∀ l : Slice U32, RedS l.val → l.val.map resS = x → l.val.length < cap → f l ⦃ post ⦄) :
    (do let d ← store.Store.point s w; let l ← store.Data.residues d; f l) ⦃ post ⦄ := by
  obtain ⟨c, l, e, r, rfl⟩ := h
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  refine spec_bind (point_spec s w lt) fun d hd => ?_
  rw [hd, e]
  simp only [store.Data.residues, bind_tc_ok]
  exact hf _ (by rwa [deref_val]) (by rw [deref_val]) (by simpa using c)
theorem stored_spec (W : Words64) {s d x y} (hd : DotOk d) (hx : HasShort s d.left.wire x) (hy : HasShort s d.right.wire y) :
    terms.dot.stored s d ⦃ r => RedS r.val ∧ r.val.map resS = dotLanes d x y ⦄ := by
  unfold terms.dot.stored
  refine readShort_spec hx fun a ra ea la => readShort_spec hy fun b rb eb lb => ?_
  rw [← ea, ← eb]
  exact residues_spec W a b d hd ra rb la lb

theorem dotsShort_holds : DotsShort := by
  intro W s d x hd hx
  refine ⟨fun y hy => stored_spec W hd hx hy, fun e u v he hu hv => ?_⟩
  unfold terms.dot.shorts
  refine readShort_spec hx fun a ra ea la => spec_bind (stored_spec W he hu hv) fun z ⟨rz, ez⟩ => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [← ea, ← ez, ← deref_val z]
  refine residues_spec W a z.deref d hd ra (by rwa [deref_val]) la ?_
  have := congrArg List.length ez
  rw [List.length_map, dotLanes, List.length_map, List.length_range] at this
  rw [deref_val, this]
  exact he.lanes

end Refine.SeedEngine.Batch.Proof.Dots
