import Refine.LargeEngine.Proof.Huge.Elements
/-! # Weights of interpolation modulo 2^128 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Huge
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine Gauss

theorem sub_eq {a b : Usize} (h : b.val ≤ a.val) : ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, e, hc⟩ := spec_imp_exists (Usize.sub_spec (x := a) (y := b) h)
  exact ⟨c, e, by omega⟩
theorem prod_erase_succ {R : Type} [CommRing R] (f : ℕ → R) (i k : ℕ) : ∏ j ∈ (range (k + 1)).erase i, f j =
    if k = i then ∏ j ∈ (range k).erase i, f j else (∏ j ∈ (range k).erase i, f j) * f k := by
  rw [range_add_one]
  split
  · subst_vars; rw [erase_insert (by simp), erase_eq_of_notMem (by simp)]
  · rw [erase_insert_of_ne ‹_›, prod_insert (by simp), mul_comm]
theorem bang_push {T : Type} [Inhabited T] (l : List T) (v : T) (i : ℕ) : (l ++ [v])[i]! = if i = l.length then v else l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

variable {nodes targets : Slice Element} {x y : List (Pt .Huge)} {n : Usize} (hx : AreElems .Huge nodes.val x) (hn : n.val = x.length)
  (cap : x.length ≤ 512)
/-- Reads an element of a list as eight words, and goes on. -/
theorem read_big {β : Type} {s : Slice Element} {z : List (Pt .Huge)} (h : AreElems .Huge s.val z) (i : Usize) (hi : i.val < z.length)
    {f : Big → Result β} {Q : β → Prop} (hf : ∀ r, el r = z.getD i.val 0 → f r ⦃ Q ⦄) :
    (do let a ← Slice.index_usize s i
        let b ← huge.big a
        f b) ⦃ Q ⦄ := by
  rw [sget s i (hi.trans_eq (elems_length h).symm), bind_tc_ok]
  exact spec_bind (big_spec (elems_at h hi)) hf
include hx hn
theorem under_spec (i : Usize) (hi : i.val < x.length) {one : Big} (h1 : el one = 1) : huge.lagrange_loop0_loop0 ⟨0#usize, n⟩ nodes i one ⦃ r =>
    el r = ∏ k ∈ (range x.length).erase i.val, (x.getD i.val 0 - x.getD k 0) ⦄ := by
  unfold huge.lagrange_loop0_loop0
  refine index_loop _ (fun k (p : Big) => el p = ∏ k ∈ (range k).erase i.val, (x.getD i.val 0 - x.getD k 0)) _ _ _ _ (by simp)
    (by simpa using h1) (fun k it it' p hk e hp => ?_) fun it it' p e hp => ?_
  · simp only [huge.lagrange_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · have ne : k.val ≠ i.val := by scalar_tac
      refine read_big hx i hi fun a ha => read_big hx k (hn ▸ hk) fun b hb => spec_bind (sub_spec a b) fun d hd =>
        spec_bind (mul_spec p d) fun q hq => spec.ret ⟨_, rfl, ?_⟩
      rw [prod_erase_succ, if_neg ne, hq, hd, hp, ha, hb]
    · have q : k.val = i.val := by scalar_tac
      exact spec.ret ⟨_, rfl, by rw [prod_erase_succ, if_pos q, hp]⟩
  · simp only [huge.lagrange_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hn ▸ hp⟩
/-- The inverses of the denominators. -/
def Below (x : List (Pt .Huge)) (k : ℕ) (l : List Big) : Prop := l.length = k ∧
  ∀ i < k, el l[i]! = Ring.inverse (∏ j ∈ (range x.length).erase i, (x.getD i 0 - x.getD j 0))
include cap
theorem below_spec (W : WideInverse) {one : Big} (h1 : el one = 1) (v : alloc.vec.Vec Big) (hv : v.val = []) :
    huge.lagrange_loop0 ⟨0#usize, n⟩ nodes n one v ⦃ r => Below x x.length r.val ⦄ := by
  unfold huge.lagrange_loop0
  refine index_loop _ (fun k (p : alloc.vec.Vec Big) => Below x k p.val) _ _ _ _ (by simp)
    ⟨by simp [hv], by simp⟩ (fun i it it' p hi e hp => ?_) fun it it' p e hp => ?_
  · simp only [huge.lagrange_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (under_spec hx hn i (hn ▸ hi) h1) fun d hd => spec_bind (inverse_spec W d) fun u hu =>
      spec_bind (alloc.vec.Vec.push_spec p u (by have := @usize_big; have := hp.1; omega)) fun q hq =>
      spec.ret ⟨_, rfl, by simp [hq, hp.1], fun j hj => ?_⟩
    rw [hq, bang_push, hp.1]
    split
    · subst_vars; rw [hu, hd]
    · exact hp.2 j (by omega)
  · simp only [huge.lagrange_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hn ▸ hp⟩
/-- The products over the nodes from j on, for the last k + 1 values of j. -/
def After (x : List (Pt .Huge)) (t : Pt .Huge) (k : ℕ) (l : List Big) : Prop := l.length = x.length + 1 ∧
  ∀ j, x.length - k ≤ j → j ≤ x.length → el l[j]! = ∏ i ∈ Ico j x.length, (t - x.getD i 0)
variable (hy : AreElems .Huge targets.val y)
include hy
theorem after_spec (j : Usize) (hj : j.val < y.length) (v : alloc.vec.Vec Big) (hv : After x (y.getD j.val 0) 0 v.val) :
    huge.lagrange_loop1_loop0 ⟨0#usize, n⟩ nodes targets n v j ⦃ r => After x (y.getD j.val 0) x.length r.val ⦄ := by
  unfold huge.lagrange_loop1_loop0
  refine index_loop _ (fun k (p : alloc.vec.Vec Big) => After x (y.getD j.val 0) k p.val) _ _ _ _ (by simp) hv
    (fun k it it' p hk e hp => ?_) fun it it' p e hp => ?_
  · obtain ⟨a, e1, ha⟩ := sub_eq (a := n) (b := k) hk.le
    obtain ⟨b, e2, hb⟩ := sub_eq (a := n) (b := 1#usize) (by simp; omega)
    have hb : b.val = n.val - 1 := by simpa using hb
    obtain ⟨c, e3, hc⟩ := sub_eq (a := b) (b := k) (by omega)
    have l := hp.1
    simp only [huge.lagrange_loop1_loop0.body, e, e1, e2, e3, vget p a (by omega), vput p c (by omega), bind_tc_ok, Std.uncurry_apply_pair]
    refine read_big hy j hj fun t ht => read_big hx c (by omega) fun u hu => spec_bind (sub_spec t u) fun d hd =>
      spec_bind (mul_spec _ d) fun q hq => spec.ret ⟨_, rfl, by simp [l], fun i h1 h2 => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega)]
    split
    · subst_vars
      rw [hq, hd, ht, hu, hp.2 a.val (by omega) (by omega), prod_eq_prod_Ico_succ_bot (show c.val < x.length by omega), mul_comm,
        show c.val + 1 = a.val by omega]
    · exact hp.2 i (by omega) h2
  · simp only [huge.lagrange_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hn ▸ hp⟩
theorem weights_spec (j : Usize) (hj : j.val < y.length) {below out after : alloc.vec.Vec Big} {one : Big} (h1 : el one = 1)
    (hb : Below x x.length below.val) (ha : After x (y.getD j.val 0) x.length after.val) {w} (ho : List.Forall₂ IsBig out.val w)
    (hw : w.length ≤ 2 ^ 20) : huge.lagrange_loop1_loop1 ⟨0#usize, n⟩ nodes targets below out after j one ⦃ r =>
      List.Forall₂ IsBig r.val (w ++ (List.range x.length).map (weightAt x (y.getD j.val 0))) ⦄ := by
  unfold huge.lagrange_loop1_loop1
  refine index_loop _ (fun k (p : alloc.vec.Vec Big × Big) =>
      List.Forall₂ IsBig p.1.val (w ++ (List.range k).map (weightAt x (y.getD j.val 0))) ∧
      el p.2 = ∏ i ∈ range k, (y.getD j.val 0 - x.getD i 0)) _ _ _ _ (by simp) ⟨by simpa using ho, by simpa using h1⟩ ?_ ?_
  · rintro i it it' ⟨p, f⟩ hi e ⟨hp, hf⟩
    dsimp only at hp hf
    obtain ⟨a, e1, h⟩ := add_eq (a := i) (b := 1#usize) (by simp; omega)
    have h : a.val = i.val + 1 := by simpa using h
    have l1 := hb.1
    have l2 := ha.1
    have l3 : p.val.length = w.length + i.val := by simpa using hp.length_eq
    simp only [huge.lagrange_loop1_loop1.body, e, e1, vget below i (by omega), vget after a (by omega), bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (mul_spec _ _) fun u hu => spec_bind (mul_spec _ u) fun v hv =>
      spec_bind (alloc.vec.Vec.push_spec p v (by have := @usize_big; omega)) fun q hq =>
      read_big hy j hj fun t ht => read_big hx i (by omega) fun s hs => spec_bind (sub_spec t s) fun d hd =>
      spec_bind (mul_spec f d) fun g hg => spec.ret ⟨(q, g), rfl, ?_, ?_⟩
    · rw [hq, List.range_succ, List.map_append, ← List.append_assoc]
      refine List.rel_append hp (.cons (big_iff.2 ?_) .nil)
      rw [hv, hu, hf, hb.2 _ (by omega), ha.2 _ (by omega) (by omega), h, weightAt_eq x _ (by omega)]
    · rw [hg, hf, hd, ht, hs, prod_range_succ]
  · rintro it it' ⟨p, f⟩ e ⟨hp, -⟩
    simp only [huge.lagrange_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hn ▸ hp⟩
theorem table_spec (cap' : y.length ≤ 512) (m : Usize) (hm : m.val = y.length) {below out after : alloc.vec.Vec Big} {one : Big}
    (h1 : el one = 1) (hb : Below x x.length below.val) (ha : After x 0 0 after.val) (ho : out.val = []) :
    huge.lagrange_loop1 ⟨0#usize, m⟩ nodes targets n one below out after ⦃ r => List.Forall₂ IsBig r.val (weightTable x y) ⦄ := by
  have last : ∀ {t t' k l}, After x t k l → After x t' 0 l := fun h => ⟨h.1, fun j h1 h2 => by
    rw [show j = x.length by omega, h.2 _ (by omega) le_rfl]; simp⟩
  unfold huge.lagrange_loop1
  refine index_loop _ (fun k (p : alloc.vec.Vec Big × alloc.vec.Vec Big) =>
      List.Forall₂ IsBig p.1.val (weightTable x (y.take k)) ∧ After x 0 0 p.2.val) _ _ _ _ (by simp)
      ⟨by simp [ho, weightTable], ha⟩ ?_ ?_
  · rintro j it it' ⟨p, f⟩ hj e ⟨hp, hf⟩
    simp only [huge.lagrange_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have hw : (weightTable x (y.take j.val)).length ≤ 2 ^ 20 := by
      rw [weightTable_length]
      exact (Nat.mul_le_mul (show _ ≤ 512 by simp; omega) cap).trans (by norm_num)
    refine spec_bind (after_spec hx hn cap hy j (hm ▸ hj) f (last hf)) fun f' hf' =>
      spec_bind (weights_spec hx hn cap hy j (hm ▸ hj) h1 hb hf' hp hw) fun p' hp' => spec.ret ⟨(p', f'), rfl, ?_, last hf'⟩
    rwa [weightTable_succ x y (hm ▸ hj)]
  · rintro it it' ⟨p, f⟩ e ⟨hp, -⟩
    simp only [huge.lagrange_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, by rwa [hm, List.take_length] at hp⟩
omit hn
theorem lagrange_spec (W : WideInverse) (cap' : y.length ≤ 512) :
    huge.lagrange nodes targets ⦃ r => List.Forall₂ IsBig r.val (weightTable x y) ⦄ := by
  have hn : nodes.len.val = x.length := by simpa using elems_length hx
  have hm : targets.len.val = y.length := by simpa using elems_length hy
  obtain ⟨a, e1, -⟩ := mul_eq (a := nodes.len) (b := targets.len) (by rw [hn, hm]; exact (Nat.mul_le_mul cap cap').trans_lt (by norm_num))
  obtain ⟨b, e2, hb⟩ := add_eq (a := nodes.len) (b := 1#usize) (by rw [hn]; simp; omega)
  have hb : b.val = x.length + 1 := by rw [hb, hn]; rfl
  unfold huge.lagrange
  refine constant_big 1#u64 (by simp) fun one h1 => ?_
  have h1 : el one = 1 := by simpa using h1
  simp only [e1, e2, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ ?_) fun f ⟨hf, _⟩ => spec_bind (below_spec hx hn cap W h1 _ rfl) fun l hl =>
    table_spec hx hn cap hy cap' _ hm h1 hl ⟨by simp [hf, hb], fun j h1' h2 => ?_⟩ rfl
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU128 one fun _ _ => rfl)
    exact e
  · rw [hf, bang_replicate _ (by omega), h1, show j = x.length by omega]; simp

end Refine.LargeEngine.Proof.Huge
