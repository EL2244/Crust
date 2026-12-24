import Refine.GlazeProof.Proof.Setup
import Refine.GlazeProof.Proof.Invert
/-! # The values in an opened leaf -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

theorem Holds.part {l : List field.Fp} {x : List F} (h : Holds l x) (a b n : ℕ) (hn : b = a + n) :
    Holds (l.slice a b) (part x a n) := by
  subst hn
  rw [List.slice, Nat.add_sub_cancel_left]
  exact (h.drop a).take n
theorem Rows.length {v : List Fps} {x : List (List F)} (h : Rows v x) : v.length = x.length := List.Forall₂.length_eq h
theorem Rows.get {v : List Fps} {x : List (List F)} (h : Rows v x) {i : ℕ} (hi : i < v.length) : Holds v[i].val (x.getD i []) := by
  have hi' : i < x.length := h.length ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact List.Forall₂.get h hi hi'
theorem getD_range_map {α : Type} (f : ℕ → α) (n i : ℕ) (d : α) (h : i < n) : ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
theorem Holds.deref {v : Fps} {x : List F} (h : Holds v.val x) : Holds (alloc.vec.Vec.deref v).val x := by rwa [deref_val]
theorem Rows.deref {v : alloc.vec.Vec Fps} {x : List (List F)} (h : Rows v.val x) : Rows (alloc.vec.Vec.deref v).val x := by
  rwa [deref_val]
theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := by
  simp [lift, alloc.vec.Vec.deref_mut]
  rfl
theorem nc_le {L : Level} : L.nu ≤ 4 * L.nc := by unfold Level.nc; omega

theorem combined_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (M : Message) (sM : Shaped L M)
    (v vbar w : Slice field.Fp) (hv : Holds v.val M.v) (hb : Holds vbar.val M.vbar) (x : F)
    (hw : Holds w.val ((List.range (L.nc + L.queries)).map fun i => lagrange (L.nc + L.queries) i x))
    (i k : Usize) (hi : i.val < L.points) (hk : k.val < 4) :
    pcs.combined sh v vbar w i k ⦃ r => Canon r ∧ fp r = combined L M x i.val k.val ⦄ := by
  have big := @usize_big
  have lw : w.val.length = L.nc + L.queries := by simpa using hw.length
  have lv : v.val.length = L.points * L.nu := hv.length.trans sM.v
  have lb : vbar.val.length = L.points * 4 * L.queries := hb.length.trans sM.vbar
  obtain ⟨⟨p1, p2⟩, -, ⟨q1, q2⟩, -, -, -, n1, n2⟩ := hL
  unfold pcs.combined
  have first : pcs.combined_loop ⟨0#usize, sh.nc⟩ sh.nu sh.nc v w i k field.Fp.ZERO ⦃ r => Canon r ∧ fp r =
      ∑ c ∈ range L.nc, if k.val * L.nc + c < L.nu then lagrange (L.nc + L.queries) c x * M.v.getD (i.val * L.nu + (k.val * L.nc + c)) 0 else 0 ⦄ := by
    unfold pcs.combined_loop
    refine index_loop _ (fun j (r : field.Fp) => Canon r ∧ fp r =
      ∑ c ∈ range j, if k.val * L.nc + c < L.nu then lagrange (L.nc + L.queries) c x * M.v.getD (i.val * L.nu + (k.val * L.nc + c)) 0 else 0)
      _ _ _ _ (by simp) ⟨zero_canon, by simp [zero_fp]⟩ ?_ ?_
    · rintro c it it' r hc e ⟨h1, h2⟩
      rw [hs.nc] at hc
      have e1 := hs.nc
      have e2 := hs.nu
      have b1 : k.val * L.nc ≤ 4 * 128 := Nat.mul_le_mul (by omega) (by omega)
      have b2 : i.val * L.nu ≤ 16 * 1024 := Nat.mul_le_mul (by omega) (by omega)
      simp only [pcs.combined_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨g, hg⟩
      rw [ha, e1] at hg
      split
      · rename_i c1
        have c1 : k.val * L.nc + c.val < L.nu := by rw [← hg, ← e2]; exact c1
        step as ⟨f, hf⟩
        step as ⟨a4, h4⟩
        step as ⟨a5, h5⟩
        rw [h4, hg, e2] at h5
        have b3 : a5.val < v.val.length := by
          rw [lv, h5]
          calc i.val * L.nu + (k.val * L.nc + c.val) < (i.val + 1) * L.nu := by rw [Nat.succ_mul]; omega
            _ ≤ _ := Nat.mul_le_mul_right _ hi
        step as ⟨f1, hf1⟩
        have cf : Canon f := hf ▸ hw.canon (by omega)
        have cf1 : Canon f1 := hf1 ▸ hv.canon b3
        step as ⟨f2, c2, h6⟩
        step as ⟨r', c3, h7⟩
        refine ⟨_, rfl, c3, ?_⟩
        rw [sum_range_succ, if_pos c1, h7, h2, h6, hf, hf1, hw.get, hv.get, getD_range_map _ _ _ _ (by omega), h5]
      · rename_i c1
        have c1 : ¬ k.val * L.nc + c.val < L.nu := by rw [← hg, ← e2]; exact c1
        simp only [spec_ok]
        exact ⟨r, rfl, h1, by rw [sum_range_succ, if_neg c1, add_zero, h2]⟩
    · rintro it it' r e ⟨h1, h2⟩
      simp only [pcs.combined_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ?_
      exact ⟨r, rfl, h1, hs.nc ▸ h2⟩
  step with first as ⟨qx, cq, hq⟩
  have e1 := hs.nc
  have e3 := hs.beta
  have e4 := hs.queries
  step as ⟨a1, h1⟩
  step as ⟨a2, h2⟩
  rw [h1, e3] at h2
  have b4 : (a2.val + 1) * L.queries ≤ L.points * 4 * L.queries := Nat.mul_le_mul_right _ (by omega)
  have b5 : L.points * 4 * L.queries ≤ 16 * 4 * 64 := Nat.mul_le_mul (by omega) q2
  rw [Nat.succ_mul] at b4
  have b6 : a2.val * sh.queries.val ≤ Usize.max := by rw [e4]; omega
  step as ⟨a3, h3⟩
  rw [e4] at h3
  step as ⟨s, hs1, hs2⟩
  step as ⟨s1, ht1, ht2⟩
  step with dot_spec s s1 sh.queries _ _ (hs1 ▸ hw.drop _) (ht1 ▸ hb.drop _) (by simp [hs1]; omega) (by simp [ht1]; omega)
    as ⟨f, cf, hf⟩
  step as ⟨r, cr, hr⟩
  refine ⟨cr, ?_⟩
  rw [hr, hq, hf, combined, e4, e1, h3, h2]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have := mem_range.1 ht
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, getD_range_map _ _ _ _ (by omega)]

theorem hidden_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (M : Message) (sM : Shaped L M)
    (v vbar points : Slice field.Fp) (hv : Holds v.val M.v) (hb : Holds vbar.val M.vbar) (e : List F) (he : Holds points.val e)
    (le : e.length = L.points) (vinv : Slice Fps) (hi : IsSquare vinv.val (powers L e)⁻¹) (x : F) (w : Slice field.Fp)
    (hw : Holds w.val ((List.range (L.nc + L.queries)).map fun i => lagrange (L.nc + L.queries) i x))
    (top : Slice field.Fp) (T : List F) (ht : Holds top.val T) (k : Usize) (hk : k.val < 4) :
    pcs.hidden sh v vbar points vinv w top k ⦃ r =>
      Holds r.val (List.ofFn ((powers L e)⁻¹.mulVec fun i => combined L M x i k.val - eval T (e.getD i 0))) ⦄ := by
  have big := @usize_big
  have p2 := hL.points.2
  have e1 := hs.lp
  have lp : points.val.length = L.points := he.length.trans le
  unfold pcs.hidden
  have first : pcs.hidden_loop0 ⟨0#usize, sh.lp⟩ sh.lp sh.mu sh.beta sh.degs sh.cols sh.first sh.nu sh.nc sh.nr sh.queries sh.eta
      sh.log_n sh.lvcs v vbar points w top k (alloc.vec.Vec.with_capacity field.Fp sh.lp) ⦃ r =>
      Holds r.val ((List.range L.points).map fun i => combined L M x i k.val - eval T (e.getD i 0)) ⦄ := by
    unfold pcs.hidden_loop0
    refine index_loop _ (fun j (r : Fps) => Holds r.val ((List.range j).map fun i => combined L M x i k.val - eval T (e.getD i 0)))
      _ _ _ _ (by simp) (by simpa using Holds.nil) ?_ ?_
    · rintro i it it' r hc en h1
      have lr : r.val.length = i.val := by simpa using h1.length
      simp only [pcs.hidden_loop0.body, en, bind_tc_ok]
      step with combined_spec L hL sh hs M sM v vbar w hv hb x hw i k (by omega) hk as ⟨f, cf, hf⟩
      step as ⟨f1, hf1⟩
      have c1 : Canon f1 := hf1 ▸ he.canon (by omega)
      step with eval_spec top f1 T ht c1 as ⟨f2, c2, h2⟩
      step as ⟨f3, c3, h3⟩
      step as ⟨r', hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr, List.range_succ, List.map_append]
      exact h1.push c3 (by rw [h3, hf, h2, hf1, he.get])
    · rintro it it' r en h1
      simp only [pcs.hidden_loop0.body, en, bind_tc_ok]
      refine (spec_ok _).2 ?_
      exact ⟨r, rfl, e1 ▸ h1⟩
  step with first as ⟨rhs, hr⟩
  have lr : rhs.val.length = L.points := by simpa using hr.length
  have li : vinv.val.length = L.points := by simpa using Rows.length hi
  unfold pcs.hidden_loop1
  let y : ℕ → F := fun j => if h : j < L.points then
    ((powers L e)⁻¹.mulVec fun i => combined L M x i k.val - eval T (e.getD i 0)) ⟨j, h⟩ else 0
  refine index_loop _ (fun j (r : Fps) => Holds r.val ((List.range j).map y)) _ _ _ _ (by simp) (by simpa using Holds.nil) ?_ ?_
  · rintro j it it' r hc en h1
    have lr' : r.val.length = j.val := by simpa using h1.length
    have hj : j.val < L.points := by omega
    simp only [pcs.hidden_loop1.body, en, bind_tc_ok]
    step as ⟨row, hrow⟩
    have hrow' : Holds row.val (List.ofFn ((powers L e)⁻¹ ⟨j.val, hj⟩)) := by
      have := Rows.get hi (i := j.val) (by omega)
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at this
      exact hrow ▸ this
    have l3 : row.val.length = L.points := by simpa using hrow'.length
    step with dot_spec (alloc.vec.Vec.deref row) (alloc.vec.Vec.deref rhs) sh.lp _ _ (Holds.deref hrow') (Holds.deref hr)
      (by simp [l3, e1]) (by simp [lr, e1]) as ⟨f, cf, hf⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', List.range_succ, List.map_append]
    refine h1.push cf ?_
    rw [hf, e1]
    simp only [y, dif_pos hj, Matrix.mulVec, dotProduct]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (List.ofFn ((powers L e)⁻¹ ⟨j.val, hj⟩)).getD i 0 *
      ((List.range L.points).map fun i => combined L M x i k.val - eval T (e.getD i 0)).getD i 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [getD_range_map _ _ _ _ i.isLt, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · rintro it it' r en h1
    simp only [pcs.hidden_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ?_
    refine ⟨r, rfl, ?_⟩
    convert h1 using 1
    rw [e1]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have : i < L.points := by simpa using h1
    simp [y, this]

theorem layer_length (L : Level) (M : Message) (e T : List F) (x : F) (k : ℕ) : (layer L M e T x k).length = T.length + L.points := by
  simp [layer]

theorem rows_at_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (M : Message) (sM : Shaped L M)
    (v vbar points : Slice field.Fp) (hv : Holds v.val M.v) (hb : Holds vbar.val M.vbar) (e : List F) (he : Holds points.val e)
    (le : e.length = L.points) (vinv : Slice Fps) (hi : IsSquare vinv.val (powers L e)⁻¹)
    (cols : Slice field.Fp) (C : List F) (hc : Holds cols.val C) (lc : C.length = 64) (x : field.Fp) (cx : Canon x)
    (off : ∀ j < 128, fp x ≠ (j + 1 : ℕ)) :
    pcs.rows_at sh v vbar points vinv cols x ⦃ r => r.val.length = L.nr ∧
      Holds r.val ((List.range 4).flatMap fun k => layer L M e (part C (k * 16) 16) (fp x) k) ⦄ := by
  have big := @usize_big
  have p2 := hL.points.2
  have w2 := hL.width
  have t2 := hL.tests
  have e1 := hs.nr
  have e2 := hs.eta
  have e3 := hs.beta
  have e4 := hs.mu
  have lc' : cols.val.length = 64 := hc.length.trans lc
  have nr : L.nr = 4 * (16 + L.points) := rfl
  unfold pcs.rows_at
  step with weights_spec sh.lvcs _ x hs.lvcs (by omega) cx (fun j hj => off j (by omega)) as ⟨w, hw⟩
  step as ⟨cap, hcap⟩
  unfold pcs.rows_at_loop
  refine index_loop _ (fun j (r : Fps) => r.val.length = j * (16 + L.points) ∧
    Holds r.val ((List.range j).flatMap fun k => layer L M e (part C (k * 16) 16) (fp x) k)) _ _ _ _ (by simp)
    ⟨by simp, by simpa using Holds.nil⟩ ?_ ?_
  · rintro k it it' r hk en ⟨l1, h1⟩
    have hk : k.val < 4 := by omega
    have b1 : k.val * (16 + L.points) ≤ 4 * 32 := Nat.mul_le_mul (by omega) (by omega)
    simp only [pcs.rows_at_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    rw [e4] at ha ha2
    step as ⟨top, ht1, ht2⟩
    have htop : Holds top.val (part C (k.val * 16) 16) := by
      rw [ht1, ← ha]; exact Holds.part hc _ _ _ (by omega)
    have lt : top.val.length = 16 := by rw [ht1, List.slice, List.length_take, List.length_drop]; omega
    step with extend_spec' field.Fp.Insts.CoreCloneClone (fun _ => rfl) r top (by omega) as ⟨r1, hr1⟩
    step with hidden_spec L hL sh hs M sM v vbar points hv hb e he le vinv hi (fp x) (alloc.vec.Vec.deref w) (Holds.deref hw)
      top _ htop k hk as ⟨hid, hh⟩
    have lh : hid.val.length = L.points := by simpa using hh.length
    step with extend_spec' field.Fp.Insts.CoreCloneClone (fun _ => rfl) r1 (alloc.vec.Vec.deref hid)
      (by simp [hr1, lh]; omega) as ⟨r2, hr2⟩
    refine ⟨_, rfl, by simp [hr2, hr1, lh, lt, l1]; ring, ?_⟩
    rw [hr2, hr1, List.range_succ, List.flatMap_append, List.append_assoc]
    simpa [layer] using h1.append (htop.append hh)
  · rintro it it' r en ⟨l1, h1⟩
    simp only [pcs.rows_at_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ?_
    rw [e3] at l1 h1
    exact ⟨r, rfl, by omega, h1⟩

theorem add_masks_spec (L : Level) (hL : Small L) (sh : pcs.Shape) (hs : ShapeIs sh L) (test : Slice field.Fp) (T : List F)
    (ht : Holds test.val T) (lt : T.length = L.tests * (L.nc + L.queries)) (gamma : Slice Fps) (γ : List (List F))
    (hγ : Rows gamma.val γ) (sγ : Sized γ L.tests L.nr) (x : field.Fp) (cx : Canon x) (rows : Fps) (R : List F)
    (hr : Holds rows.val R) (lr : R.length = L.nr) :
    pcs.add_masks sh test gamma x rows ⦃ r => Holds r.val (R ++ (List.range L.tests).map fun k =>
      eval (part T (k * (L.nc + L.queries)) (L.nc + L.queries)) (fp x) - ∑ i ∈ range L.nr, (γ.getD k []).getD i 0 * R.getD i 0) ⦄ := by
  have big := @usize_big
  have p2 := hL.points.2
  have w2 := hL.width
  have t2 := hL.tests
  have e1 := hs.nr
  have e2 := hs.eta
  have e3 := hs.nc
  have e4 := hs.queries
  have nr : L.nr = 4 * (16 + L.points) := rfl
  have lt' : test.val.length = L.tests * (L.nc + L.queries) := ht.length.trans lt
  have lg : gamma.val.length = L.tests := hγ.length.trans sγ.1
  unfold pcs.add_masks
  step as ⟨len, hlen⟩
  rw [e3, e4] at hlen
  unfold pcs.add_masks_loop
  refine index_loop _ (fun j (r : Fps) => Holds r.val (R ++ (List.range j).map fun k =>
      eval (part T (k * (L.nc + L.queries)) (L.nc + L.queries)) (fp x) - ∑ i ∈ range L.nr, (γ.getD k []).getD i 0 * R.getD i 0))
    _ _ _ _ (by simp) (by simpa using hr) ?_ ?_
  · rintro k it it' r hk en h1
    have hk : k.val < L.tests := by omega
    have l1 : r.val.length = L.nr + k.val := by simpa [lr] using h1.length
    have b1 : (k.val + 1) * (L.nc + L.queries) ≤ L.tests * (L.nc + L.queries) := Nat.mul_le_mul_right _ hk
    have b2 : L.tests * (L.nc + L.queries) ≤ 64 * 128 := Nat.mul_le_mul t2 w2
    have b3 : (k.val + 1) * (L.nc + L.queries) = k.val * (L.nc + L.queries) + (L.nc + L.queries) := Nat.succ_mul _ _
    simp only [pcs.add_masks_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    rw [hlen] at ha ha2
    rw [ha1] at ha2
    step as ⟨s, hs1, hs2⟩
    have hs' : Holds s.val (part T (k.val * (L.nc + L.queries)) (L.nc + L.queries)) := by
      rw [hs1, ← ha]; exact Holds.part ht _ _ _ (by omega)
    step with eval_spec s x _ hs' cx as ⟨f, cf, hf⟩
    step as ⟨g, hg⟩
    have hg' : Holds g.val (γ.getD k.val []) := hg ▸ hγ.get (by omega)
    have lg' : g.val.length = L.nr := by
      rw [hg'.length, List.getD_eq_getElem _ _ (by rw [sγ.1]; exact hk)]; exact sγ.2 _ (List.getElem_mem _)
    step with dot_spec (alloc.vec.Vec.deref g) (alloc.vec.Vec.deref r) sh.nr _ _ (Holds.deref hg') (Holds.deref h1)
      (by simp [lg', e1]) (by simp [l1, e1]) as ⟨f1, c1, hf1⟩
    step as ⟨m, cm, hm⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', List.range_succ, List.map_append, ← List.append_assoc]
    refine h1.push cm ?_
    rw [hm, hf, hf1, e1]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [List.getD_append _ _ _ _ (by omega)]
  · rintro it it' r en h1
    simp only [pcs.add_masks_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ?_
    exact ⟨r, rfl, e2 ▸ h1⟩

end Refine.Glaze.Argument
