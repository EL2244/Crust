import Refine.Glaze.Proof.Nonce.Draw
import Refine.Glaze.Proof.Retry
import Refine.Glaze.Proof.Combine.Finish
import Refine.Glaze.Proof.Start.Fits
/-! # The rounding, the image and the cells -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

open Mldsa (Poly Red AllRed rq vq IsMatrix)
open Mldsa.Verifier (slice_read)
open Fips204 (toRq modq ntt intt matrixVectorNTT)
set_option maxRecDepth 4000
variable {l k : ℕ} {t : Rest}

/-! ## Folds that push one draw for each item -/
section
variable {α β : Type} [Inhabited α] [Inhabited β]
def pushes (D : α → ℕ → Option (β × ℕ)) (L : List α) (i : ℕ) : Option (List β × ℕ) :=
  L.foldlM (fun (p : List β × ℕ) x => (D x p.2).map fun y => (p.1 ++ [y.1], y.2)) ([], i)
omit [Inhabited β] in
theorem pushes_range (D : α → ℕ → Option (β × ℕ)) (L : List α) (i : ℕ) : pushes D L i = (List.range' 0 (L.length - 0)).foldlM
    (fun (p : List β × ℕ) j => (D L[j]! p.2).map fun y => (p.1 ++ [y.1], y.2)) ([], i) := by
  have : L = (List.range' 0 (L.length - 0)).map (L[·]!) :=
    List.ext_getElem (by simp) fun j h _ => by simp [h]
  conv_lhs => rw [pushes, this, List.foldlM_map]
theorem pushes_mem {D : α → ℕ → Option (β × ℕ)} {P : α → β → Prop} (hD : ∀ x i y, D x i = some y → P x y.1 ∧ i < y.2)
    {L : List α} {i y} (h : pushes D L i = some y) :
    y.1.length = L.length ∧ (∀ j < L.length, P L[j]! y.1[j]!) ∧ i + L.length ≤ y.2 := by
  induction L using List.reverseRecOn generalizing y with
  | nil => cases h; simp
  | append_singleton L x ih =>
    rw [pushes, List.foldlM_append] at h
    obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, b, c⟩ := ih h1
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, Option.map_eq_some_iff] at h2
    obtain ⟨z, e, rfl⟩ := h2
    have got := hD _ _ _ e
    refine ⟨by simp [a], fun j hj => ?_, by simp; omega⟩
    by_cases d : j < L.length
    · rw [getElem!_pos _ j hj, getElem!_pos _ j (by simp; omega), List.getElem_append_left d, List.getElem_append_left (by omega),
        ← getElem!_pos L j d, ← getElem!_pos p.1 j (by omega)]
      exact b j d
    · have : j = L.length := by simp at hj; omega
      rw [getElem!_pos _ j hj, getElem!_pos _ j (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by omega)]
      simpa using got.1
end
theorem toList_get (a : R) (i : ℕ) (hi : i < 256) : a.toList[i]! = a[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), Vector.getElem_toList, getElem!_pos a i hi]
theorem roundOne_mem {f a i y} (h : roundOne f a i = some y) :
    (∀ j < 256, |y.1[j]! - roundedUp a[j]! 64| ≤ 224) ∧ i < y.2 := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, b, d⟩ := pushes_mem (D := fun x i => Normal.round x f i) (P := fun x v => |v - roundedUp x 64| ≤ 224)
    (fun x i y e => ⟨(round_le e).1, by have := (round_le e).2; omega⟩) e
  rw [Vector.length_toList] at b d
  exact ⟨fun j hj => by rw [ofFn_get _ j hj, ← toList_get a j hj]; exact b j hj, by omega⟩
theorem roundAll_mem {f a i y} (h : roundAll f a i = some y) : y.1.length = a.length ∧
    (∀ j < a.length, ∀ e < 256, |(y.1[j]!)[e]! - roundedUp (a[j]!)[e]! 64| ≤ 224) ∧ i + a.length ≤ y.2 :=
  pushes_mem (D := roundOne f) (P := fun x v => ∀ e < 256, |v[e]! - roundedUp x[e]! 64| ≤ 224) (fun _ _ _ e => roundOne_mem e) h

theorem round_one {f i} (d) (h : Gives d f i) (r) (hr : Normal.IsRounder r) (cs : Vec Wide) (j : Usize) (hj : j.val < cs.val.length)
    (hc : ∀ e < 256, |(wideOf cs.val[j.val]!)[e]!| < 2 ^ 120) :
    Runs (nonce.build_loop0_loop0_loop0 ⟨0#usize, ring.N⟩ d r cs j (Array.repeat 256#usize 0#i64))
      (roundOne f (wideOf cs.val[j.val]!) i) fun x y => ip x.2 = y.1 ∧ Gives x.1 f y.2 := by
  have hN := N_val
  unfold nonce.build_loop0_loop0_loop0
  have key := Runs.index_loop (fun (x : Span × draw.Draw × Ints) => nonce.build_loop0_loop0_loop0.body r cs j x.1 x.2.1 x.2.2)
    (fun (p : List ℤ × ℕ) e => (Normal.round (wideOf cs.val[j.val]!).toList[e]! f p.2).map fun y => (p.1 ++ [y.1], y.2))
    (fun u s p => p.1.length = u ∧ (∀ e < u, (s.2.val[e]!).val = p.1[e]!) ∧ Gives s.1 f p.2)
    (fun x p => (∀ e < 256, (x.2.val[e]!).val = p.1[e]!) ∧ Gives x.1 f p.2) 0#usize ring.N (d, Array.repeat 256#usize 0#i64) ([], i)
    (by simp) ⟨rfl, by simp, h⟩ ?_ ?_
  · have e := pushes_range (fun x i => Normal.round x f i) (wideOf cs.val[j.val]!).toList i
    rw [Vector.length_toList] at e
    rw [hN, show (0#usize).val = 0 from rfl, ← e] at key
    unfold roundOne
    unfold pushes at key
    generalize List.foldlM (m := Option) _ _ _ = o at key ⊢
    cases o with
    | none => exact key
    | some p => exact spec_mono key fun x hx => ⟨ip_ext fun e he => by rw [Vector.getElem_ofFn, hx.1 e he], hx.2⟩
  · rintro e it it' ⟨d, x⟩ ⟨ys, p⟩ - he en ⟨h1, h2, h3⟩
    have he : e.val < 256 := hN ▸ he
    simp only [nonce.build_loop0_loop0_loop0.body, en, bind_tc_ok]
    refine Runs.step ?_; step as ⟨a, ea⟩
    refine Runs.step ?_; step with read_spec a e (by simpa using he) as ⟨c, ec⟩
    have ec : c.val = (wideOf cs.val[j.val]!)[e.val]! := by rw [wide_val _ _ he, getElem!_pos cs.val _ hj, ← ea, ec]
    rw [toList_get _ _ he, ← ec]
    refine Runs.map (round_runs r d c hr (ec ▸ hc _ he) h3) ?_
    rintro ⟨v, d'⟩ ⟨y, p'⟩ - ⟨g1, g2⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, by simp [h1], fun u hu => ?_, g2⟩
    dsimp only at h1 h2 g1 ⊢
    rw [ez, set_get x e v u (by simpa using he)]
    split_ifs with c'
    · rw [c', getElem!_pos _ _ (by simp [h1]), List.getElem_append_right h1.le, g1]; simp [h1]
    · rw [getElem!_pos (ys ++ [y]) _ (by simp [h1]; omega), List.getElem_append_left (by omega), h2 u (by omega), getElem!_pos]
  · rintro it it' ⟨d, x⟩ ⟨ys, p⟩ en ⟨h1, h2, h3⟩
    simp only [nonce.build_loop0_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun e he => h2 e (hN ▸ he), h3⟩
theorem map_wide (x : List Wide) (j : ℕ) (hj : j < x.length) : (x.map wideOf)[j]! = wideOf x[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), getElem!_pos x j hj, List.getElem_map]
attribute [local irreducible] roundOne in
theorem round_all (hw : Words64) {f i} (d) (h : Gives d f i) (r) (hr : Normal.IsRounder r) (cs : Vec Wide) (n : Usize) (y : Vec Ints)
    (h0 : y.val = []) (hn : n.val = cs.val.length) (h15 : n.val ≤ 15)
    (hc : ∀ j < n.val, ∀ e < 256, |((cs.val.map wideOf)[j]!)[e]!| < 2 ^ 120) :
    Runs (nonce.build_loop0_loop0 ⟨0#usize, n⟩ d r cs y) (roundAll f (cs.val.map wideOf) i)
      fun x y => x.2.val.map ip = y.1 ∧ Gives x.1 f y.2 := by
  have big := hw.max
  unfold nonce.build_loop0_loop0
  rw [show roundAll f (cs.val.map wideOf) i = pushes (roundOne f) _ i from rfl, pushes_range, List.length_map, ← hn]
  refine Runs.index_loop (fun (x : Span × draw.Draw × Vec Ints) => nonce.build_loop0_loop0.body r cs x.1 x.2.1 x.2.2) _
    (fun u s p => s.2.val.length = u ∧ s.2.val.map ip = p.1 ∧ Gives s.1 f p.2) _ 0#usize n (d, y) ([], i)
    (by simp) ⟨by simp [h0], by simp [h0], h⟩ ?_ ?_
  · rintro j it it' ⟨d, x⟩ ⟨ys, p⟩ - hj en ⟨h1, h2, h3⟩
    simp only [nonce.build_loop0_loop0.body, en, bind_tc_ok]
    dsimp only at h1 h2 h3 ⊢
    have lj : j.val < cs.val.length := hn ▸ hj
    have one := round_one d h3 r hr cs j lj fun e he => by rw [← map_wide _ _ lj]; exact hc _ hj e he
    rw [map_wide _ _ lj]
    simp only [uncurry_apply_pair]
    generalize roundOne f _ _ = o at one ⊢
    refine Runs.map one ?_
    rintro ⟨d', v⟩ ⟨z, p'⟩ - ⟨g1, g2⟩
    dsimp only at g1
    step as ⟨x', ex⟩
    exact ⟨_, rfl, by simp [ex, h1], by simp [ex, h2, g1], g2⟩
  · rintro it it' ⟨d, x⟩ ⟨ys, p⟩ en ⟨h1, h2, h3⟩
    simp only [nonce.build_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩

/-! ## The image -/
theorem rq_vals (a : Poly) (h : Red a) : (rq a).toList.map ZMod.val = nats a.val := by
  have la : a.val.length = 256 := a.property
  refine List.ext_getElem (by rw [List.length_map, Vector.length_toList, nats, List.length_map, la]) fun j h1 h2 => ?_
  have hj : j < 256 := by rwa [List.length_map, Vector.length_toList] at h1
  have e : (rq a)[j] = ((a.val[j]!).val : Fq) := Vector.getElem_ofFn hj
  rw [List.getElem_map, Vector.getElem_toList, e, ZMod.val_cast_of_lt (h j hj), getElem!_pos a.val j (by omega)]
  simp only [nats, List.getElem_map]
theorem image_spec (hw : Words64) (p : fips.Public) (A : Vector (Vector Rq l) k) (hl : (par (setOf p.format)).l = l)
    (hk : (par (setOf p.format)).k = k) (hA : IsMatrix p.a A) (y : Slice Ints) (ly : y.val.length = l + k)
    (hy : ∀ v ∈ y.val.map ip, Small 45 v) : fips.Public.image p y ⦃ w => w.val.length = k ∧
      w.val.flatMap (nats ·.val) = image A (y.val.map ip) ⦄ := by
  have big := hw.max
  have k8 := hA.2.2.1
  have l7 := hA.2.2.2.1
  have small (j : ℕ) (hj : j < l + k) : Small 49 (ip y.val[j]!) :=
    (hy _ (List.mem_map_of_mem (by rw [getElem!_pos y.val j (by omega)]; exact List.getElem_mem _))).mono (by norm_num)
  unfold fips.Public.image
  step as ⟨K, eK⟩
  step as ⟨L, eL⟩
  rw [hk] at eK; rw [hl] at eL
  have first : fips.Public.image_loop0 ⟨0#usize, L⟩ y (alloc.vec.Vec.with_capacity _ L) ⦃ r =>
      AllRed r.val L.val ∧ ∀ i < L.val, rq r.val[i]! = toRq (ip y.val[i]!) ⦄ :=
    Comb.reduce_rows hw y L _ rfl (by simp; omega) (by omega) fun i hi => small i (by omega)
  step with first as ⟨y1, r1, e1⟩
  rw [eL] at r1 e1
  step with rows_spec core.clone.CloneU32 (fun _ => rfl) as ⟨w, lw⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have d1 : (alloc.vec.Vec.deref y1).val = y1.val := by simp
  step with Mldsa.times_spec p.a A (alloc.vec.Vec.deref y1) w.slice hA (d1 ▸ r1) (by rw [← eK]; exact lw.ge) as ⟨s, rs, es, ls⟩
  rw [wipe_rows _ 0#u32 rfl]
  simp only [bind_tc_ok]
  have ls : s.val.length = k := ls.1.trans (lw.trans eK)
  have ev : vq y1.val l = modq (Vector.ofFn fun j : Fin l => (y.val.map ip)[j.val]!) := Vector.ext fun j hj => by
    rw [vq, modq, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn, e1 j hj, map_ip _ _ (by omega)]
  rw [d1, ev] at es
  unfold fips.Public.image_loop1
  refine index_loop _ (fun u (r : Vec Poly) => r.val.length = k ∧ ∀ j < k, Red r.val[j]! ∧ rq r.val[j]! =
    if j < u then Vector.zipWith (· + ·) (rq s.val[j]!) (toRq (ip y.val[l + j]!)) else rq s.val[j]!) _ _ _ _ (by simp)
    ⟨ls, fun j hj => ⟨rs.2 j hj, by simp⟩⟩ ?_ ?_
  · rintro j it it' r hj e ⟨n, a⟩
    have hj : j.val < k := eK ▸ hj
    simp only [fips.Public.image_loop1.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step with slice_read y m (by omega) as ⟨u, eu⟩
    step with Comb.fips_reduce_spec u (eu ▸ small _ (by omega)) as ⟨v, v1, v2⟩
    step as ⟨b, back, eb, ebk⟩
    have eb : b = r.val[j.val]! := by rw [eb, getElem!_pos]
    step with Mldsa.add_assign_spec b v (eb ▸ (a _ hj).1) v1 as ⟨c, c1, c2⟩
    refine ⟨_, rfl, by simp [ebk, n], fun i hi => ?_⟩
    have get : (back c).val[i]! = if i = j.val then c else r.val[i]! := by
      rw [ebk, alloc.vec.Vec.set_val_eq]
      split_ifs with d
      · rw [d, getElem!_pos _ _ (by simp; omega)]; simp
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos]
    rw [get]
    split_ifs with d1 d2 d3
    · exact ⟨c1, by rw [c2, eb, (a _ hj).2, if_neg (by omega), v2, eu, em, eL, d1]⟩
    · omega
    · exact ⟨(a i hi).1, by rw [(a i hi).2, if_pos (by omega)]⟩
    · exact ⟨(a i hi).1, by rw [(a i hi).2, if_neg (by omega)]⟩
  · rintro it it' r e ⟨n, a⟩
    simp only [fips.Public.image_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, n, ?_⟩
    unfold image Fips204.add
    dsimp only
    rw [← es, List.flatMap_def, List.flatMap_def]
    unfold vq modq
    refine congrArg List.flatten (List.ext_getElem (by simp [n]) fun j h1 h2 => ?_)
    have hj : j < k := by simpa [n] using h1
    rw [List.getElem_map, List.getElem_map, Vector.getElem_toList, Vector.getElem_zipWith, Vector.getElem_map,
      Vector.getElem_ofFn, Vector.getElem_ofFn, map_ip _ _ (by omega), ← getElem!_pos r.val j (by omega), ← rq_vals _ (a j hj).1,
      (a j hj).2, if_pos (by omega)]
theorem image_lt (A : Vector (Vector Rq l) k) (y : List R) : (image A y).length = k * 256 ∧ ∀ v ∈ image A y, v < q := by
  unfold image
  refine ⟨by simp [List.length_flatMap], fun v hv => ?_⟩
  obtain ⟨w, -, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
  exact ZMod.val_lt x

/-! ## The cells -/
theorem cells_spec (hw : Words64) (K : Usize) (cell : I64) (w : Vec Poly) (cells : Vec (Std.Array U16 256#usize)) (h0 : cells.val = [])
    (hK : w.val.length = K.val) (h8 : K.val ≤ 8) (hc : 128 ≤ cell.val) (hq : ∀ v ∈ w.val.flatMap (nats ·.val), v < q) :
    nonce.build_loop0_loop1 ⟨0#usize, K⟩ cell w false cells ⦃ top r => (top = true ↔ q - 1 ∈ w.val.flatMap (nats ·.val)) ∧
      cellsOf r.val = (w.val.flatMap (nats ·.val)).map (· / cell.val.toNat) ⦄ := by
  have big := hw.max
  have hQ := Q_val
  have q' : q = 8380417 := rfl
  unfold nonce.build_loop0_loop1
  refine index_loop _ (fun u (x : Bool × Vec (Std.Array U16 256#usize)) => x.2.val.length = u ∧
    (x.1 = true ↔ q - 1 ∈ (w.val.take u).flatMap (nats ·.val)) ∧
    cellsOf x.2.val = ((w.val.take u).flatMap (nats ·.val)).map (· / cell.val.toNat)) _ _ _ _ (by simp) (by simp [h0, cellsOf]) ?_ ?_
  · rintro r it it' ⟨top, cs⟩ hr e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hr' : r.val < w.val.length := hK ▸ hr
    simp only [nonce.build_loop0_loop1.body, e, bind_tc_ok]
    have row : nonce.build_loop0_loop1_loop0 ⟨0#usize, 256#usize⟩ cell w top r (Array.repeat 256#usize 0#u16) ⦃ top' c =>
        (top' = true ↔ top = true ∨ q - 1 ∈ nats w.val[r.val].val) ∧ nats c.val = (nats w.val[r.val].val).map (· / cell.val.toNat) ⦄ := by
      unfold nonce.build_loop0_loop1_loop0
      refine index_loop _ (fun u (x : Bool × Std.Array U16 256#usize) => (x.1 = true ↔ top = true ∨
        ∃ i < u, (w.val[r.val].val[i]!).val = q - 1) ∧ ∀ i < u, (x.2.val[i]!).val = (w.val[r.val].val[i]!).val / cell.val.toNat)
        _ _ _ _ (by simp) (by simp) ?_ ?_
      · rintro i it it' ⟨b, c⟩ hi e ⟨g1, g2⟩
        have hi : i.val < 256 := hi
        dsimp only at g1 g2
        simp only [nonce.build_loop0_loop1_loop0.body, e, bind_tc_ok]
        step as ⟨a, ea⟩
        step with read_spec a i hi as ⟨u, eu⟩
        step as ⟨u', eu'⟩
        step as ⟨m, em⟩
        step as ⟨a', ea'⟩
        step with read_spec a' i hi as ⟨x, ex⟩
        have ex : x = u := by rw [ex, eu, ea, ea']
        subst ex
        have lt : x.val < q := hq _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hr', by
          rw [eu, ea, getElem!_pos _ _ (by simpa using hi)]; exact List.mem_map_of_mem (List.getElem_mem _)⟩)
        step as ⟨x', ex'⟩
        step as ⟨d, ed⟩
        have ed : d.val = cell.val.toNat := by
          have : cell.val < 2 ^ 63 := by scalar_tac
          rw [ed, IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega)]
        have ex' : x'.val = x.val := by rw [ex']; simp
        step with quotient_spec x' d (by omega) (by omega) as ⟨o, eo⟩
        step as ⟨o', eo'⟩
        have : o.val < 2 ^ 16 := by
          rw [eo]; exact Nat.div_lt_of_lt_mul (by nlinarith [show 128 ≤ d.val by omega])
        have eo' : o'.val = o.val := by rw [eo', UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt this
        step as ⟨z, ez⟩
        have eu' : u'.val = x.val := by
          rw [eu', UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
        refine ⟨_, rfl, ?_, fun j hj => ?_⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq, g1, Nat.exists_lt_succ_right, or_assoc]
          rw [← ea, ← eu, IScalar.eq_equiv]
          exact or_congr_right (or_congr_right (by omega))
        · rw [ez, set_get c i o' j hi]
          split_ifs with f
          · rw [f, eo', eo, ex', ed, eu, ea]
          · exact g2 j (by omega)
      · rintro it it' ⟨b, c⟩ e ⟨g1, g2⟩
        simp only [nonce.build_loop0_loop1_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, g1.trans (or_congr_right ?_), List.ext_getElem (by simp [nats]) fun j h1 h2 => ?_⟩
        · rw [nats, List.mem_map]
          constructor
          · rintro ⟨i, hi, e⟩
            exact ⟨_, by rw [getElem!_pos _ i (by simpa using hi)]; exact List.getElem_mem _, e⟩
          · rintro ⟨x, hx, e⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            exact ⟨i, by simpa using hi, by rw [getElem!_pos _ i hi, e]⟩
        · have hj : j < 256 := by simpa [nats] using h1
          have := g2 j hj
          rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j (by simpa using hj)] at this
          simpa [nats] using this
    step with row as ⟨top', c, t1, t2⟩
    step as ⟨cs', ec⟩
    refine ⟨_, rfl, by simp [ec, h1], ?_, ?_⟩
    · rw [t1, h2, List.take_add_one, List.getElem?_eq_getElem hr', Option.toList_some, List.flatMap_append, List.mem_append,
        List.flatMap_singleton]
    · rw [ec, cellsOf, List.flatMap_append, ← cellsOf, h3, List.take_add_one, List.getElem?_eq_getElem hr',
        Option.toList_some, List.flatMap_append, List.map_append, List.flatMap_singleton, List.flatMap_singleton, t2]
  · rintro it it' ⟨top, cs⟩ e ⟨h1, h2, h3⟩
    simp only [nonce.build_loop0_loop1.body, e, bind_tc_ok]
    rw [← hK, List.take_length] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩

end Refine.Glaze.Nonce
