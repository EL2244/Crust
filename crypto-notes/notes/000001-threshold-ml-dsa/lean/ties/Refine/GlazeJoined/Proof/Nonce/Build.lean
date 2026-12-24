import Refine.GlazeJoined.Proof.Nonce.Centres
import Refine.GlazeJoined.Proof.Nonce.Round
/-! # The rounding of all centres, the cells, and the loop of tries -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze (N_val ip_get! ip_ext cellsOf nonceOf setOf pairs)
open Glaze.Nonce (Rest KeyIn Drawn Wide wideOf wide_val restOf map_ip map_wide lifted centres centres_le roundOne roundAll pushes pushes_range toList_get
  image image_lt image_spec build attempt Ready draw_runs draw_drawn rounded_small rows_spec wipe_rows)
open Mldsa (IsMatrix Poly)

variable {l k : ℕ} {t : Rest}
theorem vec_set_get {T : Type} [Inhabited T] (v : Vec T) (j : Usize) (x : T) (hj : j.val < v.val.length) (i : ℕ) :
    (v.set j x).val[i]! = if i = j.val then x else v.val[i]! := by
  rw [alloc.vec.Vec.set_val_eq]
  split_ifs with c
  · rw [c, getElem!_pos _ _ (by simpa using hj)]; simp
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem round_one {f i} (d) (h : Gives d f i) (r) (hr : IsFast r) (cs : zeroize.Zeroizing (Vec Wide)) (y : Vec Ints) (j : Usize)
    (hj : j.val < cs.val.val.length) (hy : j.val < y.val.length) (hc : ∀ e < 256, |(wideOf cs.val.val[j.val]!)[e]!| < 2 ^ 120) :
    Runs (nonce.build_loop0_loop0_loop0 ⟨0#usize, glaze.ring.N⟩ d r cs y j) (roundOne f (wideOf cs.val.val[j.val]!) i) fun x z =>
      x.2.val.length = y.val.length ∧ ip x.2.val[j.val]! = z.1 ∧ (∀ u, u ≠ j.val → x.2.val[u]! = y.val[u]!) ∧ Gives x.1 f z.2 := by
  have hN := N_val
  unfold nonce.build_loop0_loop0_loop0
  have key := Glaze.Runs.index_loop (fun (x : Span × glaze.draw.Draw × Vec Ints) => nonce.build_loop0_loop0_loop0.body r cs j x.1 x.2.1 x.2.2)
    (fun (p : List ℤ × ℕ) e => (Glaze.Normal.round (wideOf cs.val.val[j.val]!).toList[e]! f p.2).map fun y => (p.1 ++ [y.1], y.2))
    (fun u s p => p.1.length = u ∧ s.2.val.length = y.val.length ∧ (∀ e < u, ((s.2.val[j.val]!).val[e]!).val = p.1[e]!) ∧
      (∀ u, u ≠ j.val → s.2.val[u]! = y.val[u]!) ∧ Gives s.1 f p.2)
    (fun x p => x.2.val.length = y.val.length ∧ (∀ e < 256, ((x.2.val[j.val]!).val[e]!).val = p.1[e]!) ∧ (∀ u, u ≠ j.val → x.2.val[u]! = y.val[u]!) ∧
      Gives x.1 f p.2) 0#usize glaze.ring.N (d, y) ([], i) (by simp) ⟨rfl, rfl, by simp, fun _ _ => rfl, h⟩ ?_ ?_
  · have e := pushes_range (fun x i => Glaze.Normal.round x f i) (wideOf cs.val.val[j.val]!).toList i
    rw [Vector.length_toList] at e
    rw [hN, show (0#usize).val = 0 from rfl, ← e] at key
    unfold roundOne
    unfold pushes at key
    generalize List.foldlM (m := Option) _ _ _ = o at key ⊢
    cases o with
    | none => exact key
    | some p => exact spec_mono key fun x hx => ⟨hx.1, ip_ext fun e he => by rw [Vector.getElem_ofFn, hx.2.1 e he], hx.2.2⟩
  · rintro e it it' ⟨d, x⟩ ⟨ys, p⟩ - he en ⟨h1, h0, h2, h4, h3⟩
    have he : e.val < 256 := hN ▸ he
    dsimp only at h0 h1 h2 h4
    simp only [nonce.build_loop0_loop0_loop0.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine Glaze.Runs.step ?_; step as ⟨a, ea⟩
    refine Glaze.Runs.step ?_; step with read_spec a e (by simpa using he) as ⟨c, ec⟩
    have ec : c.val = (wideOf cs.val.val[j.val]!)[e.val]! := by rw [wide_val _ _ he, getElem!_pos cs.val.val _ hj, ← ea, ec]
    rw [toList_get _ _ he, ← ec]
    refine Glaze.Runs.map (round_runs r d c hr (ec ▸ hc _ he) h3) ?_
    rintro ⟨v, d'⟩ ⟨w, p'⟩ - ⟨g1, g2⟩
    step as ⟨b, back, eb, ebk⟩
    step as ⟨z, ez⟩
    have lj : j.val < x.val.length := by omega
    refine ⟨_, rfl, by simp [h1], by simp [ebk, h0], fun u hu => ?_, fun u hu => by rw [← h4 u hu, ebk]; exact (vec_set_get x j z lj u).trans (if_neg hu), g2⟩
    dsimp only at g1 ⊢
    rw [ebk, vec_set_get x j z lj, if_pos rfl, ez, set_get b e v u (by simpa using he)]
    split_ifs with c'
    · rw [c', getElem!_pos _ _ (by simp [h1]), List.getElem_append_right h1.le, g1]; simp [h1]
    · rw [getElem!_pos (ys ++ [w]) _ (by simp [h1]; omega), List.getElem_append_left (by omega), eb, ← getElem!_pos x.val _ lj, h2 u (by omega), getElem!_pos]
  · rintro it it' ⟨d, x⟩ ⟨ys, p⟩ en ⟨h1, h0, h2, h3⟩
    simp only [nonce.build_loop0_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h0, fun e he => h2 e (hN ▸ he), h3⟩
attribute [local irreducible] roundOne in
theorem round_all {f i} (d) (h : Gives d f i) (r) (hr : IsFast r) (cs : zeroize.Zeroizing (Vec Wide)) (y : Vec Ints) (hy : y.val.length = cs.val.val.length)
    (hc : ∀ j < cs.val.val.length, ∀ e < 256, |((cs.val.val.map wideOf)[j]!)[e]!| < 2 ^ 120) :
    Runs (nonce.build_loop0_loop0 ⟨0#usize, y.len⟩ d r cs y) (roundAll f (cs.val.val.map wideOf) i) fun x z => x.2.val.map ip = z.1 ∧ Gives x.1 f z.2 := by
  unfold nonce.build_loop0_loop0
  rw [show roundAll f (cs.val.val.map wideOf) i = pushes (roundOne f) _ i from rfl, pushes_range, List.length_map, ← hy]
  refine Glaze.Runs.index_loop (fun (x : Span × glaze.draw.Draw × Vec Ints) => nonce.build_loop0_loop0.body r cs x.1 x.2.1 x.2.2) _
    (fun u s p => s.2.val.length = y.val.length ∧ p.1.length = u ∧ (∀ j < u, ip s.2.val[j]! = p.1[j]!) ∧ Gives s.1 f p.2) _ 0#usize y.len (d, y) ([], i)
    (by simp) ⟨rfl, rfl, by simp, h⟩ ?_ ?_
  · rintro j it it' ⟨d, x⟩ ⟨ys, p⟩ - hj en ⟨h0, h1, h2, h3⟩
    simp only [nonce.build_loop0_loop0.body, en, bind_tc_ok]
    dsimp only at h0 h1 h2 h3 ⊢
    have lj : j.val < cs.val.val.length := by simpa [hy] using hj
    have one := round_one d h3 r hr cs x j lj (by omega) fun e he => by rw [← map_wide _ _ lj]; exact hc _ lj e he
    rw [map_wide _ _ lj]
    simp only [uncurry_apply_pair]
    generalize roundOne f _ _ = o at one ⊢
    refine Glaze.Runs.map one ?_
    rintro ⟨d', v⟩ ⟨z, p'⟩ - ⟨g0, g1, g2, g3⟩
    dsimp only at g0 g1 g2
    refine (spec_ok _).2 ⟨_, rfl, g0.trans h0, by simp [h1], fun u hu => ?_, g3⟩
    dsimp only
    by_cases c : u = j.val
    · rw [c, g1, getElem!_pos _ _ (by simp [h1]), List.getElem_append_right h1.le]; simp [h1]
    · rw [g2 u c, h2 u (by omega), getElem!_pos (ys ++ [z]) _ (by simp [h1]; omega), List.getElem_append_left (by omega), getElem!_pos]
  · rintro it it' ⟨d, x⟩ ⟨ys, p⟩ en ⟨h0, h1, h2, h3⟩
    simp only [nonce.build_loop0_loop0.body, en, bind_tc_ok]
    dsimp only at h0 h1 h2
    have h1 : ys.length = y.val.length := by simpa using h1
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [h0, h1]) fun j a b => ?_, h3⟩
    dsimp only at a b ⊢
    rw [List.getElem_map, ← getElem!_pos x.val j (by omega), h2 j (by simpa [h1] using b), getElem!_pos]

theorem cells_spec (cell : I64) (w : Vec Poly) (cells : Vec (Std.Array U16 256#usize)) (h0 : cells.val.length = w.val.length)
    (hc : cell.val = 4092) (hq : ∀ v ∈ w.val.flatMap (nats ·.val), v < q) :
    nonce.build_loop0_loop1 ⟨0#usize, w.len⟩ cell w false cells ⦃ top r => (top = true ↔ q - 1 ∈ w.val.flatMap (nats ·.val)) ∧
      cellsOf r.val = (w.val.flatMap (nats ·.val)).map (· / 4092) ⦄ := by
  have hQ := Glaze.Q_val; have hN := N_val
  have q' : q = 8380417 := rfl
  unfold nonce.build_loop0_loop1
  refine index_loop _ (fun u (x : Bool × Vec (Std.Array U16 256#usize)) => x.2.val.length = w.val.length ∧
    (x.1 = true ↔ ∃ j < u, ∃ i < 256, ((w.val[j]!).val[i]!).val = q - 1) ∧
    ∀ j < u, ∀ i < 256, ((x.2.val[j]!).val[i]!).val = ((w.val[j]!).val[i]!).val / 4092) _ _ _ _ (by simp) ⟨h0, by simp, by simp⟩ ?_ ?_
  · rintro r it it' ⟨top, cs⟩ hr e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hr : r.val < w.val.length := by simpa using hr
    simp only [nonce.build_loop0_loop1.body, e, bind_tc_ok]
    have row : nonce.build_loop0_loop1_loop0 ⟨0#usize, glaze.ring.N⟩ cell w top cs r ⦃ top' c => c.val.length = w.val.length ∧
        (top' = true ↔ top = true ∨ ∃ i < 256, ((w.val[r.val]!).val[i]!).val = q - 1) ∧
        (∀ i < 256, ((c.val[r.val]!).val[i]!).val = ((w.val[r.val]!).val[i]!).val / 4092) ∧ ∀ u, u ≠ r.val → c.val[u]! = cs.val[u]! ⦄ := by
      unfold nonce.build_loop0_loop1_loop0
      refine index_loop _ (fun u (x : Bool × Vec (Std.Array U16 256#usize)) => x.2.val.length = w.val.length ∧
        (x.1 = true ↔ top = true ∨ ∃ i < u, ((w.val[r.val]!).val[i]!).val = q - 1) ∧
        (∀ i < u, ((x.2.val[r.val]!).val[i]!).val = ((w.val[r.val]!).val[i]!).val / 4092) ∧ ∀ u, u ≠ r.val → x.2.val[u]! = cs.val[u]!)
        _ _ _ _ (by simp) ⟨h1, by simp, by simp, fun _ _ => rfl⟩ ?_ ?_
      · rintro i it it' ⟨b, c⟩ hi e ⟨g0, g1, g2, g3⟩
        have hi : i.val < 256 := hN ▸ hi
        dsimp only at g0 g1 g2 g3
        simp only [nonce.build_loop0_loop1_loop0.body, e, bind_tc_ok, lift]
        step as ⟨a, ea⟩
        step with read_spec a i hi as ⟨u, eu⟩
        step as ⟨m, em⟩
        step as ⟨a', ea'⟩
        step with read_spec a' i hi as ⟨x, ex⟩
        have ex : x = u := by rw [ex, eu, ea, ea']
        subst ex
        rw [← getElem!_pos w.val _ hr] at ea
        have lt : x.val < q := hq _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hr, by
          rw [eu, ea, getElem!_pos w.val _ hr, getElem!_pos _ _ (by simpa using hi)]; exact List.mem_map_of_mem (List.getElem_mem _)⟩)
        have ed : (IScalar.hcast .U64 cell).val = 4092 := by rw [IScalar.hcast_val_eq, hc]; rfl
        have ex' : (UScalar.cast .U64 x).val = x.val := by simp
        step with Glaze.quotient_spec (UScalar.cast .U64 x) (IScalar.hcast .U64 cell) (by omega) (by omega) as ⟨o, eo⟩
        rw [ex', ed] at eo
        step as ⟨s, back, es, eb⟩
        step as ⟨z, ez⟩
        have eo' : (UScalar.cast .U16 o).val = o.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
        have eu' : (UScalar.hcast .I64 x).val = x.val := by
          rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
        have lr : r.val < c.val.length := by omega
        refine ⟨_, rfl, by simp [eb, g0], ?_, fun j hj => ?_, fun u hu => by rw [← g3 u hu, eb]; exact (vec_set_get c r z lr u).trans (if_neg hu)⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq, g1, Nat.exists_lt_succ_right, or_assoc]
          rw [← ea, ← eu, IScalar.eq_equiv]
          exact or_congr_right (or_congr_right (by omega))
        · dsimp only
          rw [eb, vec_set_get c r z lr, if_pos rfl, ez, set_get s i _ j hi]
          split_ifs with f
          · rw [f, eo', eo, eu, ea]
          · rw [es, ← getElem!_pos c.val _ lr]; exact g2 j (by omega)
      · rintro it it' ⟨b, c⟩ e g
        simp only [nonce.build_loop0_loop1_loop0.body, e, bind_tc_ok]
        rw [hN] at g
        exact (spec_ok _).2 ⟨_, rfl, g⟩
    step with row as ⟨top', c, t0, t1, t2, t3⟩
    refine ⟨_, rfl, t0, by dsimp only; rw [t1, h2]; exact Nat.exists_lt_succ_right.symm, fun j hj i hi => ?_⟩
    dsimp only
    by_cases d : j = r.val
    · rw [d, t2 i hi]
    · rw [t3 j d, h3 j (by omega) i hi]
  · rintro it it' ⟨top, cs⟩ e ⟨h1, h2, h3⟩
    simp only [nonce.build_loop0_loop1.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h2 h3
    refine (spec_ok _).2 ⟨_, rfl, h2.trans ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨j, hj, i, hi, e⟩
      refine List.mem_flatMap.2 ⟨_, List.getElem_mem hj, List.mem_map.2 ⟨_, List.getElem_mem (n := i) (by simpa using hi), ?_⟩⟩
      rw [← e, getElem!_pos w.val j hj, getElem!_pos]
    · intro m
      obtain ⟨a, ha, m⟩ := List.mem_flatMap.1 m
      obtain ⟨x, hx, e⟩ := List.mem_map.1 m
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨j, hj, i, by simpa using hi, by rw [getElem!_pos w.val j hj, getElem!_pos _ i hi, e]⟩
    · rw [cellsOf, List.map_flatMap, List.flatMap_def, List.flatMap_def]
      refine congrArg List.flatten (List.ext_getElem (by simp [h1]) fun j a b => List.ext_getElem (by simp [nats]) fun i c d => ?_)
      have hj : j < w.val.length := by simpa using b
      have hi : i < 256 := by simpa [nats] using c
      have := h3 j hj i hi
      rw [getElem!_pos cs.val j (by omega), getElem!_pos w.val j hj, getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa using hi)] at this
      simpa [nats] using this

theorem build_runs (hw : Words64) {s} (hs : Ready s l k t) (r) (hr : IsFast r) (p : glaze.fips.Public) (A : Vector (Vector Rq l) k)
    (hl : (par (setOf p.format)).l = l) (hk : (par (setOf p.format)).k = k) (hA : IsMatrix p.a A) (cell : I64) (hc : cell.val = 4092)
    (T : glaze.key.Tested) (hT : restOf T = t) (hL : T.l.val = l) (h : KeyIn l k t) (hs' : t.scale ≤ 2520) {f i} (d) (hd : Gives d f i) (g0 : Slice I128)
    (h0 : g0.length = 256) (hg : Glaze.sq (lifted (ints g0.val)).toList ≤ (2 ^ 107) ^ 2) :
    Runs (nonce.build d s r p cell T g0) (build t A 4092 (ints g0.val) f i) fun r y => nonceOf r.1 = y.1 ∧ Gives r.2 f y.2 := by
  subst hT
  have key : Runs (nonce.build_loop0 d s r p cell T g0) (build (restOf T) A 4092 (ints g0.val) f i) fun r y =>
      nonceOf ⟨r.1, r.2.1⟩ = y.1 ∧ Gives r.2.2 f y.2 := by
    unfold nonce.build_loop0 build
    refine Glaze.Runs.retry _ _ _ (fun d j => Gives d f j) _ d i hd fun d j hd => ?_
    unfold nonce.build_loop0.body attempt
    refine Glaze.Runs.bind (draw_runs hw hs d hd) ?_
    rintro ⟨n0, d1⟩ ⟨n, j1⟩ en ⟨e1, g1⟩
    have hn := (draw_drawn h en).1
    dsimp only at e1 g1 hn
    subst e1
    have d0 : (alloc.vec.Vec.deref n0).val = n0.val := by simp
    simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine Glaze.Runs.step ?_
    step with centres_spec hw T g0 (alloc.vec.Vec.deref n0) hL h hs' (d0 ▸ hn) h0 hg as ⟨cs, ec⟩
    rw [d0] at ec
    have lc : cs.val.length = l + k := by simpa [centres] using congrArg List.length ec
    refine Glaze.Runs.step ?_
    step with rows_spec core.clone.CloneI64 (fun _ => rfl) as ⟨y0, l0⟩
    rw [← ec]
    refine Glaze.Runs.bind (round_all d1 g1 r hr ⟨cs⟩ y0 (by simpa using l0) fun j hj e he => by
      rw [ec]; exact (centres_le h hn hg (lc ▸ hj) e he).trans_lt (by norm_num)) ?_
    rintro ⟨d2, y1⟩ ⟨y, j2⟩ ey ⟨e2, g2⟩
    rw [ec] at ey
    have small := rounded_small h hn hg ey
    dsimp only at e2 g2 small
    subst e2
    refine Glaze.Runs.some ?_
    simp only [uncurry_apply_pair]
    have d2' : (alloc.vec.Vec.deref y1).val = y1.val := by simp
    step with image_spec hw p A hl hk hA (alloc.vec.Vec.deref y1) (by simpa using small.1) (d2' ▸ small.2) as ⟨w, lw, ew⟩
    rw [d2'] at ew
    step with rows_spec core.clone.CloneU16 (fun _ => rfl) as ⟨c0, lc0⟩
    step with cells_spec cell w c0 (by simpa using lc0) hc (by rw [ew]; exact (image_lt _ _).2) as ⟨top, cells, t1, t2⟩
    rw [wipe_rows _ 0#u32 rfl]
    rw [ew] at t1 t2
    simp only [ct.open, bind_tc_ok]
    cases top
    · exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, by rw [nonceOf, t2], g2⟩, fun c => absurd (fun m => by simpa using t1.2 m) c⟩
    · exact (spec_ok _).2 ⟨fun c => absurd (t1.1 rfl) c, fun _ => ⟨_, rfl, g2⟩⟩
  unfold nonce.build
  generalize build _ _ _ _ _ _ = o at key ⊢
  cases o with
  | none => rw [show nonce.build_loop0 d s r p cell T g0 = div from key]; exact bind_tc_div _
  | some y =>
    refine spec_bind key ?_
    rintro ⟨a, b, c⟩ h
    exact (spec_ok _).2 h

end Refine.GlazeJoined.Fast
