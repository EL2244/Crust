import Refine.GlazeProof.Proof.PcsRows
/-! # The weights of the global constraints -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

/-- A matrix of n rows of 16 words holds the function f. -/
def Grid (v : List Fps) (n : ℕ) (f : ℕ → ℕ → F) : Prop :=
  v.length = n ∧ ∀ r (h : r < v.length), Holds v[r].val ((List.range 16).map (f r))
theorem Grid.congr {v n f g} (h : Grid v n f) (e : ∀ r < n, ∀ c < 16, f r c = g r c) : Grid v n g :=
  ⟨h.1, fun r hr => by
    rw [← List.map_congr_left (f := f r) fun c hc => e r (h.1 ▸ hr) c (List.mem_range.1 hc)]; exact h.2 r hr⟩
/-- One entry is written. -/
theorem Grid.set {v n f} (h : Grid v n f) (r c : ℕ) (hr : r < v.length) (row : Fps) (w : field.Fp) (cw : Canon w)
    (e : row.val = v[r].val.set c w) : Grid (v.set r row) n fun r' c' => if r' = r ∧ c' = c then fp w else f r' c' := by
  refine ⟨by simpa using h.1, fun r' hr' => ?_⟩
  have hr'' : r' < v.length := by simpa using hr'
  rw [List.getElem_set]
  split
  · rename_i c1
    subst c1
    rw [e]
    convert (h.2 r hr).set c cw rfl using 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_set, true_and]
    by_cases c2 : i = c
    · rw [if_pos c2, if_pos c2.symm]
    · rw [if_neg c2, if_neg (Ne.symm c2)]
  · rename_i c1
    simpa [Ne.symm c1] using h.2 r' hr''
theorem zero_grid (s n : Usize) (hs : s.val = 16) : (alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO s) ⦃ v =>
    alloc.vec.from_elem (core.clone.CloneallocvecVec field.Fp.Insts.CoreCloneClone) v n ⦃ m => Grid m.val n.val fun _ _ => 0 ⦄ ⦄ := by
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO s rfl as ⟨v, hv⟩
  have cl : (core.clone.CloneallocvecVec field.Fp.Insts.CoreCloneClone).clone v = ok v := by
    obtain ⟨s', e, h⟩ := spec_imp_exists
      (Slice.clone_spec (clone := field.Fp.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  step with alloc.vec.from_elem_spec _ v n cl as ⟨m, hm⟩
  refine ⟨by simp [hm], fun r hr => ?_⟩
  have : m.val[r] = v := by simp [hm]
  rw [this, hv, hs]
  simpa using Holds.replicate 16 zero_canon zero_fp

/-- The weights f of rows and columns against values. -/
def weigh (n : ℕ) (f : ℕ → ℕ → F) (wt val : ℕ → F) : F := ∑ r ∈ range n, (∑ c ∈ range 16, f r c * wt c) * val r
theorem weigh_add (n : ℕ) (f : ℕ → ℕ → F) (wt val : ℕ → F) (r c : ℕ) (hr : r < n) (hc : c < 16) (x : F) :
    weigh n (fun r' c' => if r' = r ∧ c' = c then f r c + x else f r' c') wt val = weigh n f wt val + x * (wt c * val r) := by
  have : ∀ r' c', (if r' = r ∧ c' = c then f r c + x else f r' c') = f r' c' + if r' = r then if c' = c then x else 0 else 0 := by
    intro r' c'
    by_cases h1 : r' = r <;> by_cases h2 : c' = c <;> simp [h1, h2]
  simp only [weigh, this, add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single r (fun r' _ h => by simp [h]) (by simp [hr]), sum_eq_single c (fun c' _ h => by simp [h]) (by simp [hc])]
  simp [mul_assoc]

theorem add_lin_spec (lin : Slice Fps) (f : ℕ → ℕ → F) (h : Grid lin.val 146 f) (terms : Slice (Usize × Usize × field.Fp))
    (ht : ∀ t ∈ terms.val, t.1.val < 146 ∧ t.2.1.val < 16 ∧ Canon t.2.2) (w : field.Fp) (cw : Canon w) :
    lppc.add_lin lin terms w ⦃ r => ∃ g, Grid r.val 146 g ∧ ∀ wt val, weigh 146 g wt val =
      weigh 146 f wt val + fp w * (terms.val.map fun t => fp t.2.2 * (wt t.2.1.val * val t.1.val)).sum ⦄ := by
  unfold lppc.add_lin lppc.add_lin_loop
  refine index_loop _ (fun j (r : Slice Fps) => ∃ g, Grid r.val 146 g ∧ ∀ wt val, weigh 146 g wt val =
      weigh 146 f wt val + fp w * ((terms.val.take j).map fun t => fp t.2.2 * (wt t.2.1.val * val t.1.val)).sum)
    _ _ _ _ (by simp) ⟨f, h, by simp⟩ ?_ ?_
  · rintro j it it' r hj en ⟨g, h1, h2⟩
    have hj : j.val < terms.val.length := by simpa using hj
    simp only [lppc.add_lin_loop.body, en, bind_tc_ok]
    step as ⟨a, c, x, e⟩
    obtain ⟨t1, t2, t3⟩ := ht _ (e ▸ List.getElem_mem hj)
    dsimp only at t1 t2 t3
    have l1 := h1.1
    step as ⟨v, back, hv, hback⟩
    have hv' : Holds v.val ((List.range 16).map (g a.val)) := hv ▸ h1.2 _ (by omega)
    have l2 : v.val.length = 16 := by simpa using hv'.length
    step as ⟨y, back1, hy, hback1⟩
    have cy : Canon y := hy ▸ hv'.canon (by omega)
    have vy : fp y = g a.val c.val := by rw [hy, hv'.get, getD_range_map _ _ _ _ t2]
    step as ⟨f2, c2, e2⟩
    step as ⟨f3, c3, e3⟩
    refine ⟨_, rfl, fun r' c' => if r' = a.val ∧ c' = c.val then fp f3 else g r' c', ?_, fun wt val => ?_⟩
    · rw [hback, Slice.set_val_eq]
      exact h1.set a.val c.val (by omega) _ f3 c3 (by rw [hback1, ← hv]; simp)
    · rw [e3, vy, weigh_add _ _ _ _ _ _ t1 t2, h2, List.take_add_one, List.getElem?_eq_getElem hj, ← e, e2]
      simp only [Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      ring
  · rintro it it' r en h1
    simp only [lppc.add_lin_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    simpa using h1

theorem place_of_found (pairs : Slice (Usize × Usize)) (a b : Usize) (h : (a, b) ∈ pairs.val) :
    lppc.place_of pairs a b ⦃ i => ∃ hi : i.val < pairs.val.length, pairs.val[i.val] = (a, b) ⦄ := by
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem h
  have big : pairs.val.length ≤ Usize.max := by scalar_tac
  unfold lppc.place_of lppc.place_of_loop
  apply loop.spec_decr_nat (fun i => n - i.val) (fun i => i.val ≤ n)
  · intro i hi
    unfold lppc.place_of_loop.body
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨x, y, hp⟩
    have ne : x ≠ a ∨ y ≠ b → i.val < n := fun c => lt_of_le_of_ne hi fun c2 => by
      subst c2
      rw [e] at hp
      simp_all
    split
    · rename_i c1
      have := ne (.inl (by simpa using c1))
      step as ⟨i3, h3⟩
      omega
    · rename_i c1
      step as ⟨x', y', hp'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hp'.trans hp.symm)
      split
      · rename_i c2
        have := ne (.inr (by simpa using c2))
        step as ⟨i3, h3⟩
        omega
      · rename_i c2
        refine (spec_ok _).2 ⟨by omega, ?_⟩
        rw [← hp]
        exact Prod.ext (UScalar.eq_of_val_eq (by simpa using c1)) (UScalar.eq_of_val_eq (by simpa using c2))
  · simp

/-- The product of the values of the pair of rows at a place of the list. -/
def pairValue (pairs : List (Usize × Usize)) (val : ℕ → F) (i : ℕ) : F :=
  match pairs[i]? with
  | some p => val p.1.val * val p.2.val
  | none => 0

theorem add_quad_spec (quad : Slice Fps) (pairs : Slice (Usize × Usize)) (f : ℕ → ℕ → F) (h : Grid quad.val pairs.val.length f)
    (terms : Slice (Usize × Usize × Usize × field.Fp))
    (ht : ∀ t ∈ terms.val, (t.1, t.2.1) ∈ pairs.val ∧ t.2.2.1.val < 16 ∧ Canon t.2.2.2) (w : field.Fp) (cw : Canon w) :
    lppc.add_quad quad pairs terms w ⦃ r => ∃ g, Grid r.val pairs.val.length g ∧ ∀ wt val,
      weigh pairs.val.length g wt (pairValue pairs.val val) = weigh pairs.val.length f wt (pairValue pairs.val val) +
      fp w * (terms.val.map fun t => fp t.2.2.2 * (wt t.2.2.1.val * val t.1.val * val t.2.1.val)).sum ⦄ := by
  unfold lppc.add_quad lppc.add_quad_loop
  refine index_loop _ (fun j (r : Slice Fps) => ∃ g, Grid r.val pairs.val.length g ∧ ∀ wt val,
      weigh pairs.val.length g wt (pairValue pairs.val val) = weigh pairs.val.length f wt (pairValue pairs.val val) +
      fp w * ((terms.val.take j).map fun t => fp t.2.2.2 * (wt t.2.2.1.val * val t.1.val * val t.2.1.val)).sum)
    _ _ _ _ (by simp) ⟨f, h, by simp⟩ ?_ ?_
  · rintro j it it' r hj en ⟨g, h1, h2⟩
    have hj : j.val < terms.val.length := by simpa using hj
    simp only [lppc.add_quad_loop.body, en, bind_tc_ok]
    step as ⟨a, b, c, x, e⟩
    obtain ⟨t1, t2, t3⟩ := ht _ (e ▸ List.getElem_mem hj)
    dsimp only at t1 t2 t3
    have l1 := h1.1
    step with place_of_found pairs a b t1 as ⟨i, hi, ei⟩
    step as ⟨v, back, hv, hback⟩
    have hv' : Holds v.val ((List.range 16).map (g i.val)) := hv ▸ h1.2 _ (by omega)
    have l2 : v.val.length = 16 := by simpa using hv'.length
    step as ⟨y, back1, hy, hback1⟩
    have cy : Canon y := hy ▸ hv'.canon (by omega)
    have vy : fp y = g i.val c.val := by rw [hy, hv'.get, getD_range_map _ _ _ _ t2]
    step as ⟨f2, c2, e2⟩
    step as ⟨f3, c3, e3⟩
    refine ⟨_, rfl, fun r' c' => if r' = i.val ∧ c' = c.val then fp f3 else g r' c', ?_, fun wt val => ?_⟩
    · rw [hback, Slice.set_val_eq]
      exact h1.set i.val c.val (by omega) _ f3 c3 (by rw [hback1, ← hv]; simp)
    · rw [e3, vy, weigh_add _ _ _ _ _ _ hi t2, h2, List.take_add_one, List.getElem?_eq_getElem hj, ← e, e2]
      simp only [Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, pairValue,
        List.getElem?_eq_getElem hi, ei]
      ring
  · rintro it it' r en h1
    simp only [lppc.add_quad_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    simpa using h1

theorem combine_range (γ x : List F) (n : ℕ) (h1 : n ≤ γ.length) (h2 : x.length = n) :
    combine γ x = ∑ i ∈ range n, γ.getD i 0 * x.getD i 0 := by
  subst h2
  induction x generalizing γ with
  | nil => simp [combine]
  | cons a x ih =>
    cases γ with
    | nil => simp at h1
    | cons g γ =>
      have := ih γ (by simpa using h1)
      unfold combine at this ⊢
      rw [List.length_cons, sum_range_succ']
      simp only [List.zipWith_cons_cons, List.sum_cons, this, List.getD_cons_succ, List.getD_cons_zero, add_comm]

theorem SystemIs.lengths {sys : lppc.System} {s : Input} (h : SystemIs sys s) :
    sys.parallel.val.length = 103 ∧ sys.global.val.length = 659 :=
  ⟨h.parallel.length_eq.trans parallels_length, h.global.length_eq.trans (globals_length s)⟩
theorem SystemIs.global_at {sys : lppc.System} {s : Input} (h : SystemIs sys s) (j : ℕ) (hj : j < sys.global.val.length) :
    GlobalIs sys.global.val[j] ((globals s)[j]'(h.global.length_eq ▸ hj)) := List.Forall₂.get h.global hj _

theorem weights_spec' (sys : lppc.System) (s : Input) (hs : SystemIs sys s) (g : Slice field.Fp) (γ : List F) (hγ : Holds g.val γ)
    (lγ : γ.length = 762) : lppc.System.weights sys g ⦃ lin quad => ∃ f f', Grid lin.val 146 f ∧ Grid quad.val sys.pairs.val.length f' ∧
      ∀ wt val, weigh 146 f wt val + weigh sys.pairs.val.length f' wt (pairValue sys.pairs.val val) =
        combine (γ.drop 103) ((globals s).map (·.form ⟨wt, fun p => val p.1⟩)) ⦄ := by
  have big := @usize_big
  obtain ⟨l1, l2⟩ := hs.lengths
  have lg : g.val.length = 762 := hγ.length.trans lγ
  unfold lppc.System.weights
  obtain ⟨v, e1, z1⟩ := spec_imp_exists (zero_grid sys.s sys.rows hs.s16)
  obtain ⟨v', e2, z2⟩ := spec_imp_exists (zero_grid sys.s sys.pairs.len hs.s16)
  obtain rfl : v = v' := by simpa [e1] using e2
  simp only [e1, bind_tc_ok]
  step with z1 as ⟨lin0, g1⟩
  step with z2 as ⟨quad0, g2⟩
  rw [hs.rows] at g1
  rw [vec_len_val] at g2
  unfold lppc.System.weights_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec Fps × alloc.vec.Vec Fps) => ∃ f f', Grid r.1.val 146 f ∧
      Grid r.2.val sys.pairs.val.length f' ∧ ∀ wt val, weigh 146 f wt val + weigh sys.pairs.val.length f' wt (pairValue sys.pairs.val val) =
        ∑ i ∈ range j, γ.getD (103 + i) 0 * ((globals s).map (·.form ⟨wt, fun p => val p.1⟩)).getD i 0)
    _ _ _ _ (by simp) ⟨_, _, g1, g2, by simp [weigh]⟩ ?_ ?_
  · rintro j it it' ⟨lin, quad⟩ hj en ⟨f, f', h1, h2, h3⟩
    have hj : j.val < 659 := by rw [← l2]; simpa using hj
    simp only [lppc.System.weights_loop.body, en, bind_tc_ok]
    step with deref_mut_spec lin as ⟨a, back, ha, hback⟩
    step as ⟨G, hG⟩
    obtain ⟨inside, -, -, form⟩ := hG ▸ hs.global_at j.val (by omega)
    step as ⟨i, hi⟩
    rw [vec_len_val, l1] at hi
    step as ⟨w, hw⟩
    have cw : Canon w := hw ▸ hγ.canon (by omega)
    have vw : fp w = γ.getD (103 + j.val) 0 := by rw [hw, hγ.get, hi]
    step with add_lin_spec a f (ha ▸ h1) (alloc.vec.Vec.deref G.lin) (by simpa using inside.lin) w cw as ⟨f1, a1, k1, k2⟩
    step with deref_mut_spec quad as ⟨b, back1, hb, hback1⟩
    step as ⟨G', hG'⟩
    obtain rfl : G' = G := hG'.trans hG.symm
    step as ⟨i', hi'⟩
    rw [vec_len_val, l1] at hi'
    step as ⟨w', hw'⟩
    have cw' : Canon w' := hw' ▸ hγ.canon (by omega)
    have vw' : fp w' = γ.getD (103 + j.val) 0 := by rw [hw', hγ.get, hi']
    step with add_quad_spec b (alloc.vec.Vec.deref sys.pairs) f' (by rw [deref_val, hb]; exact h2) (alloc.vec.Vec.deref G'.quad)
      (fun t ht => by
        rw [deref_val] at ht ⊢
        exact ⟨hs.pairs G' (hG ▸ List.getElem_mem _) t ht, (inside.quad t ht).2.2⟩) w' cw' as ⟨f2, b1, k3, k4⟩
    rw [deref_val] at k2 k3
    simp only [deref_val] at k4
    refine ⟨_, rfl, f1, f2, by rw [hback]; exact k1, by rw [hback1]; exact k3, fun wt val => ?_⟩
    have lG := globals_length s
    rw [k2, k4, sum_range_succ, ← h3, vw, vw', List.getD_eq_getElem (List.map _ _) _ (by simpa [lG] using hj), List.getElem_map,
      ← form, formOf]
    simp only [Reading.one, Reading.two]
    ring
  · rintro it it' ⟨lin, quad⟩ en ⟨f, f', h1, h2, h3⟩
    simp only [lppc.System.weights_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, f, f', h1, h2, fun wt val => ?_⟩
    rw [h3, vec_len_val, l2, combine_range _ _ 659 (by simp [lγ]) (by simp [globals_length])]
    refine sum_congr rfl fun i _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

end Refine.Glaze.Argument
