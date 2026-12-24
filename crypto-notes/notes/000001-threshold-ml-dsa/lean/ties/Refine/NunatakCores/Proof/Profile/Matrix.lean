import Refine.NunatakCores.Proof.Profile.Runs
/-! # The matrix of a chain -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
variable {p : Profile}

abbrev Rows32 := alloc.vec.Vec (alloc.vec.Vec I32)
/-- Rows of words as lists of integers. -/
def rowsOf (v : Rows32) : List (List ℤ) := v.val.map (ints ·.val)
theorem ints_get {ty} (l : List (IScalar ty)) {s : ℕ} (h : s < l.length) : (ints l)[s]! = l[s].val := by simp [ints, h]
theorem ints_set {ty} (l : List (IScalar ty)) {i : ℕ} (h : i < l.length) (u : IScalar ty) (s : ℕ) :
    (ints (l.set i u))[s]! = if s = i then u.val else (ints l)[s]! := by
  split
  · subst s; simp [ints, h]
  · simp [ints, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem rowsOf_get (v : Rows32) {w : ℕ} (h : w < v.val.length) : (rowsOf v)[w]! = ints v.val[w].val := by simp [rowsOf, h]
theorem min32_spec (x : I32) : core.cmp.Ord.min.trait_default core.cmp.OrdI32 x 0#i32 ⦃ r => r.val = min x.val 0 ⦄ := by
  simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdI32.lt]
  split_ifs <;> simp [WP.spec_ok] <;> scalar_tac
theorem max32_spec (x : I32) : core.cmp.Ord.max.trait_default core.cmp.OrdI32 x 0#i32 ⦃ r => r.val = max x.val 0 ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body, core.cmp.impls.PartialOrdI32.lt]
  split_ifs <;> simp [WP.spec_ok] <;> scalar_tac

/-- The row and the value on zeros of one more addition. -/
def rowOf (D : ℕ) (R : List (List ℤ)) (a : List (ℕ × ℤ)) : List ℤ := (List.range D).map fun s => (a.map fun t => t.2 * (R[t.1]!)[s]!).sum
def zeroOf (Z : List ℤ) (a : List (ℕ × ℤ)) : ℤ := (a.map fun t => t.2 * Z[t.1]! + min t.2 0).sum
def grow (D : ℕ) (x : List (List ℤ) × List ℤ) (a : List (ℕ × ℤ)) : List (List ℤ) × List ℤ := (x.1 ++ [rowOf D x.1 a], x.2 ++ [zeroOf x.2 a])
def unitRows (D : ℕ) : List (List ℤ) := (List.range D).map fun i => (List.replicate D 0).set i 1
def grownRows (D : ℕ) (adds : List (List (ℕ × ℤ))) : List (List ℤ) × List ℤ := adds.foldl (grow D) (unitRows D, List.replicate D 0)
/-- Bounds under which an addition runs. -/
def Good (D : ℕ) (x : List (List ℤ) × List ℤ) (a : List (ℕ × ℤ)) : Prop :=
  (∀ row ∈ x.1, row.length = D ∧ ∀ y ∈ row, |y| ≤ 8) ∧ (∀ z ∈ x.2, |z| ≤ 64) ∧ a.length ≤ 9 ∧
    ∀ t ∈ a, t.1 < x.1.length ∧ t.1 < x.2.length ∧ |t.2| ≤ 1

theorem add_row (rows : Rows32) (row : alloc.vec.Vec I32) (D w : Usize) (f : I32) (B : ℤ) (hB : B ≤ 100) (hw : w.val < rows.val.length)
    (hl : rows.val[w.val].val.length = D.val) (hr : ∀ y ∈ rows.val[w.val].val, |y.val| ≤ 8) (hf : |f.val| ≤ 1)
    (h : row.val.length = D.val) (hb : ∀ y ∈ row.val, |y.val| ≤ B) :
    profile.Chain.matrix_loop1_loop0_loop0 ⟨0#usize, D⟩ rows row w f ⦃ r => r.val.length = D.val ∧ (∀ y ∈ r.val, |y.val| ≤ B + 8) ∧
      ∀ s < D.val, (ints r.val)[s]! = (ints row.val)[s]! + f.val * ((rowsOf rows)[w.val]!)[s]! ⦄ := by
  unfold profile.Chain.matrix_loop1_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec I32) => r.val.length = D.val ∧ ∀ s < D.val, (ints r.val)[s]! =
    (ints row.val)[s]! + if s < k then f.val * ((rowsOf rows)[w.val]!)[s]! else 0) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    simp only [profile.Chain.matrix_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨x, hx⟩
    have bx := hr x (hx ▸ List.getElem_mem _)
    have : |f.val * x.val| ≤ 8 := by rw [abs_mul]; nlinarith [abs_nonneg f.val, abs_nonneg x.val]
    have := abs_le.1 this
    step as ⟨y, hy⟩
    step as ⟨z, back, hz, hback⟩
    have ez : z.val = (ints row.val)[i.val]! := by
      have := h2 i.val hi
      rwa [if_neg (lt_irrefl _), add_zero, ints_get _ (by omega), ← hz] at this
    have bz : |z.val| ≤ B := by rw [ez, ints_get _ (by omega)]; exact hb _ (List.getElem_mem _)
    have := abs_le.1 bz
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by simp [hback, h1], fun s hs => ?_⟩
    have eb : (back u).val = r.val.set i.val u := by simp [hback]
    have ex : ((rowsOf rows)[w.val]!)[i.val]! = x.val := by rw [rowsOf_get _ hw, ints_get _ (by omega), hx]
    rw [eb, ints_set _ (by omega)]
    split
    · subst s
      rw [if_pos (by omega), ← ez, ex, hu, hy]
    · rw [h2 s hs]
      split_ifs <;> first | rfl | omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [profile.Chain.matrix_loop1_loop0_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, fun y hy => ?_, fun s hs => by rw [h2 s hs, if_pos hs]⟩
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
    have := h2 s (by omega)
    rw [if_pos (by omega), ints_get _ hs, ints_get _ (by omega), rowsOf_get _ hw, ints_get _ (by omega)] at this
    have b1 := hb _ (List.getElem_mem (show s < row.val.length by omega))
    have b2 := hr _ (List.getElem_mem (show s < rows.val[w.val].val.length by omega))
    rw [this]
    refine (abs_add_le ..).trans (add_le_add b1 ?_)
    rw [abs_mul]; nlinarith [abs_nonneg f.val, abs_nonneg (rows.val[w.val].val[s]'(by omega)).val]

theorem add_terms (rows : Rows32) (zeros : alloc.vec.Vec I64) (a : alloc.vec.Vec (Usize × I32)) (row : alloc.vec.Vec I32) (D : Usize)
    (h : Good D.val (rowsOf rows, ints zeros.val) (terms a)) (hr : row.val = List.replicate D.val 0#i32) :
    profile.Chain.matrix_loop1_loop0 ⟨0#usize, a.len⟩ D rows zeros a row 0#i64 ⦃ r z =>
      ints r.val = rowOf D.val (rowsOf rows) (terms a) ∧ z.val = zeroOf (ints zeros.val) (terms a) ⦄ := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have la : (terms a).length = a.val.length := by simp [terms]
  unfold profile.Chain.matrix_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec I32 × I64) => x.1.val.length = D.val ∧ (∀ y ∈ x.1.val, |y.val| ≤ 8 * k) ∧
    (∀ s < D.val, (ints x.1.val)[s]! = (((terms a).take k).map fun t => t.2 * ((rowsOf rows)[t.1]!)[s]!).sum) ∧ |x.2.val| ≤ 65 * k ∧
    x.2.val = zeroOf (ints zeros.val) ((terms a).take k)) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [hr, ints, zeroOf]
  · rintro i it it' ⟨r, z⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi
    simp only [profile.Chain.matrix_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨w, f, ht⟩
    have et : (terms a)[i.val]'(by omega) = (w.val, f.val) := by simp [terms, ← ht]
    obtain ⟨t1, t2, t3⟩ := g4 _ (et ▸ List.getElem_mem _)
    simp only [rowsOf, List.length_map, ints_length] at t1 t2
    obtain ⟨r1, r2⟩ := g1 (ints rows.val[w.val].val) (List.mem_map_of_mem (List.getElem_mem t1))
    refine spec_bind (add_row rows r D w f (8 * i.val) (by omega) t1 (by simpa using r1)
      (fun y hy => r2 _ (List.mem_map_of_mem hy)) t3 h1 h2) ?_
    rintro r' ⟨k1, k2, k3⟩
    step as ⟨f', hf'⟩
    have ef : f'.val = f.val := by rw [hf']; scalar_tac
    step as ⟨y, hy⟩
    have by' : |y.val| ≤ 64 := g2 _ (hy ▸ List.mem_map_of_mem (List.getElem_mem _))
    have : |f'.val * y.val| ≤ 64 := by rw [abs_mul, ef]; nlinarith [abs_nonneg f.val, abs_nonneg y.val]
    have := abs_le.1 this
    have := abs_le.1 t3
    have := abs_le.1 h4
    step as ⟨u, hu⟩
    refine spec_bind (min32_spec f) fun m hm => ?_
    step as ⟨m', hm'⟩
    have em : m'.val = min f.val 0 := by rw [hm', ← hm]; scalar_tac
    step as ⟨v, hv⟩
    step as ⟨z', hz'⟩
    have tk : (terms a).take (i.val + 1) = (terms a).take i.val ++ [(w.val, f.val)] := by rw [← et, List.take_succ_eq_append_getElem]
    refine ⟨_, rfl, k1, fun y hy => (k2 y hy).trans (by push_cast; omega), fun s hs => ?_, abs_le.2 (by push_cast; omega), ?_⟩
    · rw [k3 s hs, h3 s hs, tk]; simp
    · dsimp only
      rw [tk, hz', h5, hv, hu, em, ef, hy, ← ints_get _ t2]
      simp [zeroOf]
  · rintro it it' ⟨r, z⟩ e ⟨h1, -, h3, -, h5⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← la, List.take_length] at h1 h3 h5
    simp only [profile.Chain.matrix_loop1_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [rowOf, h1]) fun s hs _ => ?_, h5⟩
    have := h3 s (by simpa [h1] using hs)
    rw [getElem!_pos (ints r.val) s hs] at this
    simp [rowOf, this]

theorem unit_rows (D : Usize) : profile.Chain.matrix_loop0 ⟨0#usize, D⟩ D (alloc.vec.Vec.new _) ⦃ r => rowsOf r = unitRows D.val ⦄ := by
  unfold profile.Chain.matrix_loop0
  refine index_loop _ (fun k (r : Rows32) => rowsOf r = (List.range k).map fun i => (List.replicate D.val 0).set i 1) _ _ _ _ (by simp)
    (by simp [rowsOf]) ?_ ?_
  · rintro i it it' r hi e h
    simp only [profile.Chain.matrix_loop0.body, e, bind_tc_ok]
    have l : r.val.length = i.val := by simpa [rowsOf] using congrArg List.length h
    step as ⟨row, hrow⟩
    step as ⟨x, back, hx, hback⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← h]
    simp [rowsOf, hr', hback, hrow, ints, List.map_set]
  · rintro it it' r e h
    simp only [profile.Chain.matrix_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem grownRows_length (D : ℕ) (adds : List (List (ℕ × ℤ))) : (grownRows D adds).1.length = D + adds.length ∧ (grownRows D adds).2.length = D + adds.length := by
  induction adds using List.reverseRecOn with
  | nil => simp [grownRows, unitRows]
  | append_singleton l a ih => simp only [grownRows, List.foldl_concat, grow] at ih ⊢; simp [ih.1, ih.2, add_assoc]

theorem all_adds (D n : Usize) (inner lines : alloc.vec.Vec (alloc.vec.Vec (Usize × I32))) (rows : Rows32) (zeros : alloc.vec.Vec I64)
    (adds : List (List (ℕ × ℤ))) (ea : adds = inner.val.map terms ++ lines.val.map terms) (hn : n.val = adds.length) (hD : D.val + n.val < 2 ^ 16)
    (good : ∀ k < adds.length, Good D.val (grownRows D.val (adds.take k)) adds[k]!)
    (h1 : rowsOf rows = unitRows D.val) (h2 : ints zeros.val = List.replicate D.val 0) :
    profile.Chain.matrix_loop1 ⟨0#usize, n⟩ D inner lines rows zeros ⦃ r z => (rowsOf r, ints z.val) = grownRows D.val adds ⦄ := by
  have := @usize_big
  unfold profile.Chain.matrix_loop1
  refine index_loop _ (fun k (x : Rows32 × alloc.vec.Vec I64) => (rowsOf x.1, ints x.2.val) = grownRows D.val (adds.take k)) _ _ _ _ (by simp)
    (by simp [grownRows, h1, h2]) ?_ ?_
  · rintro i it it' ⟨r, z⟩ hi e h
    dsimp only at h
    simp only [profile.Chain.matrix_loop1.body, e, bind_tc_ok]
    have la : adds.length = inner.val.length + lines.val.length := by simp [ea]
    have ll := grownRows_length D.val (adds.take i.val)
    rw [← h, List.length_take] at ll
    simp only [rowsOf, List.length_map, ints_length] at ll
    refine spec_bind (Pₘ := fun a => terms a = adds[i.val]!) ?_ fun a ha => ?_
    · split
      · have : i.val < inner.val.length := by scalar_tac
        step as ⟨a, ha⟩
        simp [ea, ha, List.getElem?_append_left, this]
      · have : ¬ i.val < inner.val.length := by scalar_tac
        step as ⟨j, hj⟩
        step as ⟨a, ha⟩
        have ej : j.val = i.val - inner.val.length := by scalar_tac
        rw [ea, ha, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [ej]
    step as ⟨row, hrow⟩
    refine spec_bind (add_terms r z a row D (by rw [h, ha]; exact good _ (by omega)) hrow) ?_
    rintro ⟨row', z'⟩ ⟨k1, k2⟩
    step as ⟨r', hr'⟩
    step as ⟨zs, hzs⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), grownRows, List.foldl_concat, ← grownRows, ← h, ← getElem!_pos adds i.val (by omega), ← ha]
    simp only [grow, ← k1, ← k2]
    simp [rowsOf, hr', hzs, ints]
  · rintro it it' ⟨r, z⟩ e h
    simp only [profile.Chain.matrix_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [hn] using h⟩

theorem negate (zeros : alloc.vec.Vec I64) (a : Usize) (ha : a.val ≤ zeros.val.length) (hz : ∀ z ∈ ints zeros.val, |z| ≤ 64) :
    profile.Chain.matrix_loop2 ⟨a, zeros.len⟩ zeros (alloc.vec.Vec.new _) ⦃ r => ints r.val = ((ints zeros.val).drop a.val).map (-·) ⦄ := by
  unfold profile.Chain.matrix_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec I64) => a.val ≤ k ∧ ints r.val = (((ints zeros.val).take k).drop a.val).map (-·)) _ _ _ _
    (by simpa using ha) (by simp [ints]) ?_ ?_
  · rintro i it it' r hi e ⟨h0, h⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi
    simp only [profile.Chain.matrix_loop2.body, e, bind_tc_ok]
    have l : r.val.length ≤ i.val := by have := congrArg List.length h; simp at this; omega
    have := zeros.property
    step as ⟨x, hx⟩
    have := abs_le.1 (hz x.val (hx ▸ List.mem_map_of_mem (List.getElem_mem _)))
    step as ⟨y, hy⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.drop_append_of_le_length (by simp; omega), List.map_append, ← h, hr']
    simp [ints, hy, hx]
  · rintro it it' r e ⟨-, h⟩
    simp only [profile.Chain.matrix_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h, List.take_of_length_le (by simp)]⟩

/-- The additions of a chain as lists of terms. -/
def addsOf (c : Adds) : List (List (ℕ × ℤ)) := c.inner.map (·.map term) ++ c.lines.map (·.map term)
instance (D x a) : Decidable (Good D x a) := by unfold Good; infer_instance
theorem matrix_all (h : Cores p) : let c := chain p
    (∀ k < (addsOf c).length, Good c.D (grownRows c.D ((addsOf c).take k)) (addsOf c)[k]!) ∧ (∀ z ∈ (grownRows c.D (addsOf c)).2, |z| ≤ 64) ∧
    (grownRows c.D (addsOf c)).1.drop (c.D + c.inner.length) = (List.range c.lines.length).map c.row ∧
    ((grownRows c.D (addsOf c)).2.drop (c.D + c.inner.length)).map (-·) = (List.range c.lines.length).map c.lost :=
  h.onChain (P := fun _ _ c => (∀ k < (addsOf c).length, Good c.D (grownRows c.D ((addsOf c).take k)) (addsOf c)[k]!) ∧
    (∀ z ∈ (grownRows c.D (addsOf c)).2, |z| ≤ 64) ∧
    (grownRows c.D (addsOf c)).1.drop (c.D + c.inner.length) = (List.range c.lines.length).map c.row ∧
    ((grownRows c.D (addsOf c)).2.drop (c.D + c.inner.length)).map (-·) = (List.range c.lines.length).map c.lost)
    (by decide +kernel) (by decide +kernel)

theorem matrix_spec' (c : profile.Chain) (h : Cores p) (hc : IsChain c (chain p)) : profile.Chain.matrix c ⦃ m n =>
    m.val.map (ints ·.val) = (List.range (lines p)).map (chain p).row ∧ ints n.val = (List.range (lines p)).map (chain p).lost ⦄ := by
  obtain ⟨g1, g2, g3, g4⟩ := matrix_all h
  change ∀ k < (addsOf (chain p)).length, Good (chain p).D (grownRows (chain p).D ((addsOf (chain p)).take k)) (addsOf (chain p))[k]! at g1
  change ∀ z ∈ (grownRows (chain p).D (addsOf (chain p))).2, |z| ≤ 64 at g2
  change (grownRows (chain p).D (addsOf (chain p))).1.drop ((chain p).D + (chain p).inner.length) = (List.range (lines p)).map (chain p).row at g3
  change ((grownRows (chain p).D (addsOf (chain p))).2.drop ((chain p).D + (chain p).inner.length)).map (-·) = (List.range (lines p)).map (chain p).lost at g4
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨-, b1, b2, b3⟩ := h.lines_le
  have l2 : c.inner.val.length = (chain p).inner.length := by simpa using congrArg List.length c2
  have l3 : c.lines.val.length = lines p := by simpa [lines] using congrArg List.length c3
  have := @usize_big
  have ll := grownRows_length (chain p).D (addsOf (chain p))
  have la : (addsOf (chain p)).length = (chain p).inner.length + lines p := by simp [addsOf, lines]
  rw [← c1] at g1 g2 g3 g4 ll
  unfold profile.Chain.matrix
  step as ⟨zeros, hz⟩
  refine spec_bind (unit_rows _) fun rows hrows => ?_
  step as ⟨n, hn⟩
  refine spec_bind (all_adds _ n _ _ rows zeros (addsOf (chain p)) (by rw [c2, c3, addsOf]) (by scalar_tac) (by scalar_tac) g1 hrows
    (by simp [hz, ints])) ?_
  rintro ⟨r, z⟩ e
  replace e : (rowsOf r, ints z.val) = _ := e
  rw [← e] at g2 g3 g4 ll
  simp only [rowsOf, List.length_map, ints_length] at ll
  step as ⟨a, ha⟩
  have ea : a.val = c.summands.val + (chain p).inner.length := by scalar_tac
  refine spec_bind (negate z a (by omega) g2) fun m hm => ?_
  step as ⟨s, hs⟩
  have cl : ∀ x : alloc.vec.Vec I32, (core.clone.CloneallocvecVec core.clone.CloneI32).clone x = ok x := fun x => by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneI32.clone) (s := x.slice) (by simp))
    simp [alloc.vec.CloneVec.clone, e]
  step as ⟨v, hv⟩
  refine ⟨?_, by rw [hm, ea, g4]⟩
  rw [← g3, ← ea, show v.val = s.val by rw [hv]; rfl, hs, List.map_drop]
  rfl
@[step] theorem matrix_spec (c : profile.Chain) (h : Row p) (hc : IsChain c (chain p)) : profile.Chain.matrix c ⦃ m n =>
    m.val.map (ints ·.val) = (List.range (lines p)).map (chain p).row ∧ ints n.val = (List.range (lines p)).map (chain p).lost ⦄ :=
  matrix_spec' c (.inl h) hc

end Refine.NunatakCores.Proof
