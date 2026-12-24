import Refine.GlazeProof.Proof.Prover.Poly
/-! # The commitment -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)
variable {sh : pcs.Shape} {L : Level}

theorem numbers (m : L ∈ levels) : L.points ≤ 7 ∧ 1 ≤ L.reps ∧ L.reps ≤ 6 ∧ 0 < L.nc ∧ L.nc ≤ 59 ∧ L.nu ≤ 4 * L.nc ∧ L.nr = 4 * (16 + L.points) ∧
    L.tests ≤ 22 ∧ 0 < L.queries ∧ L.queries ≤ 32 ∧ L.salt ≤ 32 ∧ L.hash ≤ 64 ∧ 6 ≤ L.points := by
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> decide +kernel
theorem lengths (h : ShapeIs sh L) : sh.degs.val.length = L.polys ∧ sh.cols.val.length = L.polys ∧ sh.first.val.length = L.polys :=
  ⟨by simpa using congrArg List.length h.degs, by simpa using congrArg List.length h.cols, by simpa using congrArg List.length h.first⟩
theorem entries_at (h : ShapeIs sh L) (j : ℕ) (hj : j < L.polys) : (∀ q, (sh.degs.val[j]'q).val = L.degree j) ∧
    (∀ q, (sh.cols.val[j]'q).val = L.columns j) ∧ ∀ q, (sh.first.val[j]'q).val = L.first j :=
  ⟨fun q => by rw [nats_at h.degs q]; simp [hj], fun q => by rw [nats_at h.cols q]; simp [hj], fun q => by rw [nats_at h.first q]; simp [hj]⟩
theorem degree_facts (m : L ∈ levels) (j : ℕ) : L.degree j < 200 ∧ 16 * L.columns j + L.points ≤ L.degree j + 17 := by
  have := numbers m
  simp only [Level.columns, Level.degree, Level.d1, Level.d2, Level.dRow]
  split_ifs <;> omega
@[step] theorem coefficient_safe (a i) : pcs.coefficient a i ⦃ _ => True ⦄div := by
  unfold pcs.coefficient
  onward
theorem poly_matrix_safe (m : L ∈ levels) (h : ShapeIs sh L) (j : Usize) (hj : j.val < L.polys) (a c) (hc : Live c) :
    pcs.poly_matrix sh j a c ⦃ r c' => Mx r.val (16 + L.points) (L.columns j.val) ∧ Live c' ⦄div := by
  unfold pcs.poly_matrix pcs.Shape.shift
  have := numbers m; have := lengths h; have := columns_facts L (small m) j.val; have := degree_facts m j.val
  have := h.mu; have := h.lp
  obtain ⟨e1, e2, -⟩ := entries_at h _ hj
  step as ⟨n, hn, _⟩
  have hn : n.val = L.columns j.val := hn ▸ e2 _
  step as ⟨n', hn', _⟩
  have hn' : n'.val = L.columns j.val := hn' ▸ e2 _
  step; step
  step as ⟨d, hd, _⟩
  have hd : d.val = L.degree j.val := hd ▸ e1 _
  step; step as ⟨δ, hδ⟩
  have : δ.val ≤ 16 := by scalar_tac
  step as ⟨v, hv, _⟩; step as ⟨k, hk⟩; step as ⟨x, hx, _⟩
  have hx : Mx x.val (16 + L.points) (L.columns j.val) := by rwa [hv, hn, show k.val = 16 + L.points by omega] at hx
  refine dspec_bind' (Pₘ := fun r => Mx r.val (16 + L.points) (L.columns j.val)) ?_ fun r hr => ?_
  · unfold pcs.poly_matrix_loop0
    refine dspan _ (fun _ s => Mx s.val (16 + L.points) (L.columns j.val))
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
        simp only [pcs.poly_matrix_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.poly_matrix_loop0.body, e, plain] at hI ⊢
    step
    split
    · refine dspec_bind' (Pₘ := fun r => Mx r.val (16 + L.points) (L.columns j.val)) ?_ fun r hr => .ret (turn_cont.2 hr)
      unfold pcs.poly_matrix_loop0_loop0
      refine dspan _ (fun _ s => Mx s.val (16 + L.points) (L.columns j.val))
        _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
          simp only [pcs.poly_matrix_loop0_loop0.body, e, plain] at hI ⊢; sizes
      simp only [pcs.poly_matrix_loop0_loop0.body, e, plain] at hI ⊢
      have := hI.1
      step; step; step
      step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
      have := hI.2 v mv
      step as ⟨xy, _, _, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
      exact .ret (turn_cont.2 (hb _ ▸ hI.set _ (by rw [hb', List.length_set]; exact hI.2 v mv)))
    · step
      refine dspec_bind' (Pₘ := fun r => Mx r.val (16 + L.points) (L.columns j.val)) ?_ fun r hr => .ret (turn_cont.2 hr)
      unfold pcs.poly_matrix_loop0_loop1
      refine dspan _ (fun _ s => Mx s.val (16 + L.points) (L.columns j.val))
        _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
          simp only [pcs.poly_matrix_loop0_loop1.body, e, plain] at hI ⊢; sizes
      simp only [pcs.poly_matrix_loop0_loop1.body, e, plain] at hI ⊢
      have := hI.1
      step; step; step; step
      step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
      have := hI.2 v mv
      step as ⟨xy, _, _, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
      exact .ret (turn_cont.2 (hb _ ▸ hI.set _ (by rw [hb', List.length_set]; exact hI.2 v mv)))
  unfold pcs.poly_matrix_loop1
  refine dspan _ (fun _ s => Mx s.2.val (16 + L.points) (L.columns j.val) ∧ Live s.1)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨c, x⟩ ha hi e hI => ?_) fun _ _ ⟨c, x⟩ e hI => by
      simp only [pcs.poly_matrix_loop1.body, e, plain] at hI ⊢; sizes
  simp only [pcs.poly_matrix_loop1.body, e, plain] at hI ⊢
  refine dspec_bind' (Pₘ := fun s => Mx s.2.val (16 + L.points) (L.columns j.val) ∧ Live s.1) ?_ fun r hr => .ret (turn_cont.2 hr)
  unfold pcs.poly_matrix_loop1_loop0
  have ha' := ha; have hi' := hi
  refine dspan _ (fun _ s => Mx s.2.val (16 + L.points) (L.columns j.val) ∧ Live s.1)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨c, x⟩ ha hi e hI => ?_) fun _ _ ⟨c, x⟩ e hI => by
      simp only [pcs.poly_matrix_loop1_loop0.body, e, plain] at hI ⊢; sizes
  simp only [pcs.poly_matrix_loop1_loop0.body, e, plain] at hI ⊢
  obtain ⟨hI, hc⟩ := hI
  have := hI.1
  step as ⟨xy, _, hc1⟩; obtain ⟨f, c1⟩ := xy; simp only [uncurry_apply_pair] at *
  step
  step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hI.2 v mv
  step
  step as ⟨xy, _, _, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
  step as ⟨g⟩; step
  have hJ : Mx (back (back' g)).val (16 + L.points) (L.columns j.val) := hb _ ▸ hI.set _ (by rw [hb', List.length_set]; exact hI.2 v mv)
  have := hJ.1
  split
  on_goal 2 => step
  all_goals
    step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
    have := hJ.2 v mv
    step as ⟨xy, _, _, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
    step
    exact .ret (turn_cont.2 ⟨hb _ ▸ hJ.set _ (by rw [hb', List.length_set]; exact hJ.2 v mv), hc1⟩)
/-- The polynomials fit their degree bounds. -/
def Bounded (p : List Fps) (L : Level) : Prop := p.length = L.polys ∧ ∀ j (h : j < p.length), p[j].val.length = L.degree j + 1
theorem stacked_safe (m : L ∈ levels) (h : ShapeIs sh L) (p : Slice Fps) (hp : Bounded p.val L) (c) (hc : Live c) :
    pcs.stacked sh p c ⦃ r c' => Mx r.val L.nr L.nc ∧ Live c' ⦄div := by
  unfold pcs.stacked pcs.stacked_loop0
  have := numbers m; have := lengths h; have := h.mu; have := h.lp; have := h.nc; have := hp.1
  step as ⟨layer, hl⟩; step as ⟨v, hv, _⟩; step as ⟨x, hx, _⟩
  rw [hv, h.nc, h.nr] at hx
  refine dspan _ (fun _ s => Mx s.2.val L.nr L.nc ∧ Live s.1)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨c, x⟩ ha hi e hI => ?_) fun _ _ ⟨c, x⟩ e hI => by
      simp only [pcs.stacked_loop0.body, e, plain] at hI ⊢; sizes
  simp only [pcs.stacked_loop0.body, e, plain] at hI ⊢
  have hj : i.val < L.polys := by scalar_tac
  obtain ⟨e1, e2, e3⟩ := entries_at h _ hj
  have := degree_facts m i.val; have := first_le L _ hj; have := (small m).nu
  step as ⟨u, hu, _⟩
  have : u.val.length = L.degree i.val + 1 := hu ▸ hp.2 _ _
  step as ⟨d, hd, _⟩
  have hd : d.val = L.degree i.val := hd ▸ e1 _
  step; step; step as ⟨u'⟩
  step with poly_matrix_safe m h i hj u'.slice c hI.2 as ⟨⟩
  rename_i y hy hc1
  obtain ⟨y, c1⟩ := y
  simp only [uncurry_apply_pair] at *
  step as ⟨n, hn, _⟩
  have hn : n.val = L.columns i.val := hn ▸ e2 _
  refine dspec_bind' (Pₘ := fun r => Mx r.val L.nr L.nc) ?_ fun r hr => .ret (turn_cont.2 ⟨hr, hc1⟩)
  unfold pcs.stacked_loop0_loop0
  have := hI.1
  rename_i j _ _ _
  refine dspan _ (fun _ s => Mx s.val L.nr L.nc)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [pcs.stacked_loop0_loop0.body, e, plain] at hI ⊢; sizes
  simp only [pcs.stacked_loop0_loop0.body, e, plain] at hI ⊢
  step as ⟨f, hf, _⟩
  have hf := (congrArg (·.val) hf).trans (e3 _)
  step as ⟨g, hg⟩; step as ⟨k, hk⟩; step as ⟨col, hcol⟩
  have : k.val < 4 := by rw [hk, Nat.div_lt_iff_lt_mul (by omega)]; omega
  have : col.val < L.nc := by rw [hcol, h.nc]; exact Nat.mod_lt _ (by omega)
  refine dspec_bind' (Pₘ := fun r => Mx r.val L.nr L.nc) ?_ fun r hr => .ret (turn_cont.2 hr)
  unfold pcs.stacked_loop0_loop0_loop0
  have hi' := hi
  refine dspan _ (fun _ s => Mx s.val L.nr L.nc)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [pcs.stacked_loop0_loop0_loop0.body, e, plain] at hI ⊢; sizes
  simp only [pcs.stacked_loop0_loop0_loop0.body, e, plain] at hI ⊢
  have := hI.1; have := hy.1
  have : k.val * layer.val ≤ 3 * layer.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨z, _, mz⟩
  have := hy.2 z mz
  step; step; step
  step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hI.2 v mv
  step as ⟨xy, _, _, hb'⟩; obtain ⟨w, back'⟩ := xy; simp only [uncurry_apply_pair] at *
  exact .ret (turn_cont.2 (hb _ ▸ hI.set _ (by rw [hb', List.length_set]; exact hI.2 v mv)))
/-- The lengths of a batch, before its table. -/
structure Drawn (b : pcs.Batch) (L : Level) : Prop where
  (matrix : Mx b.matrix.val L.nr L.nc) (extra : Mx b.extra.val L.nr L.queries)
  (polys : Mx b.polys.val (L.nr + L.tests) (L.nc + L.queries)) (salts : b.salts.val.length = 8192 * L.salt)
theorem drawn_safe (m : L ∈ levels) (h : ShapeIs sh L) (hb : Based sh.lvcs (L.nc + L.queries)) (p : Slice Fps) (hp : Bounded p.val L)
    (c) (hc : Live c) (k : pcs.Hashers) (hk : k.salt.val = L.salt) : pcs.drawn sh p c k ⦃ r => Drawn r.1 L ⦄div := by
  unfold pcs.drawn; simp only [plain]
  have := numbers m; have := lengths h; have := h.nc; have := hp.1; have := h.nr; have := h.eta; have := h.queries
  step
  refine dspec_bind' (stacked_safe m h p hp c hc) ?_
  rintro ⟨x, c1⟩ ⟨hx, hc1⟩
  simp only [uncurry_apply_pair]
  step
  refine dspec_bind' (Pₘ := fun s => Live s.1 ∧ Mx s.2.1.val L.nr L.queries ∧ Mx s.2.2.val L.nr (L.nc + L.queries)) ?_ ?_
  · unfold pcs.drawn_loop0
    refine dspan _ (fun k s => Live s.1 ∧ Mx s.2.1.val k L.queries ∧ Mx s.2.2.val k (L.nc + L.queries))
      _ _ _ _ (by sizes) (by exact ⟨hc1, Mx.nil _, Mx.nil _⟩) (fun i _ it' ⟨c, u, v⟩ ha hi e hI => ?_) fun _ _ ⟨c, u, v⟩ e hI => by
        simp only [pcs.drawn_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.drawn_loop0.body, e, plain] at hI ⊢
    obtain ⟨h1, h2, h3⟩ := hI
    have := h2.1; have := h3.1; have := hx.1
    step as ⟨xy, le, hc2⟩; obtain ⟨e, c2⟩ := xy; simp only [uncurry_apply_pair] at *
    step; step as ⟨y, _, my⟩
    have := hx.2 y my
    step as ⟨z, hz⟩; step as ⟨z', hz'⟩
    step with coeffs_safe _ z'.slice _ hb (by simp [hz, hz']; omega) as ⟨q, hq⟩
    step as ⟨v', hv⟩; step as ⟨u', hu⟩
    exact .ret (turn_cont.2 ⟨hc2, hu ▸ h2.push (by omega), hv ▸ h3.push hq⟩)
  rintro ⟨c2, u, v⟩ ⟨h1, h2, h3⟩
  simp only [uncurry_apply_pair]
  refine dspec_bind' (Pₘ := fun s => Live s.1 ∧ Mx s.2.val (L.nr + L.tests) (L.nc + L.queries)) ?_ ?_
  · unfold pcs.drawn_loop1
    refine dspan _ (fun k s => Live s.1 ∧ Mx s.2.val (L.nr + k) (L.nc + L.queries))
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨c, v⟩ ha hi e hI => ?_) fun _ _ ⟨c, v⟩ e hI => by
        simp only [pcs.drawn_loop1.body, e, plain] at hI ⊢; sizes
    simp only [pcs.drawn_loop1.body, e, plain] at hI ⊢
    obtain ⟨h1, h3⟩ := hI
    have := h3.1
    step
    step as ⟨xy, le, hc2⟩; obtain ⟨e, c2⟩ := xy; simp only [uncurry_apply_pair] at *
    step as ⟨v', hv⟩
    exact .ret (turn_cont.2 ⟨hc2, hv ▸ h3.push (by omega)⟩)
  rintro ⟨c3, v⟩ ⟨h1, h3⟩
  simp only [uncurry_apply_pair]
  step with shift_one _ 13 h.log_n (by omega) as ⟨n, hn⟩
  step as ⟨n', hn'⟩; step as ⟨s, _, hs⟩
  step as ⟨xy, _, hs'⟩; obtain ⟨c4, s'⟩ := xy; simp only [uncurry_apply_pair] at *
  exact .ret ⟨hx, h2, h3, by simp only [vec_mk_val, hs', slice_val]; scalar_tac⟩
theorem exponent_spec (h : ShapeIs sh L) (p : Usize) (hp : p.val < 8192) : pcs.Shape.exponent sh p ⦃ r => r.val < 8192 ⦄ := by
  unfold pcs.Shape.exponent
  have := h.log_n
  step as ⟨i, hi⟩
  have : i.val = 5 := by rw [hi]; simp [pcs.CAP, this]
  step with shift_one _ 5 this (by omega) as ⟨a, ha⟩
  step with shift_one _ 13 h.log_n (by omega) as ⟨n, hn⟩
  step as ⟨x, hx⟩; step as ⟨y, hy⟩
  rw [ha] at hx; rw [ha, hn] at hy
  step as ⟨z, hz⟩; step as ⟨u, hu⟩
  rw [ha] at hu; rw [hy] at hz
  step as ⟨r, hr⟩
  omega
/-- The lengths of a batch with its whole table and tree. -/
structure Whole (b : pcs.Batch) (L : Level) : Prop extends Drawn b L where
  (table : b.table.val.length = 8192 * (L.nr + L.tests)) (tree : ∃ t, b.tree = .Whole t ∧ Levels t.levels.val 14)
theorem commit_safe (m : L ∈ levels) (h : ShapeIs sh L) (hb : Based sh.lvcs (L.nc + L.queries)) (p : Slice Fps) (hp : Bounded p.val L)
    (c) (hc : Live c) (k : pcs.Hashers) (hk : Fit k.leaf ∧ Fit k.node ∧ k.salt.val = L.salt) : pcs.commit sh p c k ⦃ r => Whole r.1 L ⦄div := by
  unfold pcs.commit pcs.domain_shift
  have := numbers m; have := h.nr; have := h.eta
  obtain ⟨k1, k2, k3⟩ := hk
  refine dspec_bind' (drawn_safe m h hb p hp c hc k k3) ?_
  rintro ⟨b, c1⟩ hd
  simp only [uncurry_apply_pair, bind_assoc_eq] at *
  step with shift_one _ 13 h.log_n (by omega) as ⟨n, hn⟩
  step as ⟨w, hw⟩; step as ⟨nw, hnw⟩; step as ⟨t, ht, _⟩; step; step as ⟨shift⟩
  have w0 : w.val = L.nr + L.tests := by omega
  have ht : t.val.length = 8192 * w.val := by rw [ht, hnw, hn]; rfl
  simp only [core.iter.traits.iterator.Iterator.map.default, bind_tc_ok]
  refine dspec_bind' (Pₘ := fun o => o.val.length = 8192 ∧ ∀ x ∈ o.val, x.val < 8192) ?_ fun o ⟨o1, o2⟩ => ?_
  · obtain ⟨l, l1, l2⟩ := yields_range 0#usize n
    have l3 (x) (q : x ∈ l) : x.val < 8192 := by
      have := List.mem_range'_1.1 (l1 ▸ List.mem_map_of_mem (f := fun y : Usize => y.val) q); scalar_tac
    have l4 : l.length = 8192 := by have := congrArg List.length l1; simpa [hn] using this
    have (x : Usize) : ∃ y : Usize, x.val < 8192 → pcs.Shape.exponent sh x = ok y ∧ y.val < 8192 := by
      by_cases c : x.val < 8192
      · obtain ⟨y, q⟩ := spec_imp_exists (exponent_spec h x c); exact ⟨y, fun _ => q⟩
      · exact ⟨x, fun q => (c q).elim⟩
    choose g hg using this
    rw [collect_spec (l := l.map g) (yields_map l2 fun x q => by
      simp [pcs.commit.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut, (hg x (l3 x q)).1]) (by simp [l4]; scalar_tac)]
    refine .ret ⟨by simp [l4], fun x q => ?_⟩
    obtain ⟨y, q', rfl⟩ := List.mem_map.1 (show x ∈ l.map g by simpa using q)
    exact (hg y (l3 y q')).2
  refine dspec_bind' (Pₘ := fun t => t.val.length = 8192 * w.val) ?_ fun t ht => ?_
  · unfold pcs.commit_loop0
    refine dspan _ (fun _ s => s.val.length = 8192 * w.val)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' t ha hi e hI => ?_) fun _ _ t e hI => by
        simp only [pcs.commit_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.commit_loop0.body, e, plain] at hI ⊢
    have := hd.polys.1
    step as ⟨u, _, mu⟩
    have := hd.polys.2 u mu
    step as ⟨ev, hev⟩
    refine dspec_bind' (Pₘ := fun t => t.val.length = 8192 * w.val) ?_ fun t ht => .ret (turn_cont.2 ht)
    unfold pcs.commit_loop0_loop0
    have hi' := hi
    refine dspan _ (fun _ s => s.val.length = 8192 * w.val)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' t ha hi e hI => ?_) fun _ _ t e hI => by
        simp only [pcs.commit_loop0_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.commit_loop0_loop0.body, e, plain] at hI ⊢
    step as ⟨x, _, mx⟩
    have := o2 x mx
    have : i.val * w.val ≤ 8191 * w.val := Nat.mul_le_mul_right _ (by omega)
    onward
  refine dspec_bind' (Pₘ := fun s => s.1 = k ∧ s.2.val.length = 8192) ?_ ?_
  · unfold pcs.commit_loop1
    refine dspan _ (fun k s => s.val.length = k)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' t ha hi e hI => ?_) fun _ _ t e hI => by
        simp only [pcs.commit_loop1.body, e, plain] at hI ⊢; sizes
    simp only [pcs.commit_loop1.body, e, plain] at hI ⊢
    have := hd.salts
    have : (i.val + 1) * w.val ≤ 8192 * w.val := Nat.mul_le_mul_right _ (by omega)
    have : (i.val + 1) * k.salt.val ≤ 8192 * k.salt.val := Nat.mul_le_mul_right _ (by omega)
    have : i.val * w.val ≤ (i.val + 1) * w.val := Nat.mul_le_mul_right _ (by omega)
    have : i.val * k.salt.val ≤ (i.val + 1) * k.salt.val := Nat.mul_le_mul_right _ (by omega)
    onward
  rintro ⟨_, v⟩ ⟨rfl, hv⟩
  simp only [uncurry_apply_pair] at *
  step as ⟨tr, htr⟩; step
  exact .ret ⟨⟨hd.matrix, hd.extra, hd.polys, hd.salts⟩, w0 ▸ ht, tr, rfl, htr⟩
@[step] theorem wipe_safe (v : Fps) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄div := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  refine dspec_bind' (Pₘ := fun _ => True) ?_ fun _ _ => .ret trivial
  induction v.val with
  | nil => exact .ret trivial
  | cons x l ih => exact dspec_bind' (Pₘ := fun _ => True) (.ret trivial) fun _ _ => dspec_bind' ih fun _ _ => .ret trivial
theorem set_test_safe (m : L ∈ levels) (h : ShapeIs sh L) (b : pcs.Batch) (hb : Whole b L) (g : Slice Fps) (hg : Mx g.val L.tests L.nr) :
    pcs.Batch.set_test b sh g ⦃ r => Whole r L ∧ r.test.val.length = L.tests * (L.nc + L.queries) ⦄div := by
  unfold pcs.Batch.set_test
  have := numbers m; have := h.nr; have := h.eta; have := h.nc; have := h.queries; have := hb.polys.1; have := hg.1
  step as ⟨len, hl⟩
  have hl : len.val = L.nc + L.queries := by omega
  have : sh.eta.val * len.val ≤ 22 * len.val := Nat.mul_le_mul_right _ (by omega)
  step
  refine dspec_bind' (Pₘ := fun s => s.1 = b ∧ s.2.val.length = L.tests * len.val) ?_ ?_
  swap
  · rintro ⟨_, t⟩ ⟨rfl, ht⟩
    exact .ret ⟨⟨⟨hb.matrix, hb.extra, hb.polys, hb.salts⟩, hb.table, hb.tree⟩, hl ▸ ht⟩
  unfold pcs.Batch.set_test_loop0
  refine dspan _ (fun k s => s.val.length = k * len.val)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' t ha hi e hI => ?_) fun _ _ t e hI => by
      simp only [pcs.Batch.set_test_loop0.body, e, plain] at hI ⊢; sizes
  simp only [pcs.Batch.set_test_loop0.body, e, plain] at hI ⊢
  step; step as ⟨u, _, mu⟩; step as ⟨r, hr⟩
  have : r.val.length = len.val := by rw [hr, hl]; exact hb.polys.2 u mu
  refine dspec_bind' (Pₘ := fun r => r.val.length = len.val) ?_ fun r hr => ?_
  · unfold pcs.Batch.set_test_loop0_loop0
    have hi' := hi
    refine dspan _ (fun _ s => s.val.length = len.val)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' r ha hi e hI => ?_) fun _ _ r e hI => by
        simp only [pcs.Batch.set_test_loop0_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.Batch.set_test_loop0_loop0.body, e, plain] at hI ⊢
    step as ⟨x, _, mx⟩
    have := hg.2 x mx
    step
    refine dspec_bind' (Pₘ := fun r => r.val.length = len.val) ?_ fun r hr => .ret (turn_cont.2 hr)
    unfold pcs.Batch.set_test_loop0_loop0_loop0
    have hi'' := hi
    refine dspan _ (fun _ s => s.val.length = len.val)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' r ha hi e hI => ?_) fun _ _ r e hI => by
        simp only [pcs.Batch.set_test_loop0_loop0_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.Batch.set_test_loop0_loop0_loop0.body, e, plain] at hI ⊢
    step as ⟨xy, _, _, hback⟩; obtain ⟨f, back⟩ := xy; simp only [uncurry_apply_pair] at *
    step as ⟨x, _, mx⟩
    have := hb.polys.2 x mx
    onward
  have : i.val * len.val ≤ 22 * len.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨t', ht⟩; step
  exact .ret (turn_cont.2 (by simp [ht, hI, hr, Nat.succ_mul]))

end Refine.Glaze.Safe
