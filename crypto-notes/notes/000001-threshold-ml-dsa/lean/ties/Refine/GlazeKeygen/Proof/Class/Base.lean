import Refine.GlazeKeygen.Proof.Sets
import Refine.GlazeKeygen.Proof.Lib
/-! # The tables, and the short calls of a class -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
namespace Cl

theorem clone_vec {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : Vec T) : alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem clone_pair (a : Std.Array U64 2#usize) : core.array.CloneArray.clone core.clone.CloneU64 a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
  exact e
theorem clone_list (l : glaze.list.List) : glaze.list.List.Insts.CoreCloneClone.clone l = ok l := by
  simp only [glaze.list.List.Insts.CoreCloneClone.clone, clone_vec core.clone.CloneU8 fun _ => rfl, clone_vec core.clone.CloneU32 fun _ => rfl,
    bind_tc_ok]
theorem hx_absorb {x l M} (h : Hx x l M) (s : Slice U8) : mldsa.keccak.Xof.absorb x s ⦃ y => Hx y l (M ++ bytes s.val) ⦄ :=
  spec_mono (Mldsa.absorb_spec x s h.2) fun _ e => ⟨h.1, by rwa [List.append_assoc] at e⟩
theorem format_l (f : glaze.params.Format) : glaze.params.Format.l f ⦃ r => r.val = (Mldsa.par (Glaze.setOf f)).l ⦄ := by
  cases f <;> simp [glaze.params.Format.l, glaze.params.Format.set, mldsa.params.Set.params, Glaze.setOf] <;> rfl
theorem format_k (f : glaze.params.Format) : glaze.params.Format.k f ⦃ r => r.val = (Mldsa.par (Glaze.setOf f)).k ⦄ := by
  cases f <;> simp [glaze.params.Format.k, glaze.params.Format.set, mldsa.params.Set.params, Glaze.setOf] <;> rfl
theorem nats_at {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := Pingo.nats_get l i h
theorem take_snoc {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos l i h]

variable [pingo.Keys]
theorem unit_eq : class.UNIT = ok 65536#u64 := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (show class.UNIT ⦃ r => r.val = 65536 ⦄ by
    unfold class.UNIT; step as ⟨x, hx⟩; rw [hx]; simp [U64.size, U64.numBits])
  rw [e]; congr 1; scalar_tac
theorem weights_some (t n s : Usize) (h : weights (t.val, n.val, s.val) ≠ []) :
    tables.weights t n s ⦃ o => ∃ v, o = some v ∧ ints v.val = weights (t.val, n.val, s.val) ⦄ := by
  unfold tables.weights
  generalize t.val = a at h ⊢; generalize n.val = b at h ⊢; generalize s.val = c at h ⊢
  unfold weights at h
  split at h
  all_goals first
    | exact absurd rfl h
    | (rename_i e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
       simp only [lift, bind_tc_ok, spec_ok]; exact ⟨_, rfl, by decide +kernel⟩)
theorem variances_some (t n : Usize) (h : alphas (t.val, n.val) ≠ []) :
    tables.variances t n ⦃ o => ∃ v, o = some v ∧ nats v.val = alphas (t.val, n.val) ⦄ := by
  unfold tables.variances
  generalize t.val = a at h ⊢; generalize n.val = b at h ⊢
  unfold alphas at h
  split at h
  all_goals first
    | exact absurd rfl h
    | (rename_i e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
       simp only [lift, bind_tc_ok, spec_ok]; exact ⟨_, rfl, by decide +kernel⟩)
theorem variances_none (t n : Usize) (h : t.val = n.val) : tables.variances t n = ok none := by
  unfold tables.variances
  rw [← h]
  split <;> first | rfl | (rename_i e; rw [e]; rfl)

section
variable {x c} (h : IsClass x c)
include h
theorem _root_.Refine.GlazeKeygen.IsClass.first : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice glaze.params.Row) x.rows 0#usize = ok c.first := by
  have e := h.facts.first.1
  have r := h.rows.1
  obtain ⟨y, ys, ey⟩ : ∃ y ys, c.rows = y :: ys := by cases hc : c.rows <;> simp_all
  rw [ey] at e r
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice glaze.params.Row) x.rows 0#usize ⦃ z => z = y.1 ⦄ by
    have : 0 < x.rows.val.length := by rw [r]; simp
    step as ⟨z, hz⟩; simp [hz, r])
  rw [ez, hz]; simpa using e
theorem _root_.Refine.GlazeKeygen.IsClass.listedFirst : IsListed c.first := by
  have e := h.facts.first.1
  obtain ⟨y, ys, ey⟩ : ∃ y ys, c.rows = y :: ys := by cases hc : c.rows <;> simp_all
  have := (h.facts.rows y (by simp [ey])).1
  rw [ey] at e
  rwa [show y.1 = c.first by simpa using e] at this
theorem _root_.Refine.GlazeKeygen.IsClass.n_eq : x.n = ok c.first.n := by simp only [class.Class.n, h.first, bind_tc_ok]
theorem _root_.Refine.GlazeKeygen.IsClass.n : x.n ⦃ r => r.val = c.N ⦄ := by rw [h.n_eq]; exact (spec_ok _).2 rfl
theorem _root_.Refine.GlazeKeygen.IsClass.levels_length : x.levels.val.length = c.m := by simpa using congrArg List.length h.levels
theorem _root_.Refine.GlazeKeygen.IsClass.m : x.m ⦃ r => r.val = c.m ⦄ := (spec_ok _).2 (by simpa using h.levels_length)
theorem _root_.Refine.GlazeKeygen.IsClass.parts : x.parts ⦃ r => r.1.val = c.par.l ∧ r.2.val = c.par.k ⦄ := by
  simp only [class.Class.parts, h.first, bind_tc_ok]
  step with format_l as ⟨a, ha⟩
  step with format_k as ⟨b, hb⟩
  exact ⟨ha, hb⟩
theorem _root_.Refine.GlazeKeygen.IsClass.polys : x.polys ⦃ r => r.val = c.polys ⦄ := by
  obtain ⟨⟨a, b⟩, e, ha, hb⟩ := spec_imp_exists h.parts
  have := h.facts.sizes.2.2.2.2.2.2
  dsimp only at ha hb
  have := usize_big
  have : a.val + b.val ≤ Usize.max := by omega
  simp only [class.Class.polys, e, bind_tc_ok, uncurry_apply_pair]
  step as ⟨y, hy⟩
  rw [hy, ha, hb, Class.polys]
theorem _root_.Refine.GlazeKeygen.IsClass.scale : x.scale ⦃ r => r.val = c.D ⦄ := by
  simp only [class.Class.scale, h.first, bind_tc_ok]
  exact spec_mono (Glaze.numbered.2.2.2 _ h.listedFirst) fun d e => e.1
omit h in
theorem class_clone (x : class.Class) : class.Class.Insts.CoreCloneClone.clone x = ok x := by
  have o : core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray 2#usize core.clone.CloneU64) x.centre = ok x.centre := by
    cases x.centre <;> simp [core.option.Option.Insts.CoreCloneClone.clone, clone_pair]
  simp only [class.Class.Insts.CoreCloneClone.clone, clone_list, o, clone_vec core.clone.CloneUsize fun _ => rfl,
    clone_vec glaze_keygen.glaze.params.Row.Insts.CoreCloneClone fun _ => rfl,
    clone_vec (core.clone.CloneArray 2#usize core.clone.CloneU64) clone_pair, bind_tc_ok]
theorem _root_.Refine.GlazeKeygen.IsClass.clone : class.Class.Insts.CoreCloneClone.clone x = ok x := class_clone x
theorem _root_.Refine.GlazeKeygen.IsClass.names : nats x.list.rows.val = c.numbers ∧ nats x.list.sets.val = c.sets :=
  ⟨(classOf_eq h.listed).1.symm, (classOf_eq h.listed).2.symm⟩
theorem _root_.Refine.GlazeKeygen.IsClass.shape (v : Std.Array U64 2#usize) (a b : ℕ) (hv : nats v.val = [a, b]) (hf : Gauss.Fits (a, 2 ^ 16) (b, 2 ^ 16) c.par.l c.par.k) :
    x.shape v ⦃ s => Gauss.IsShape s (a, 2 ^ 16) (b, 2 ^ 16) c.par.l c.par.k ⦄ := by
  obtain ⟨⟨l, k⟩, e, hl, hk⟩ := spec_imp_exists h.parts
  obtain ⟨w0, w1, ew⟩ := List.length_eq_two.1 (show v.val.length = 2 by simp)
  obtain ⟨rfl, rfl⟩ : w0.val = a ∧ w1.val = b := by simpa [ew, nats] using hv
  dsimp only at hl hk
  simp only [class.Class.shape, e, unit_eq, bind_tc_ok, uncurry_apply_pair]
  step as ⟨p, hp⟩
  step as ⟨r, hr⟩
  rw [← hl, ← hk] at hf ⊢
  obtain rfl : p = w0 := by simpa [ew] using hp
  obtain rfl : r = w1 := by simpa [ew] using hr
  exact Gauss.new_spec (p, 65536#u64) (r, 65536#u64) l k hf
omit h [pingo.Keys] in
theorem _root_.Refine.GlazeKeygen.Facts.weighted (f : Facts c) {s : ℕ} (hs : s ∈ c.sizes) : GlazeKeygen.weights (c.T, c.N, s) ≠ [] := by
  intro e
  have := f.tables.2 s hs
  have m : 2 ≤ c.m := by have := f.sizes; unfold Class.m; omega
  rw [e, List.length_nil, eq_comm, Finset.sum_eq_zero_iff] at this
  have := this 1 (by simp; omega)
  omega
theorem _root_.Refine.GlazeKeygen.IsClass.weights (size : Usize) (hs : size.val ∈ c.sizes) : x.weights size ⦃ v => ints v.val = GlazeKeygen.weights (c.T, c.N, size.val) ⦄ := by
  obtain ⟨_, e, v, rfl, hv⟩ := spec_imp_exists (weights_some c.first.t c.first.n size (h.facts.weighted hs))
  simp only [class.Class.weights, h.first, h.n_eq, e, bind_tc_ok]
  exact (spec_ok _).2 hv
theorem _root_.Refine.GlazeKeygen.IsClass.size_at (i : Usize) (hi : i.val < x.sizes.val.length) : x.sizes.index_usize i ⦃ s =>
    s.val = c.sizes[i.val]! ∧ s.val ∈ c.sizes ⦄ := by
  step as ⟨s, hs⟩
  have e : s.val = c.sizes[i.val]! := by rw [← h.rows.2, nats_at _ _ hi, hs]
  exact ⟨e, by rw [← h.rows.2, hs]; exact List.mem_map_of_mem (List.getElem_mem hi)⟩
theorem _root_.Refine.GlazeKeygen.IsClass.sizes_length : x.sizes.val.length = c.sizes.length := by simpa using congrArg List.length h.rows.2
theorem _root_.Refine.GlazeKeygen.IsClass.own_sets (i : Usize) (hi : i.val < c.N) : x.own_sets i ⦃ r => nats r.val = c.mine i.val ⦄ := by
  have hN := h.facts.sizes.2.2.1
  simp only [class.Class.own_sets, glaze.list.List.impl.sets, bind_tc_ok, class.Class.own_sets_loop, Class.mine, ← h.names.2]
  rw [← deref_val x.list.sets]
  generalize alloc.vec.Vec.deref x.list.sets = s
  refine index_loop _ (fun k (v : Vec U32) => nats v.val = ((nats s.val).take k).filter (·.testBit i.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro j it it' v hj e q
    have hj : j.val < s.val.length := by simpa using hj
    have l : v.val.length ≤ j.val := by
      rw [← nats_length, q]; exact (List.length_filter_le ..).trans (by simp)
    simp only [class.Class.own_sets_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    have b : (y &&& 1#u32 = 1#u32) ↔ w.val.testBit i.val := by
      rw [UScalar.eq_equiv, UScalar.val_and, hy, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
        Nat.shiftRight_eq_div_pow, decide_eq_true_iff]
    rw [take_snoc _ _ (by simpa using hj), nats_at _ _ hj, ← hw, List.filter_append, ← q]
    split
    · rename_i t
      step as ⟨w', hw'⟩
      step as ⟨o, ho⟩
      exact ⟨_, rfl, by simp [ho, nats, hw', ← hw, b.1 t]⟩
    · rename_i t
      exact (spec_ok _).2 ⟨_, rfl, by simp [mt b.2 t]⟩
  · intro it it' v e q
    simp only [class.Class.own_sets_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩
omit h [pingo.Keys] in
theorem choose_small {n k : ℕ} (hn : n ≤ 24) : n.choose k ≤ 2 ^ 24 := (Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right (by norm_num) hn)
theorem _root_.Refine.GlazeKeygen.IsClass.own_count : x.own_count ⦃ r => r.val = (c.sizes.map fun s => (c.N - 1).choose (s - 1)).sum ⦄ := by
  have f := h.facts
  have s1 := f.sizes
  have l9 := f.listed.2.2.1
  have ls := h.sizes_length
  have hn : class.Class.n ⟨x.list, x.rows, x.sizes, x.levels, x.centre⟩ = ok c.first.n := h.n_eq
  have N : c.first.n.val = c.N := rfl
  have big := usize_big
  unfold class.Class.own_count class.Class.own_count_loop
  refine index_loop _ (fun k (n : Usize) => n.val = ((c.sizes.take k).map fun s => (c.N - 1).choose (s - 1)).sum ∧ n.val ≤ k * 2 ^ 24) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' n hj e ⟨q, b⟩
    have hj : j.val < x.sizes.val.length := by simpa using hj
    simp only [class.Class.own_count_loop.body, e, hn, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step with h.size_at j hj as ⟨s, hs, ms⟩
    have := f.listed.2.2.2.1 _ ms
    step as ⟨u, hu⟩
    step with choose_spec a u (by omega) (by omega) as ⟨y, hy⟩
    have : y.val ≤ 2 ^ 24 := hy ▸ choose_small (by omega)
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [take_snoc _ _ (by omega), List.map_append, List.sum_append, ← q, hz, hy, ha, hu, hs, N]; simp
  · rintro it it' n e ⟨q, -⟩
    simp only [class.Class.own_count_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ls])] at q⟩
end
end Cl
end Refine.GlazeKeygen
