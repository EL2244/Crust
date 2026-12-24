import Refine.SeedEngine.Proof.CheckShort.Base
/-! # The fold of groups of residues modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Short
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

/-- The first k places hold weights and groups whose lanes give the terms X and the lanes Y. -/
def Gathered (X Y : ℕ → ℕ → P26) (k : ℕ) (t : Array fp.P 8#usize × Array fp.P 8#usize × Array fp.P 8#usize) : Prop :=
  ∀ m < k, RedS (t.1.val[m]!).val ∧ RedS (t.2.1.val[m]!).val ∧ RedS (t.2.2.val[m]!).val ∧ ∀ a < 26,
    inP (resS (t.2.1.val[m]!).val[a]!) * genP ^ a * elP t.1.val[m]! = X m a ∧ inP (resS (t.2.2.val[m]!).val[a]!) = Y m a

theorem lane_spec {X Y : ℕ → ℕ → P26} {w left right} (here : Usize) (h8 : here.val ≤ 8) (h : Gathered X Y here.val (w, left, right))
    (first : Slice fp.P) (l8 : first.val.length = 8) (hf : RedPs first.val) (a : Usize) (ha : a.val < 26) (p q : fp.Sum)
    (hp : IsSumP p 0 0) (hq : IsSumP q 0 0) :
    fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0 ⟨0#usize, here⟩ first w left right a p q ⦃ p' q' =>
      IsSumP p' (8 * 2 ^ 20) (∑ m ∈ range here.val, X m a.val) ∧
      IsSumP q' (8 * 2 ^ 20) (∑ m ∈ range here.val, (elsP first.val).getD m 0 * Y m a.val) ⦄ := by
  unfold fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0
  refine index_loop _ (fun k (t : fp.Sum × fp.Sum) => IsSumP t.1 (k * 2 ^ 20) (∑ m ∈ range k, X m a.val) ∧
    IsSumP t.2 (k * 2 ^ 20) (∑ m ∈ range k, (elsP first.val).getD m 0 * Y m a.val)) _ _ _ _ (by simp)
    ⟨by simpa using hp, by simpa using hq⟩ ?_ ?_
  · rintro m it it' ⟨p, q⟩ hm e ⟨hp, hq⟩
    obtain ⟨r1, r2, r3, hx⟩ := h _ hm
    obtain ⟨hx, hy⟩ := hx _ ha
    dsimp only at hp hq r1 r2 r3 hx hy
    have m8 : m.val < (8#usize).val := by show _ < 8; omega
    simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec left m m8) fun p1 e1 => spec_bind (at_spec p1 a ha) fun i ei => spec_bind (at_spec w m m8) fun p2 e2 => ?_
    subst e1 ei e2
    refine spec_bind (fp.Sum.add_shifted_spec p _ a _ hp (redS_get r2 _) ha r1 (by omega)) fun p3 h3 => ?_
    refine spec_bind (at_spec right m m8) fun p4 e4 => spec_bind (at_spec p4 a ha) fun i1 e1 =>
      spec_bind (slice_at_spec first m (by omega)) fun p5 e5 => ?_
    subst e4 e1 e5
    refine spec_bind (fp.Sum.add_shifted_spec q _ 0#usize _ hq (redS_get r3 _) (by simp) (redPs_get hf (by omega)) (by omega)) fun q1 h1 =>
      (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [sum_range_succ, Nat.succ_mul, ← hx]; exact h3
    · rw [sum_range_succ, Nat.succ_mul, ← hy, elsP_getD _ (by omega), mul_comm (elP _)]
      simpa using h1
  · rintro it it' ⟨p, q⟩ e ⟨hp, hq⟩
    simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp.mono (by omega), hq.mono (by omega)⟩

theorem take_spec {X Y : ℕ → ℕ → P26} {w left right} (here : Usize) (h8 : here.val ≤ 8) (h : Gathered X Y here.val (w, left, right))
    (first : Slice fp.P) (l8 : first.val.length = 8) (hf : RedPs first.val) (x y : alloc.vec.Vec fp.P) {xs ys} (hx : Are fine elP x.val xs)
    (hy : Are fine elP y.val ys) (lx : x.val.length + 26 ≤ Usize.max) (ly : y.val.length + 26 ≤ Usize.max) :
    fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1 ⟨0#usize, fp.DEGREE⟩ first x y w left right here ⦃ x' y' =>
      Are fine elP x'.val (xs ++ (List.range 26).map fun a => ∑ m ∈ range here.val, X m a) ∧
      Are fine elP y'.val (ys ++ (List.range 26).map fun a => ∑ m ∈ range here.val, (elsP first.val).getD m 0 * Y m a) ⦄ := by
  unfold fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1
  have d := degP
  refine index_loop _ (fun k (t : alloc.vec.Vec fp.P × alloc.vec.Vec fp.P) =>
    Are fine elP t.1.val (xs ++ (List.range k).map fun a => ∑ m ∈ range here.val, X m a) ∧
    Are fine elP t.2.val (ys ++ (List.range k).map fun a => ∑ m ∈ range here.val, (elsP first.val).getD m 0 * Y m a))
    _ _ _ _ (by simp) ⟨by simpa using hx, by simpa using hy⟩ ?_ ?_
  · rintro a it it' ⟨u, v⟩ ha e ⟨h1, h2⟩
    have ha : a.val < 26 := d ▸ ha
    have l1 : u.val.length = x.val.length + a.val := by rw [hx.length]; simpa using h1.length
    have l2 : v.val.length = y.val.length + a.val := by rw [hy.length]; simpa using h2.length
    simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1.body, e, bind_tc_ok]
    refine spec_bind fp.Sum.default_spec fun p hp => spec_bind fp.Sum.default_spec fun r hr =>
      spec_bind (lane_spec here h8 h first l8 hf a ha p r hp hr) ?_
    rintro ⟨p1, r1⟩ ⟨hp1, hr1⟩
    refine spec_bind (fp.Sum.reduce_spec p1 hp1) fun f hf => spec_bind (alloc.vec.Vec.push_spec u f (by omega)) fun u1 eu => ?_
    refine spec_bind (fp.Sum.reduce_spec r1 hr1) fun f' hf' => spec_bind (alloc.vec.Vec.push_spec v f' (by omega)) fun v1 ev => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [eu, List.range_succ, List.map_append, ← List.append_assoc]
      exact h1.push hf
    · rw [ev, List.range_succ, List.map_append, ← List.append_assoc]
      exact h2.push hf'
  · rintro it it' ⟨u, v⟩ e h
    simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1.body, e, bind_tc_ok]
    rw [d] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

section
variable (W : Words64) {s : store.Store} {x : ℕ → List Fs} {g : check.Groups fp.P} (h : GroupsP s g x) (first : Slice fp.P)
  (h8 : first.val.length = 8) (hf : RedPs first.val)
include W h h8 hf
theorem gather_spec (i here : Usize) (hh : here.val ≤ 8) (hi : ∀ m < here.val, m * g.size.val + i.val < g.entries.val.length)
    (w left right : Array fp.P 8#usize) :
    fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0 ⟨0#usize, here⟩ s g.entries g.weights g.size first w left right i ⦃
      Gathered (fun m a => (elsP first.val).getD m 0 * (leftsP g x).getD (26 * (m * g.size.val + i.val) + a) 0)
        (fun m a => (rightsP g x).getD (26 * (m * g.size.val + i.val) + a) 0) here.val ⦄ := by
  unfold fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0
  refine index_loop _ (Gathered (fun m a => (elsP first.val).getD m 0 * (leftsP g x).getD (26 * (m * g.size.val + i.val) + a) 0)
    (fun m a => (rightsP g x).getD (26 * (m * g.size.val + i.val) + a) 0)) _ _ _ _ (by simp) (by simp [Gathered]) ?_ ?_
  · rintro m it it' ⟨w, l, r⟩ hm e hc
    have hn := hi _ hm
    have := g.entries.property
    have m8 : m.val < (8#usize).val := by show _ < 8; omega
    simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2] at e3
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ i3 (by show _ < g.entries.val.length; omega)) fun y ey => ?_
    have ey : y = g.entries.val[m.val * g.size.val + i.val] := by simp only [ey, e3]
    have my : y ∈ g.entries.val := ey ▸ List.getElem_mem hn
    refine spec_bind (left_spec W h my) fun u hu => spec_bind (right_spec W h my) fun v hv => ?_
    refine spec_bind (Array.update_spec l m u (by simpa using m8)) fun l1 el => spec_bind (Array.update_spec r m v (by simpa using m8)) fun r1 er => ?_
    refine spec_bind (slice_is (self_are hf) m (by omega)) fun f1 h1 => ?_
    refine spec_bind (vec_is (self_are h.weights) y.weight (h.entries y my).1) fun f2 h2 => ?_
    refine spec_bind (fp.P.times_spec f1 f2 h1.1 h2.1) fun f3 h3 => ?_
    refine spec_bind (Array.update_spec w m f3 (by simpa using m8)) fun w2 ew => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    subst el er ew
    dsimp only
    by_cases c : m.val = k
    · subst c
      rw [set_same _ _ _ m8, set_same _ _ _ m8, set_same _ _ _ m8]
      refine ⟨h3.1, hu.1, hv.1, fun a ha => ?_⟩
      rw [leftsP_getD _ _ ha, rightsP_getD _ _ ha, dif_pos hn, dif_pos hn, ← ey, hu.2 a ha, hv.2 a ha, h3.2, h1.2, h2.2]
      exact ⟨by ring, rfl⟩
    · rw [set_other _ _ _ c, set_other _ _ _ c, set_other _ _ _ c]
      exact hc k (by omega)
  · rintro it it' ⟨w, l, r⟩ e h
    simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem foldP (P : Plan) (next : Slice fp.P) (u v : alloc.vec.Vec fp.P) (hu : u.val = []) (hv : v.val = []) :
    fp.P.Insts.Seed_engineCheckBig.fold P s g first next u v ⦃ u' v' =>
      Are fine elP u'.val (blend (elsP first.val) (26 * g.size.val) (leftsP g x)) ∧
      Are fine elP v'.val (blend (elsP first.val) (26 * g.size.val) (rightsP g x)) ⦄ := by
  have := umax W
  obtain ⟨hsz, hn, -⟩ := h.size
  rw [cap_eq] at hn
  have k1 := upto_le g.entries.val.length (b := 8) (by omega)
  have k2 := le_mul_upto g.entries.val.length (b := 8) (by omega)
  rw [← hsz] at k1 k2
  unfold fp.P.Insts.Seed_engineCheckBig.fold
  refine spec_bind (Pₘ := fun r => Are fine elP r.1.val (blend (elsP first.val) (26 * g.size.val) (leftsP g x)) ∧
    Are fine elP r.2.1.val (blend (elsP first.val) (26 * g.size.val) (rightsP g x))) ?_ ?_
  · unfold fp.P.Insts.Seed_engineCheckBig.fold_loop0
    refine index_loop _ (fun k (t : alloc.vec.Vec fp.P × alloc.vec.Vec fp.P × Array fp.P 8#usize × Array fp.P 8#usize × Array fp.P 8#usize) =>
      Are fine elP t.1.val ((List.range (26 * k)).map fun j => ∑ m ∈ range 8,
        (elsP first.val).getD m 0 * (leftsP g x).getD (m * (26 * g.size.val) + j) 0) ∧
      Are fine elP t.2.1.val ((List.range (26 * k)).map fun j => ∑ m ∈ range 8,
        (elsP first.val).getD m 0 * (rightsP g x).getD (m * (26 * g.size.val) + j) 0)) _ _ _ _ (by simp)
      ⟨by simpa [hu] using are_nil, by simpa [hv] using are_nil⟩ ?_ ?_
    · rintro i it it' ⟨a, b, w, l, r⟩ hi e ⟨ha, hb⟩
      dsimp only at ha hb
      simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0.body, e, bind_tc_ok]
      have le : g.entries.len.val = g.entries.val.length := by simp
      step as ⟨i3, e3⟩
      refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by omega)) fun here eh => ?_
      have hh : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length := fun m => by
        rw [eh, e3, le]; exact (Products.lt_here (by omega)).trans (by omega)
      have e8 : here.val ≤ 8 := by have := (hh 8).not.2 (by omega); omega
      refine spec_bind (gather_spec W h first h8 hf i here e8 (fun m hm => (hh m).1 hm) w l r) ?_
      rintro ⟨w', l', r'⟩ hcol
      have la : a.val.length = 26 * i.val := by simpa using ha.length
      have lb : b.val.length = 26 * i.val := by simpa using hb.length
      refine spec_bind (take_spec here e8 hcol first h8 hf a b ha hb (by omega) (by omega)) ?_
      rintro ⟨a', b'⟩ ⟨ha', hb'⟩
      have idx : ∀ m j, m * (26 * g.size.val) + (26 * i.val + j) = 26 * (m * g.size.val + i.val) + j := fun m j => by ring
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      · convert ha' using 2
        refine List.map_congr_left fun j hj => Eq.symm ?_
        simp only [Function.comp_def, idx]
        exact sum_subset (range_subset_range.2 e8) fun m _ hm => by
          rw [leftsP_getD _ _ (List.mem_range.1 hj), dif_neg ((hh m).not.1 (by simpa using hm)), mul_zero]
      · convert hb' using 2
        refine List.map_congr_left fun j hj => Eq.symm ?_
        simp only [Function.comp_def, idx]
        exact sum_subset (range_subset_range.2 e8) fun m _ hm => by
          rw [rightsP_getD _ _ (List.mem_range.1 hj), dif_neg ((hh m).not.1 (by simpa using hm)), mul_zero]
    · rintro it it' ⟨a, b, w, l, r⟩ e ⟨ha, hb⟩
      simp only [fp.P.Insts.Seed_engineCheckBig.fold_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [blend, elsP, List.length_map, h8]
      exact ⟨ha, hb⟩
  · rintro ⟨a, b, l, r⟩ h
    obtain ⟨_, e1⟩ := wipe_ok _ blank_P l
    obtain ⟨_, e2⟩ := wipe_ok _ blank_P r
    exact spec_bind (Pₘ := fun _ => True) (e1 ▸ (spec_ok _).2 trivial) fun _ _ =>
      spec_bind (Pₘ := fun _ => True) (e2 ▸ (spec_ok _).2 trivial) fun _ _ => (spec_ok _).2 h
end

end Refine.SeedEngine.Batch.Check.Proof.Short
