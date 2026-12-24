import Refine.GlazeLasting.Proof.Desk.Loops
import Refine.GlazeLasting.Proof.Use.Group
/-! # Sums, the window and the call -/
noncomputable section
namespace Refine.GlazeLasting.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open GlazeJoined GlazeJoined.Coord

/-- The words s hold the sums of the lists v at n places. -/
def Summed (s : List Fp) (n : ℕ) (v : List (List F)) : Prop := Holds s ((List.range n).map fun i => (v.map (·[i]!)).sum)
theorem Summed.length {s n v} (h : Summed s n v) : s.length = n := by simpa using congrArg List.length h.2
theorem zeros_spec (n : Usize) : alloc.vec.from_elem Fp.Insts.CoreCloneClone Fp.ZERO n ⦃ s => Summed s.val n.val [] ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun s ⟨e, _⟩ => ?_
  rw [e]
  exact ⟨fun w m => (List.eq_of_mem_replicate m) ▸ Glaze.zero_canon, List.ext_getElem (by simp) fun i _ _ => by simp [Glaze.zero_fp]⟩
theorem add_values_spec (w64 : Words64) (s : Slice Fp) (hs : Words s.val) (b : Slice U8) (hb : b.length < 2 ^ 32) :
    coordinator.add_values s b ⦃ o r => Words r.val ∧ r.val.length = s.val.length ∧ (o = true ↔ (unpackF s.val.length (bytes b.val)).isSome) ∧
      ∀ y ∈ unpackF s.val.length (bytes b.val), ∀ v, Summed s.val s.val.length v → Summed r.val s.val.length (v ++ [y]) ⦄ := by
  unfold coordinator.add_values
  step with get_fps_spec w64 b hb s.len as ⟨o, h1, h2⟩
  rw [show s.len.val = s.val.length by simp] at h1 h2
  rw [← h1]
  cases o with
  | none => exact (spec_ok _).2 ⟨hs, rfl, by simp, by simp⟩
  | some u =>
    obtain ⟨u1, u2⟩ := h2 u rfl
    have u2 : u.val.length = s.val.length := u2
    dsimp only
    refine spec_bind (Pₘ := fun r : Slice Fp => Words r.val ∧ r.val.length = s.val.length ∧
      ∀ i < s.val.length, fp r.val[i]! = fp s.val[i]! + fp u.val[i]!) ?_ fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ⟨r1, r2, by simp, ?_⟩
    · unfold coordinator.add_values_loop
      refine index_loop _ (fun j (r : Slice Fp) => Words r.val ∧ r.val.length = s.val.length ∧
        ∀ i < s.val.length, fp r.val[i]! = fp s.val[i]! + if i < j then fp u.val[i]! else 0) _ _ _ _ (by simp) ⟨hs, rfl, by simp⟩ ?_ ?_
      · intro j it it' r hj e ⟨k1, k2, k3⟩
        have hj : j.val < s.val.length := by simpa using hj
        simp only [coordinator.add_values_loop.body, e, bind_tc_ok]
        step as ⟨f, back, ef, eb⟩; step as ⟨f1, e1⟩
        have c0 : Canon f := k1 _ (ef ▸ List.getElem_mem _)
        have c1 : Canon f1 := u1 _ (e1 ▸ List.getElem_mem _)
        step as ⟨f2, c2, e2⟩
        refine ⟨_, rfl, fun w m => ?_, by rw [eb]; simpa using k2, fun i hi => ?_⟩
        · rw [eb] at m
          rcases List.mem_or_eq_of_mem_set (by simpa using m) with m | rfl
          exacts [k1 w m, c2]
        · rw [eb, Slice.set_val_eq, Glaze.list_set_get _ _ _ _ (by omega)]
          split <;> rename_i c
          · rw [e2, ef, e1, c, ← getElem!_pos r.val j.val (by omega), ← getElem!_pos u.val j.val (by omega), k3 _ hj]; simp
          · rw [k3 i hi]; congr 1; exact if_congr (by omega) rfl rfl
      · intro it it' r e ⟨k1, k2, k3⟩
        simp only [coordinator.add_values_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, k1, k2, fun i hi => by rw [k3 i hi, if_pos (by simpa using hi)]⟩
    · rintro _ ⟨⟩ v hv
      refine ⟨r1, List.ext_getElem (by simp [r2]) fun i i1 i2 => ?_⟩
      have hi : i < s.val.length := by simpa using i2
      have := List.getElem_of_eq hv.2 (i := i) (by simpa using hi)
      simp only [List.getElem_map, List.getElem_range, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this ⊢
      rw [← this, ← getElem!_pos r.val i (by omega), r3 i hi, getElem!_pos s.val i hi, Base.map_at _ _ _ (by omega), getElem!_pos u.val i (by omega)]
theorem totals_spec (w64 : Words64) (x : Replies) (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) (n : Usize) {v} (hv : (owned x.val).mapM (unpackF n.val) = some v) :
    coordinator.totals x n ⦃ s => Summed s.val n.val v ⦄ := by
  unfold coordinator.totals
  step with zeros_spec n as ⟨s0, h0⟩
  unfold coordinator.totals_loop
  refine index_loop _ (fun j (s : Vec Fp) => Words s.val ∧ s.val.length = n.val ∧ ∀ u ∈ ((owned x.val).take j).mapM (unpackF n.val), Summed s.val n.val u)
    _ _ _ _ (by simp) ⟨h0.1, h0.length, by rintro _ ⟨⟩; exact h0⟩ ?_ ?_
  · intro j it it' s hj e ⟨k1, k2, k3⟩
    have hj : j.val < x.val.length := by simpa using hj
    simp only [coordinator.totals_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨y, ey⟩
    step with add_values_spec w64 _ k1 y.deref (by simpa using hx y (ey ▸ List.getElem_mem hj)) as ⟨o, r, r1, r2, r3, r4⟩
    refine ⟨_, rfl, r1, r2.trans k2, fun u hu => ?_⟩
    rw [owned_take _ hj, mapM_snoc, ← ey] at hu
    obtain ⟨u0, a, b⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨z, c, rfl⟩ := Option.map_eq_some_iff.1 b
    erw [k2, deref_val] at r4
    exact r4 z c u0 (k3 u0 a)
  · intro it it' s e ⟨_, _, k3⟩
    simp only [coordinator.totals_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k3 v (by rwa [List.take_of_length_le (by simp [owned])])⟩
theorem fp_bytes_spec (n : Usize) (hn : n.val ≤ 2 ^ 20) : glaze_lasting.glaze_proof.pack.fp_bytes n ⦃ r => r.val = (44 * n.val + 7) / 8 ⦄ := by
  have := usize_big
  unfold glaze_lasting.glaze_proof.pack.fp_bytes
  step as ⟨i, hi⟩
  have hi : i.val = 44 := by rw [hi]; simp [glaze_proof.field.BITS]
  step as ⟨j, hj⟩
  step as ⟨r, hr⟩
  rw [hr, hj, hi]; simp; omega
theorem summed_spec (w64 : Words64) (x : Replies) (a n : Usize) (ha : 22 ≤ a.val ∧ a.val ≤ 70) (hn : n.val ≤ 2 ^ 20)
    (hx : ∀ y ∈ owned x.val, a.val + (44 * n.val + 7) / 8 ≤ y.length) : coordinator.summed x a n ⦃ r => Option.Rel (fun s v => Summed s.val n.val v) r (do
      guard (∀ y ∈ owned x.val, (unpackF 4 (y.take 22)).isSome)
      (owned x.val).mapM fun y => unpackF n.val ((y.drop a.val).take ((44 * n.val + 7) / 8))) ⦄ := by
  have l := link_val; have := usize_big
  generalize hf : (fun y : Bytes => unpackF n.val ((y.drop a.val).take ((44 * n.val + 7) / 8))) = f
  unfold coordinator.summed
  step with zeros_spec n as ⟨s0, h0⟩
  refine spec_bind (Pₘ := fun s : Vec Fp × Bool => (s.2 = true ↔ (∀ y ∈ owned x.val, (unpackF 4 (y.take 22)).isSome) ∧ ((owned x.val).mapM f).isSome) ∧
    ∀ u ∈ (owned x.val).mapM f, Summed s.1.val n.val u) ?_ ?_
  · unfold coordinator.summed_loop
    refine index_loop _ (fun j (s : Vec Fp × Bool) => Words s.1.val ∧ s.1.val.length = n.val ∧
      (s.2 = true ↔ (∀ y ∈ (owned x.val).take j, (unpackF 4 (y.take 22)).isSome) ∧ (((owned x.val).take j).mapM f).isSome) ∧
      ∀ u ∈ ((owned x.val).take j).mapM f, Summed s.1.val n.val u) _ _ _ _ (by simp) ⟨h0.1, h0.length, by simp, by rintro _ ⟨⟩; exact h0⟩ ?_ ?_
    · rintro j it it' ⟨s, o⟩ hj e ⟨k1, k2, k0, k3⟩
      have hj : j.val < x.val.length := by simpa using hj
      dsimp only at k0 k1 k2 k3
      simp only [coordinator.summed_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      step as ⟨y, ey⟩
      have : a.val + (44 * n.val + 7) / 8 ≤ y.val.length := by simpa using hx _ (List.mem_map_of_mem (ey ▸ List.getElem_mem hj))
      step as ⟨p, p1, p2⟩
      step with get_fps_spec w64 p (by scalar_tac) 4#usize as ⟨o1, g1, g2⟩
      step as ⟨y1, ey1⟩
      obtain rfl : y1 = y := ey1.trans ey.symm
      step with fp_bytes_spec n hn as ⟨i, hi⟩
      step as ⟨i1, e1⟩; step as ⟨q, q1, q2⟩
      step with add_values_spec w64 _ k1 q (by scalar_tac) as ⟨b, r, r1, r2, r3, r4⟩
      have eq : unpackF n.val (bytes q.val) = f (text y1) := by rw [← hf, q1, e1, hi]; simp [List.slice, text, bytes_take, bytes_drop]
      have ep : o1.isSome = (unpackF 4 ((text y1).take 22)).isSome := by
        rw [show (text y1).take 22 = bytes p.val by rw [p1, l]; simp [List.slice, text, bytes_take]]
        simpa using congrArg Option.isSome g1
      erw [k2, eq] at r3 r4
      refine ⟨_, rfl, r1, r2.trans k2, ?_, fun u hu => ?_⟩
      · rw [owned_take _ hj, mapM_snoc, ← ey, List.forall_mem_append, List.forall_mem_singleton, ← ep]
        simp only [Bool.and_eq_true, k0, r3, core.option.Option.is_some]
        cases ((owned x.val).take j.val).mapM f <;> cases f (text y1) <;> simp
      · rw [owned_take _ hj, mapM_snoc, ← ey] at hu
        obtain ⟨u0, a, b⟩ := Option.bind_eq_some_iff.1 hu
        obtain ⟨z, c, rfl⟩ := Option.map_eq_some_iff.1 b
        exact r4 z c u0 (k3 u0 a)
    · rintro it it' ⟨s, o⟩ e ⟨_, _, k0, k3⟩
      simp only [coordinator.summed_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [owned])] at k0 k3
      exact (spec_ok _).2 ⟨_, rfl, k0, k3⟩
  rintro ⟨s, o⟩ ⟨k0, k3⟩
  dsimp only at k0 k3
  show WP.spec (if _ then _ else _) _
  split <;> rename_i c
  · obtain ⟨c1, c2⟩ := k0.1 c
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 c2
    rw [spec_ok, guard, if_pos c1, hu]
    exact .some (k3 u hu)
  · rw [spec_ok, guard]
    split <;> rename_i c1
    · rw [Option.not_isSome_iff_eq_none.1 fun c2 => c (k0.2 ⟨c1, c2⟩)]; exact .none
    · exact .none

theorem window_spec [glaze_joined.Ext] {g A Φ} (h : Built g A Φ) (w64 : Words64) (p : Slice (Option U64)) (s last : Slice Fp) (a : Usize) (ha : a.val < 2 ^ 60)
    (hl : s.val.length ≤ p.val.length ∧ s.val.length < 2 ^ 60) (hs : Words s.val) (hw : Words last.val) :
    coordinator.in_window g p s last a ⦃ r => nats r.val = (List.range s.val.length).filter fun k => p.val[k]!.isSome ∧ a.val + k < last.val.length ∧
      InWindow (setting g A Φ) [fp s.val[k]!, fp last.val[a.val + k]!] ⦄ := by
  have big := w64.max
  unfold coordinator.in_window coordinator.in_window_loop
  refine index_loop _ (fun j (v : Vec Usize) => v.val.length ≤ j ∧ nats v.val = (List.range j).filter fun k => p.val[k]!.isSome ∧ a.val + k < last.val.length ∧
      InWindow (setting g A Φ) [fp s.val[k]!, fp last.val[a.val + k]!]) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro k it it' v hk e ⟨h0, h1⟩
    have hk : k.val < s.val.length := by simpa using hk
    simp only [coordinator.in_window_loop.body, e, bind_tc_ok, lift]
    step as ⟨o, eo⟩
    rw [List.range_succ, List.filter_append, ← h1, List.filter_singleton, getElem!_pos p.val _ (by omega), ← eo]
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by simp⟩
    | some y =>
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      step as ⟨i, ei⟩
      split <;> rename_i c
      swap
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [show ¬ a.val + k.val < last.val.length by scalar_tac]⟩
      have c : a.val + k.val < last.val.length := by scalar_tac
      step as ⟨f, ef⟩; step as ⟨i2, e2⟩; step as ⟨f1, e1⟩
      step with Built.in_window h (Array.make 2#usize [f, f1]).to_slice (by
        intro w m
        rcases (by simpa using m : w = f ∨ w = f1) with rfl | rfl
        exacts [hs _ (ef ▸ List.getElem_mem _), hw _ (e1 ▸ List.getElem_mem _)]) as ⟨b, hb⟩
      have hb : b = true ↔ InWindow (setting g A Φ) [fp s.val[k.val]!, fp last.val[a.val + k.val]!] := by
        rw [hb, getElem!_pos s.val _ hk, getElem!_pos last.val _ c, ← ef]; simp [e1, e2]
      split <;> rename_i d
      · step as ⟨w, ew⟩
        exact ⟨_, rfl, by rw [ew]; simp; omega, by rw [ew, decide_eq_true (And.intro c (hb.1 d))]; simp [nats]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [decide_eq_false fun z => d (hb.2 z.2)]; simp⟩
  · intro it it' v e hv
    simp only [coordinator.in_window_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv.2⟩
theorem least_spec (p : Slice (Option U64)) (x : Slice Usize) (f : ℕ → ℕ) (hx : ∀ k ∈ x.val, ∃ h : k.val < p.val.length, ∃ y ∈ p.val[k.val], f k.val = y.val) :
    coordinator.first_least p x ⦃ r => r.map (·.val) = (nats x.val).argmin f ⦄ := by
  unfold coordinator.first_least coordinator.first_least_loop
  refine index_loop _ (fun j (s : Option Usize × U64) => s.1.map (·.val) = (nats (x.val.take j)).argmin f ∧ ∀ k ∈ s.1, s.2.val = f k.val) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨best, least⟩ hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    dsimp only at h1 h2
    simp only [coordinator.first_least_loop.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    obtain ⟨b, y, s, ef⟩ := hx k (ek ▸ List.getElem_mem hi)
    step as ⟨o, eo⟩
    obtain rfl : o = some y := eo.trans s
    have nx : nats (x.val.take (i.val + 1)) = nats (x.val.take i.val) ++ [k.val] := by rw [List.take_succ_eq_append_getElem hi, nats_append, ← ek]; rfl
    rw [nx, List.argmin_concat, ← h1]
    cases best with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨k', ek'⟩
      exact ⟨_, rfl, by simp [ek', ek], by rintro _ ⟨⟩; rw [ek', ← ek, ef]⟩
    | some c =>
      have := h2 c rfl
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, Option.map_some]
      split
      · step as ⟨k', ek'⟩
        exact ⟨_, rfl, by rw [if_pos (by scalar_tac), ek', ← ek]; rfl, by rintro _ ⟨⟩; rw [ek', ← ek, ef]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac)]; rfl, h2⟩
  · rintro it it' ⟨best, least⟩ e hv
    simp only [coordinator.first_least_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv.1⟩

end Refine.GlazeLasting.Desk
