import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Link
import Refine.Glaze.Proof.Start.Base
/-! # The draws and commitments of Pool1 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Start
namespace Start
theorem map_range_succ {α : Type} (f : ℕ → α) (n : ℕ) : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
  rw [List.range_succ, List.map_append]; rfl

theorem fix_loop_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {d f} (hd : Gives d f 0) (n : Usize) (hn : n.val < 2 ^ 30)
    (v : Vec latent.Fixed) (hv : v.val = []) :
    Runs (session.Pool.new_loop0 ⟨0#usize, n⟩ d v) (draws (O.fix f) n.val 0)
      fun r y => Gives r.1 f y.2 ∧ r.2.val.map fixedOf = y.1 ∧ ∀ x ∈ y.1, ρ.fixed x := by
  have hmax := S.words.max
  unfold session.Pool.new_loop0
  refine Runs.draws_loop _ _ (fun xs j s => Gives s.1 f j ∧ s.2.val.map fixedOf = xs ∧ ∀ x ∈ xs, ρ.fixed x) _ n _ 0
    ⟨hd, by simp [hv], nofun⟩ ?_ ?_
  · rintro k it it' ⟨d1, w⟩ xs j hk e hl ⟨h1, h2, h3⟩
    dsimp only at h1 h2 ⊢
    simp only [session.Pool.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have hw : w.val.length = k.val := by rw [← hl, ← h2]; simp
    rw [← Option.map_id' (x := O.fix f j)]
    refine Runs.map (S.computes.fix d1 f j h1) ?_
    rintro ⟨x, d2⟩ ⟨y, m⟩ hy ⟨rfl, hd2⟩
    simp only [uncurry_apply_pair]
    step as ⟨w2, ew⟩
    refine ⟨_, rfl, hd2, by simp [ew, h2], fun z hz => ?_⟩
    rcases List.mem_append.1 hz with c | c
    · exact h3 z c
    · rw [List.mem_singleton.1 c]; exact S.shaped.fix f j _ hy
  · rintro it it' ⟨d1, w⟩ xs j e - h
    simp only [session.Pool.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem half_spec (K : session.Key) (hk : (keyOf K).Ok) (a) : session.commit_blocks_loop0 ⟨0#usize, 128#usize⟩ K a ⦃ K' r =>
    K' = K ∧ ints r.val = (keyOf K).kappa.toList.take 128 ⦄ := by
  unfold session.commit_blocks_loop0
  refine index_loop _ (fun k (x : Std.Array I32 128#usize) => ∀ j < k, (x.val[j]!).val = (K.tested.kappa.val[j]!).val) _ _ _ _
    (by simp) nofun ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < 128 := hi
    simp only [session.commit_blocks_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    step as ⟨y, ey⟩
    have hu : |u.val| < 2 ^ 31 := by
      refine hk.2 _ (Vector.mem_iff_getElem.2 ⟨i.val, by omega, ?_⟩)
      simp [keyOf, ip, eu, show i.val < 256 by omega]
    have hw : w.val = u.val := by
      rw [ew, IScalar.cast_val_eq]; rw [abs_lt] at hu
      exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [ey]
    by_cases c : j = i.val
    · subst c; simp [hw, eu, hi, show i.val < 256 by omega]
    · rw [← h j (by omega)]; simp_lists
  · intro it it' x e h
    simp only [session.commit_blocks_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, rfl, List.ext_getElem (by simp) fun j h1 h2 => ?_⟩
    have hj : j < 128 := by simpa using h1
    have := h j hj
    simp only [ints, List.getElem_map, List.getElem_take, keyOf, ip, Vector.getElem_toList, Vector.getElem_ofFn]
    rw [← this, getElem!_pos x.val j (by simpa using hj)]

theorem call_run {α : Type} (x : Option (Option α)) (e : Abort) : (Run.call x e).run = x.map (orElse · e) := rfl

theorem map_bind {α β γ : Type} (x : Option α) (h : α → β) (k : β → Option γ) : (x.map h >>= k) = x >>= fun y => k (h y) := by
  cases x <;> rfl

theorem commit_blocks_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (id) (n : Usize) (hn : n.val < 2 ^ 16) {d f i} (hd : Gives d f i)
    (v : Vec Seed) (hv : v.val = []) :
    Runs (session.commit_blocks g K id n d v) ((List.range n.val).mapM fun b => Run.call (O.blockCommit (context (bytes id.val) (keyOf K).id b)
        ((List.range n.val).map fun b => read f (i + 32 * b) 32)[b]! ((keyOf K).kappa.toList.take 128)) .nobody).run
      fun r y => match y with
        | .ok ds => ∃ w, r.1 = some w ∧ strs w.val = ds ∧ w.length = n.val ∧ Gives r.2.1 f (i + 32 * n.val) ∧
            strs r.2.2.val = (List.range n.val).map fun b => read f (i + 32 * b) 32
        | .error e => r.1 = none ∧ e = .nobody := by
  have hmax := S.words.max
  unfold session.commit_blocks
  refine Runs.step (spec_mono (half_spec K S.key _) ?_)
  rintro ⟨_, kh⟩ ⟨rfl, ek⟩
  simp only [uncurry_apply_pair]
  rw [← Option.map_id' (x := ExceptT.run _)]
  refine Runs.map (Q := fun r y => match y with
    | .ok ds => r.2.2.2 = true ∧ strs r.2.2.1.val = ds ∧ ds.length = n.val ∧ Gives r.1 f (i + 32 * n.val) ∧
        strs r.2.1.val = (List.range n.val).map fun b => read f (i + 32 * b) 32
    | .error e => r.2.2.2 = false ∧ e = .nobody) ?_ ?_
  · unfold session.commit_blocks_loop1
    refine mapM_loop _ _ (fun xs s => s.2.2.2 = true ∧ strs s.2.2.1.val = xs ∧ Gives s.1 f (i + 32 * xs.length) ∧
      strs s.2.1.val = (List.range xs.length).map fun b => read f (i + 32 * b) 32) (fun e s => s.2.2.2 = false ∧ e = .nobody) _ n _
      ⟨rfl, rfl, hd, by simp [hv, strs]⟩ ?_ ?_ ?_
    · rintro k it it' ⟨d1, sd, dg, fit⟩ xs hk e hl ⟨rfl, h2, h3, h4⟩
      dsimp only at h2 h3 h4 ⊢
      simp only [session.commit_blocks_loop1.body, e, bind_tc_ok, uncurry_apply_pair, if_true]
      have l1 : dg.val.length = k.val := by rw [← hl, ← h2]; simp [strs]
      have l2 : sd.val.length = k.val := by simpa [strs, hl] using congrArg List.length h4
      refine Runs.step (spec_mono (key_spec d1 h3) ?_)
      rintro ⟨s, d2⟩ ⟨es, hd2⟩
      simp only [uncurry_apply_pair]
      refine Runs.step ?_
      step as ⟨c, ec, lc⟩
      have := S.computes.blockCommit c.deref s kh (by simpa using lc)
      rw [deref_val, show bytes c.val = _ from ec, ek, es, hl] at this
      rw [call_run, show ((List.range n.val).map fun b => read f (i + 32 * b) 32)[k.val]! = read f (i + 32 * k.val) 32 by simp [hk]]
      refine Runs.map this ?_
      rintro (x | x) (_ | y) - hm <;> simp only [made] at hm
      · step as ⟨dg2, ed⟩
        step as ⟨sd2, esd⟩
        refine ⟨_, rfl, rfl, by simp [ed, strs, ← h2, hm], by simpa [Nat.mul_add, Nat.add_assoc] using hd2, ?_⟩
        rw [List.length_append, List.length_singleton, map_range_succ, ← h4, ← es]
        simp [esd, strs]
      · simp only [bind_tc_ok, uncurry_apply_pair]
        step as ⟨sd2, esd⟩
        exact ⟨_, rfl, rfl, rfl⟩
    · rintro k it it' ⟨d1, sd, dg, fit⟩ _ e ⟨rfl, rfl⟩
      simp only [session.commit_blocks_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      simp
    · rintro it it' ⟨d1, sd, dg, fit⟩ (x | xs) e h <;>
        simp only [session.commit_blocks_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      · exact ⟨_, rfl, h⟩
      · obtain ⟨h0, h1, h2, h3, h4⟩ := h
        exact ⟨_, rfl, h1, h2, h0, h0 ▸ h3, h0 ▸ h4⟩
  · rintro ⟨d1, sd, dg, fit⟩ (x | xs) - h
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · obtain ⟨rfl, h2, h3, h4, h5⟩ := h
      simp only [uncurry_apply_pair, if_true, spec_ok]
      exact ⟨_, rfl, h2, by simpa [← h2, strs] using h3, h4, h5⟩

theorem commit_leaf_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (c : Slice U8) (hc : c.length = 36) (place : Usize) (seed pre)
    (hp : BeforeOk pre) {d f i} (hd : Gives d f i) :
    Runs (session.commit_leaf g c place seed pre d) (do
        let values ← Run.call (O.leaf (bytes c.val) (bytes seed.val) (before pre)) .nobody
        pure (O.leafDigest (bytes c.val) place.val values (read f i (setting g).salt)) : Run Bytes).run
      fun r y => match y with
        | .ok x => ∃ w, r.1 = some w ∧ text w.1 = read f i (setting g).salt ∧ bytes w.2.val = x ∧ Gives r.2 f (i + (setting g).salt)
        | .error e => r.1 = none ∧ e = .nobody := by
  have hs : g.proof.salt_bytes.val < 2 ^ 10 := S.group.lengths.2
  unfold session.commit_leaf
  rw [ExceptT.run_bind, call_run, map_bind]
  refine Runs.bind (S.computes.leaf c seed pre hc hp) ?_
  rintro (x | x) (_ | y) hy hm <;> simp only [made] at hm
  · refine Runs.some ?_
    have hl := S.shaped.leaf _ _ _ y (by rw [Option.mem_def.1 hy]; rfl)
    step as ⟨salt, es, ls⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨d1, s1, l1, e3, hd1⟩
    have ls' : salt.slice.length = g.proof.salt_bytes.val := ls
    step with S.computes.leafDigest c _ x.deref (alloc.vec.Vec.deref ⟨s1⟩) hc (by simpa using hm.1) (by simpa [hl] using hm.length)
      (by simp only [Slice.length, deref_val, vec_mk_val] at l1 ls' ⊢; omega) as ⟨lf, el⟩
    step with clear_fp x
    rw [ls'] at e3 hd1
    refine ⟨_, rfl, e3, ?_, hd1⟩
    simp only [el, deref_val, hm.2, usize_cast_u64]
    rw [vec_mk_val, e3]; rfl
  · exact Runs.ok ⟨rfl, rfl⟩
end Start

end Refine.Glaze
