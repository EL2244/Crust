import Refine.Pingo.Proof.LateSteps.Stands
/-! # The draws and the leaf of a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open Refine.Pingo.Bound (Kind Wait Free State)
open Refine.Pingo.Signer (sizes)
open _root_.Pingo.Relation (Entry)
/-- The sizes of the 274 entries of a leaf. -/
abbrev early : List ℕ := (listOf Entry.size (size ·)).take 274
theorem all_length : (listOf Entry.size (size ·)).length = 327 := by simp [listOf, order_length]
theorem early_length : early.length = 274 := by simp [early, all_length]
theorem early_take : early.take 258 = sizes.take 258 := by
  rw [early, List.take_take, listOf, List.append_assoc, List.take_left' (by simp [order_length])]; rfl
theorem all_small : ∀ k ∈ listOf Entry.size (size ·), k ≤ 63 := by
  intro k hk
  simp only [listOf, List.mem_append, List.mem_ofFn] at hk
  rcases hk with (h | ⟨l, rfl⟩) | h
  exacts [sizes_small _ (List.mem_of_mem_take h), by unfold size; split_ifs <;> omega, sizes_small _ (List.mem_of_mem_drop h)]
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem early_known_is (nm : Slice U8) (h : nm.length ≤ 95) : session.bound.early_known key nm true ⦃ KnownIs K "pingo/early" (bytes nm.val) early 0 ⦄ := by
  unfold session.bound.early_known names.bound.sizes
  simp only [if_true, bind_assoc, lift, bind_tc_ok]
  step with sizes_spec as ⟨a, ha⟩
  step as ⟨v, hv⟩
  step with leaf_spec as ⟨n, hn⟩
  have lv : v.val.length = 327 := by simpa [hv, all_length] using congrArg List.length ha
  step as ⟨s, h1, h2⟩
  have e : nats s.val = early := by rw [h1, early, ← ha, hn, show v.val = a.val from hv.trans (to_slice_val _)]; simp [nats, List.slice, List.map_take]
  have := known_is c (l := "pingo/early") (t := session.EARLY) (by unfold session.EARLY; exact named' _ (by simp)) nm s 0#usize h
    (fun k hk => all_small _ (List.mem_of_mem_take (by rw [← early, ← e]; exact List.mem_map_of_mem hk))) (by scalar_tac) (by simp)
  rwa [e] at this

theorem fix_runs (pid : Digest) (b : Usize) (n : Usize) (hn : n.val = K.size) :
    Runs (session.bound.fix key pid b n true) (fixes K O (bytes pid.val) b.val) fun r y => r.1.val = y.map (·.1) ∧
      r.2.1.val.val.map (ints ·.val) = y.map (·.2.1) ∧ r.2.2.val.val.map (bytes ·.val) = y.map (·.2.2) ∧ y.length = K.size ∧
      ∀ z ∈ y, FixedIn z.1 ∧ InShells z.2.1 ∧ z.2.1.length = 16 ∧ ∃ f i j, O.fix f i = some (z.1, j) := by
  unfold session.bound.fix session.bound.fix_loop fixes
  simp only [lift, bind_tc_ok, if_true, zeroize.Zeroizing.new]
  refine Runs.step (spec_mono (Bound.draws_spec c pid b 4#u8 _ (by simp [Std.Array.empty])) fun d hd => ?_)
  rw [show bytes (Std.Array.empty U8).to_slice.val = [] by simp [Std.Array.empty], show byte 4#u8 = 4 from rfl] at hd
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ n ?_) fun v1 ⟨_, l1⟩ => ?_)
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI128 (Array.repeat 16#usize 0#i128) fun _ _ => rfl)
    exact e
  rw [← hn, ← bind_pure (loop _ _)]
  refine Runs.map (Q := fun r y => r.1.val = y.1.map (·.1) ∧ r.2.1.val.val.map (ints ·.val) = y.1.map (·.2.1) ∧
    r.2.2.val.val.map (bytes ·.val) = y.1.map (·.2.2) ∧ y.1.length = n.val ∧
    ∀ z ∈ y.1, FixedIn z.1 ∧ InShells z.2.1 ∧ z.2.1.length = 16 ∧ ∃ f i j, O.fix f i = some (z.1, j)) ?_ fun a y _ h => (spec_ok _).2 h
  refine Runs.draws_loop _ _ (fun xs j (x : glaze.draw.Draw × alloc.vec.Vec latent.Fixed × zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize)) ×
      zeroize.Zeroizing (alloc.vec.Vec (Std.Array I128 16#usize))) =>
    Gives x.1 (K.draws (bytes pid.val) b.val 4 []) j ∧ x.2.1.val = xs.map (·.1) ∧ x.2.2.1.val.val.map (bytes ·.val) = xs.map (·.2.2) ∧
    x.2.2.2.val.val.length = n.val ∧ (x.2.2.2.val.val.take xs.length).map (ints ·.val) = xs.map (·.2.1) ∧
    ∀ z ∈ xs, FixedIn z.1 ∧ InShells z.2.1 ∧ z.2.1.length = 16 ∧ ∃ f i j, O.fix f i = some (z.1, j)) _ n _ 0 ⟨hd, rfl, rfl, l1, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r1, v, w, rd⟩ xs j hk e hl ⟨h1, h2, h3, h5, h6, h4⟩
    dsimp only at h1 h2 h3 h5 h6
    have l1 : v.val.length = k.val := by rw [h2]; simpa using hl
    have l2 : w.val.val.length = k.val := by simpa [hl] using congrArg List.length h3
    simp only [session.bound.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair, if_true, bind_assoc, Option.bind_eq_bind,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine Runs.bind (c.meets.fix r1 _ j h1) ?_
    rintro ⟨f, r2⟩ ⟨f', j'⟩ hf ⟨rfl, g1, g2⟩
    simp only [uncurry_apply_pair]
    refine Runs.step ?_; step as ⟨v1, hv⟩
    refine Runs.step ?_; step as ⟨z0, _, hb⟩
    obtain ⟨a0, back⟩ := z0
    replace hb : back = _ := hb
    simp only [uncurry_apply_pair]
    rw [bind_assoc]
    refine Runs.bind (radii_runs a0 g1) ?_
    rintro ⟨r3, a1⟩ ⟨ρ, j2⟩ - ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    refine Runs.some ?_
    simp only [uncurry_apply_pair, bind_tc_ok]
    step with Glaze.key_spec r3 q1 as ⟨a, r4, ha, g3⟩
    step as ⟨w1, hw⟩
    refine ⟨_, rfl, g3, by simp [hv, h2], by simp [hw, h3, ha], by simp [hb, h5], ?_, fun z hz => ?_⟩
    · simp only [hb, alloc.vec.Vec.set_val_eq, List.length_append, List.length_singleton, hl, List.map_append, List.map_singleton]
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self, List.map_append, ← hl, h6, ← q2]; rfl
    · rcases List.mem_append.1 hz with m | m
      exacts [h4 z m, List.mem_singleton.1 m ▸ ⟨g2, q3, by simp [← q2, ints], _, _, _, hf⟩]
  · rintro it it' ⟨r1, v, w, rd⟩ xs j e hl ⟨h1, h2, h3, h5, h6, h4⟩
    simp only [session.bound.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    dsimp only at h5 h6
    exact ⟨_, rfl, h2, by rwa [List.take_of_length_le (by omega)] at h6, h3, hl, h4⟩

theorem leaf_runs (x : latent.Fixed) (hx : FixedIn x) (pid : Bytes) (b : ℕ) (m) (hm : KnownIs K "pingo/early" (input pid [b, K.party K.j]) early 0 m)
    (ρ : List ℤ) (hρ : InShells ρ) (a : Std.Array I64 16#usize) (ha : ints a.val = List.ofFn (rounded ρ)) :
    session.bound.late.masked_leaf x a m ⦃ v => ints v.val.val = leaf K pid b x ρ ⦄ := by
  unfold session.bound.late.masked_leaf session.bound.late.masked_leaf_loop leaf
  step with masked_leaf_on c x hx pid b m _ early_take hm as ⟨z, hz⟩
  have S := SHELLS_val
  have R : relation.late.RADII.val = 258 := by simp [relation.late.RADII, params.LEAF]
  have big := @usize_big
  have lm : m.ints.val.length = 274 := by
    have := congrArg List.length hm.1
    rwa [ints_length, List.length_map, List.length_range, early_length] at this
  have zl : z.val.val.length = 258 := by simpa [order_length] using congrArg List.length hz
  rw [← hz]
  set y := List.ofFn fun l : Fin 16 => rounded ρ l - centre l + value (without K.j (radiusPieces K pid b K.j l)) with hy
  refine index_loop _ (fun k (v : zeroize.Zeroizing (alloc.vec.Vec I128)) => ints v.val.val = ints z.val.val ++ y.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    rw [S] at hi
    have vl : v.val.val.length = 258 + i.val := by simpa [hy, zl, hi.le] using congrArg List.length hv
    have h1 := List.getElem_of_eq hm.1 (i := 258 + i.val) (by rw [ints_length]; omega)
    simp only [ints, List.getElem_map, List.getElem_range] at h1
    have sm := abs_lt.1 (h1 ▸ mask_small c _ _ _ (fun k h => all_small k (List.mem_of_mem_take h)) (258 + i.val) (by rw [early_length]; omega))
    have h2 := List.getElem_of_eq ha (i := i.val) (by simpa using hi)
    simp only [ints, List.getElem_map, List.getElem_ofFn] at h2
    have ce : ∀ l < 16, 0 ≤ centre l ∧ centre l < 2 ^ 20 := by decide
    have := ce _ hi
    simp only [session.bound.late.masked_leaf_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
    step as ⟨p, hp⟩
    step as ⟨i2, h2'⟩
    step with centre_spec i2 (by omega) as ⟨q, hq⟩
    rw [listOf_at, if_neg (by omega), if_pos (by omega), show i2.val - 258 = i.val by omega] at hq
    have ep : (IScalar.cast .I128 p).val = p.val := by simp
    have := p.hBounds
    step as ⟨w, hw⟩
    step as ⟨i5, h5⟩
    step as ⟨t, ht⟩
    have et : t = m.ints.val[258 + i.val] := by rw [ht]; congr 1; omega
    step as ⟨u, hu⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [hy] using hi), ← List.append_assoc, ← hv, hv1]
    simp only [ints, List.map_append, List.map_singleton, hy, List.getElem_ofFn, hu, hw, ep, hq, et, h1]
    rw [hp, h2]; rfl
  · intro it it' v e hv
    simp only [session.bound.late.masked_leaf_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [S, List.take_of_length_le (by simp [hy])] at hv⟩

end Late
end Refine.Pingo
