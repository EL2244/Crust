import Refine.Glaze.Proof.Start.Loops
import Refine.Glaze.Proof.Tree
/-! # The pool that Pool1 makes -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Start
namespace Start
theorem leaf_loop_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (id) (coins : Vec session.Coin) (hc : ∀ c ∈ coins.val, CoinWords c)
    (blocks : ℕ) (hb : blocks < 2 ^ 16) (hn : coins.length = blocks * g.per_block.val) (n : Usize) (en : n.val = coins.length)
    (fx : Vec latent.Fixed) (hfl : fx.length = coins.length) (hf : ∀ x ∈ fx.val.map fixedOf, ρ.fixed x)
    (sd : zeroize.Zeroizing (Vec Seed)) (hs : sd.val.length = blocks) {d f i} (hd : Gives d f i)
    (lv : Vec (Std.Array U8 64#usize)) (hl : lv.length = blocks) (st : zeroize.Zeroizing (Vec (Vec U8))) (hst : st.val.val = []) :
    Runs (session.Pool.new_loop1 ⟨0#usize, n⟩ g K.id K.tested id coins d fx sd lv st true)
      ((List.range n.val).mapM fun k => (do
        let values ← Run.call (O.leaf (context (bytes id.val) (keyOf K).id (k / (setting g).perBlock))
          (strs sd.val.val)[k / (setting g).perBlock]! ((keyOf K).before (fx.val.map fixedOf)[k]! (coins.val.map coinOf)[k]!)) .nobody
        pure (O.leafDigest (context (bytes id.val) (keyOf K).id (k / (setting g).perBlock)) (k % (setting g).perBlock) values
          ((List.range n.val).map fun k => read f (i + (setting g).salt * k) (setting g).salt)[k]!) : Run Bytes)).run
      fun r y => match y with
        | .ok ls => r.2.2.2 = true ∧ strs r.2.1.val = strs lv.val ++ ls ∧ ls.length = n.val ∧ Gives r.1 f (i + (setting g).salt * n.val) ∧
            owned r.2.2.1.val.val = (List.range n.val).map fun k => read f (i + (setting g).salt * k) (setting g).salt
        | .error e => r.2.2.2 = false ∧ e = .nobody := by
  have hmax := S.words.max
  have hpb : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have hcap : blocks * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul hb.le hpb
  unfold session.Pool.new_loop1
  refine mapM_loop _ _ (fun xs s => s.2.2.2 = true ∧ strs s.2.1.val = strs lv.val ++ xs ∧ Gives s.1 f (i + (setting g).salt * xs.length) ∧
    owned s.2.2.1.val.val = (List.range xs.length).map fun k => read f (i + (setting g).salt * k) (setting g).salt)
    (fun e s => s.2.2.2 = false ∧ e = .nobody) _ n _ ⟨rfl, by simp, hd, by simp [hst, owned]⟩ ?_ ?_ ?_
  · rintro k it it' ⟨d1, l1, s1, fit⟩ xs hk e hxs ⟨rfl, h2, h3, h4⟩
    dsimp only at h2 h3 h4 ⊢
    simp only [session.Pool.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, if_true]
    have hk' : k.val < blocks * g.per_block.val := by omega
    have hp0 : 0 < g.per_block.val := Nat.pos_of_ne_zero fun z => by rw [z] at hk'; omega
    have n1 : l1.val.length = blocks + k.val := by simpa [strs, hxs, ← hl] using congrArg List.length h2
    have n2 : s1.val.val.length = k.val := by simpa [owned, hxs] using congrArg List.length h4
    refine Runs.step ?_
    step as ⟨b, eb⟩
    have hbb : b.val < blocks := by rw [eb]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
    refine Runs.step ?_
    step as ⟨x, ex⟩
    refine Runs.step ?_
    step as ⟨c, ec⟩
    have hx := S.shaped.fixed _ (hf (fixedOf x) (List.mem_map_of_mem (ex ▸ List.getElem_mem _)))
    refine Runs.step (spec_mono (pre_of_spec x K c (hc c (ec ▸ List.getElem_mem _)) S.key hx) ?_)
    rintro pre ⟨p1, p2⟩
    refine Runs.step ?_
    step as ⟨ctx, ectx, lctx⟩
    refine Runs.step ?_
    step as ⟨pl, epl⟩
    refine Runs.step ?_
    step as ⟨v, ev⟩
    subst ev
    refine Runs.step ?_
    step as ⟨a, ea⟩
    have := commit_leaf_runs S ctx.deref (by simpa using lctx) pl a pre p1 h3
    rw [deref_val, show bytes ctx.val = _ from ectx, p2, hxs, epl, eb] at this
    rw [show ((List.range n.val).map fun k => read f (i + (setting g).salt * k) (setting g).salt)[k.val]! =
        read f (i + (setting g).salt * k.val) (setting g).salt by simp [hk],
      show (fx.val.map fixedOf)[k.val]! = fixedOf x by simp [ex, show k.val < fx.val.length by scalar_tac],
      show (coins.val.map coinOf)[k.val]! = coinOf c by simp [ec, show k.val < coins.val.length by scalar_tac],
      show (strs sd.val.val)[k.val / (setting g).perBlock]! = bytes a.val by
        rw [ea, ← strs_at]; congr 1; exact eb.symm,
      ← Option.map_id' (x := ExceptT.run _)]
    refine Runs.map this ?_
    rintro ⟨o, d2⟩ (y | y) - hm
    · obtain ⟨rfl, rfl⟩ := hm
      simp only [uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, trivial⟩
    · obtain ⟨⟨salt, leaf⟩, rfl, m1, m2, m3⟩ := hm
      simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      step as ⟨l2, el⟩
      step as ⟨s2, es⟩
      refine ⟨_, rfl, rfl, by simp [el, strs, ← m2] at h2 ⊢; simp [h2], by simpa [hxs, Nat.mul_add, Nat.add_assoc] using m3, ?_⟩
      rw [List.length_append, List.length_singleton, map_range_succ, ← h4, hxs, ← m1]
      simp [es, owned, text]
  · rintro k it it' ⟨d1, l1, s1, fit⟩ _ e ⟨rfl, rfl⟩
    simp only [session.Pool.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    simp
  · rintro it it' ⟨d1, l1, s1, fit⟩ (x | xs) e h <;>
      simp only [session.Pool.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    · exact ⟨_, rfl, h⟩
    · obtain ⟨h0, h1, h2, h3, h4⟩ := h
      exact ⟨_, rfl, h1, h2, h0, h0 ▸ h3, h0 ▸ h4⟩

theorem fresh_loop (hw : Words64) (n : Usize) (hn : n.val < 2 ^ 16) (v : Vec session.Block) (hv : v.val = []) :
    session.Pool.new_loop2 ⟨0#usize, n⟩ v ⦃ r => r.val = .replicate n.val .Fresh ⦄ := by
  have hmax := hw.max
  unfold session.Pool.new_loop2
  refine index_loop _ (fun k (x : Vec session.Block) => x.val = .replicate k .Fresh) _ _ _ _ (by simp) hv ?_ ?_
  · intro i it it' x hi e h
    simp only [session.Pool.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    have : x.val.length = i.val := by simp [h]
    step as ⟨y, ey⟩
    exact ⟨_, rfl, by rw [ey, h, List.replicate_succ']⟩
  · intro it it' x e h
    simp only [session.Pool.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem digests_clone (v : Vec (Std.Array U8 64#usize)) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize core.clone.CloneU8) v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice)
    (clone := (core.clone.CloneArray 64#usize core.clone.CloneU8).clone) fun x _ => array_clone x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem run_lift {α β : Type} (x : Option α) (f : α → Run β) : ((liftM x : Run α) >>= f).run = x >>= fun y => (f y).run := by
  cases x <;> rfl

theorem pool_new_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (id) (set : Vec Usize) (place blocks : Usize) (coins : Vec session.Coin)
    (seed) (hb : blocks.val < 2 ^ 16) (hn : coins.length = blocks.val * g.per_block.val) (hc : ∀ c ∈ coins.val, CoinWords c) :
    Runs (session.Pool.new g K id set place blocks coins seed) (Pool.make O (setting g) (keyOf K) (bytes id.val) (nats set.val)
        place.val blocks.val (coins.val.map coinOf) (bytes seed.val)).run
      (Res fun p P => poolOf p = P ∧ PoolWords p ∧ ∃ d, Shape (treeOf p.tree) d) := by
  have hw := S.words
  have hmax := hw.max
  have hpb : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have hcap : blocks.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul hb.le hpb
  have hcl : (coins.val.map coinOf).length = coins.len.val := by simp
  unfold session.Pool.new Pool.make
  simp only [lift, bind_tc_ok, run_lift, hcl]
  refine Runs.step (spec_mono (draw_new_spec (named "glaze/pool" (by simp)) _ (by simp)) fun d hd => ?_)
  have ef (x y : Seed) : parts (Std.Array.make 3#usize [x.to_slice, y.to_slice,
      (core.num.U16.to_le_bytes (UScalar.cast .U16 K.id)).to_slice]).to_slice.val =
      [bytes x.val, bytes y.val, two (keyOf K).id] := by simp [parts, two_cast, keyOf]
  have eg (x y : Seed) : parts (Std.Array.make 3#usize [x.to_slice,
      (core.num.U16.to_le_bytes (UScalar.cast .U16 K.id)).to_slice, y.to_slice]).to_slice.val =
      [bytes x.val, two (keyOf K).id, bytes y.val] := by simp [parts, two_cast, keyOf]
  rw [ef, ← S.computes.H] at hd
  generalize stream O.H "glaze/pool" _ = f at hd ⊢
  refine Runs.bind (fix_loop_runs S hd coins.len (by simp; scalar_tac) _ rfl) ?_
  rintro ⟨d1, fx⟩ ⟨_, i⟩ hy ⟨hd1, rfl, hf⟩
  have hfl : fx.length = coins.length := by simpa using draws_length hy
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok,
    ExceptT.run_bind]
  refine Runs.bind (commit_blocks_runs S id blocks hb hd1 _ rfl) ?_
  rintro ⟨o, d2, sd⟩ (e | ds) - h
  · obtain ⟨rfl, rfl⟩ := h
    exact Runs.ok rfl
  obtain ⟨dg, rfl, rfl, ldg, hd2, esd⟩ := h
  dsimp only at hd2 esd ldg
  simp only [uncurry_apply_pair]
  rw [digests_clone, bind_tc_ok]
  rw [← esd]
  refine Runs.bind (leaf_loop_runs S id coins hc blocks.val hb hn coins.len (by simp) fx hfl hf ⟨sd⟩
    (by simpa [strs] using congrArg List.length esd) hd2 _ ldg ⟨_⟩ rfl) ?_
  rintro ⟨d3, l3, st, fit⟩ (e | ls) - h
  · obtain ⟨rfl, rfl⟩ := h
    exact Runs.ok rfl
  obtain ⟨rfl, el, ll, hd3, est⟩ := h
  dsimp only at el ll hd3 est
  simp only [uncurry_apply_pair, if_true]
  change Runs _ (some (Except.ok _)) _
  refine Runs.some ?_
  have : l3.deref.length < 2 ^ 40 := by
    have := congrArg List.length el
    simp [strs, ll] at this
    simp only [Slice.length, deref_val]; scalar_tac
  step as ⟨t, et⟩
  rw [deref_val, el] at et
  step as ⟨ts, d4, ets, hd4⟩
  refine spec_bind (digest_spec (named "glaze/toss-commit" (by simp)) _ (by simp)) fun a ea => ?_
  step as ⟨tc, etc⟩
  step as ⟨cs, d5, ecs, _⟩
  refine spec_bind (digest_spec (named "glaze/check-toss-commit" (by simp)) _ (by simp)) fun a1 ea1 => ?_
  step as ⟨cc, ecc⟩
  refine spec_bind (fresh_loop hw blocks hb _ rfl) fun state es => ?_
  rw [spec_ok]
  rw [eg] at ea ea1
  subst etc ecc
  refine ⟨?_, ⟨hc, trivial, nofun, by simp [es, BlockWords]⟩, _, et ▸ levels_shape _ _⟩
  simp only [poolOf, es, est, ea, ea1, ets, ecs, S.computes.H, show t.levels.val.map (fun l => strs l.val) = _ from et]
  simp [blockOf, linkOf, strs]
end Start

end Refine.Glaze
