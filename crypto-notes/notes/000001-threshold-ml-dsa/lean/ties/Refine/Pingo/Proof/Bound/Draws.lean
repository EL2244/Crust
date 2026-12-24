import Refine.Pingo.Proof.Bound.Stands
/-! # The draws of a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c
theorem draws_spec (pid : Digest) (b : Usize) (step : U8) (view : Slice U8) (hv : view.length ≤ 96) :
    session.bound.draws key pid b step view ⦃ d => Gives d (K.draws (bytes pid.val) b.val (byte step) (bytes view.val)) 0 ⦄ := by
  unfold session.bound.draws
  step with c.pairs_spec K.j _ c.isKey.set.2 as ⟨own, h1⟩
  step with c.set_spec K.j _ c.isKey.set.2 as ⟨party, h2⟩
  simp only [lift, bind_tc_ok]
  step as ⟨a, h3⟩
  step as ⟨a1, h4⟩
  have n := named' "pingo/draw" (by simp)
  refine spec_mono (Glaze.draw_new_spec ⟨n.1, n.2.1, n.2.2.trans (by norm_num)⟩ _ (by simp; scalar_tac)) fun d hd => ?_
  simpa [parts, h1, h2, h3, h4, Signer.draws] using hd
theorem fix_runs (pid : Digest) (b : Usize) (n : Usize) (hn : n.val = K.size) :
    Runs (session.bound.fix key pid b n false) (K.fixes O (bytes pid.val) b.val []) fun r y =>
      r.1.val = y.map (·.1) ∧ r.2.2.val.val.map (bytes ·.val) = y.map (·.2) ∧ y.length = K.size ∧ ∀ z ∈ y, FixedIn z.1 := by
  unfold session.bound.fix session.bound.fix_loop Signer.fixes
  simp only [lift, bind_tc_ok, Bool.false_eq_true, if_false, zeroize.Zeroizing.new]
  refine Runs.step (spec_mono (draws_spec c pid b 4#u8 _ (by simp [Std.Array.empty])) fun d hd => ?_)
  rw [show bytes (Std.Array.empty U8).to_slice.val = [] by simp [Std.Array.empty], show byte 4#u8 = 4 from rfl] at hd
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ 0#usize ?_) fun v1 _ => ?_)
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI128 (Array.repeat 16#usize 0#i128) fun _ _ => rfl)
    exact e
  rw [← hn, ← bind_pure (loop _ _)]
  refine Runs.map (Q := fun r y => r.1.val = y.1.map (·.1) ∧ r.2.2.val.val.map (bytes ·.val) = y.1.map (·.2) ∧ y.1.length = n.val ∧
    ∀ z ∈ y.1, FixedIn z.1) ?_ fun a y _ h => (spec_ok _).2 h
  refine Runs.draws_loop _ _ (fun xs j (x : glaze.draw.Draw × alloc.vec.Vec latent.Fixed × zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize)) × _) =>
    Gives x.1 (K.draws (bytes pid.val) b.val 4 []) j ∧ x.2.1.val = xs.map (·.1) ∧ x.2.2.1.val.val.map (bytes ·.val) = xs.map (·.2) ∧
    ∀ z ∈ xs, FixedIn z.1) _ n _ 0 ⟨hd, rfl, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r1, v, w, rd⟩ xs j hk e hl ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3
    have l1 : v.val.length = k.val := by rw [h2]; simpa using hl
    have l2 : w.val.val.length = k.val := by simpa [hl] using congrArg List.length h3
    simp only [session.bound.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
    refine Runs.map (c.meets.fix r1 _ j h1) ?_
    rintro ⟨f, r2⟩ ⟨f', j'⟩ - ⟨rfl, g1, g2⟩
    simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨v1, hv⟩
    step with Glaze.key_spec r2 g1 as ⟨a, r3, ha, g3⟩
    step as ⟨w1, hw⟩
    refine ⟨_, rfl, g3, by simp [hv, h2], by simp [hw, h3, ha], fun z hz => ?_⟩
    rcases List.mem_append.1 hz with m | m
    exacts [h4 z m, List.mem_singleton.1 m ▸ g2]
  · rintro it it' ⟨r1, v, w, rd⟩ xs j e hl ⟨h1, h2, h3, h4⟩
    simp only [session.bound.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2, h3, hl, h4⟩
omit c in
theorem commit_spec (hw : Words64) (pid tr : Digest) (b party : Usize) (sd) (n : Usize) (h : n.val < 2 ^ 32) :
    names.bound.commit pid tr b party sd n ⦃ cm pad => let nm := input (bytes pid.val) [b.val, party.val] ++ bytes tr.val
      bytes cm.val = commitment nm (bytes sd.val) ∧ nats pad.val = (List.range (n.val * 1536)).map (cellPad nm (bytes sd.val)) ⦄ := by
  have m := hw.max
  unfold names.bound.commit
  simp only [lift, bind_tc_ok]
  refine spec_bind (input_spec hw pid _ (by simp)) fun u hu => ?_
  have eu : bytes u.val = input (bytes pid.val) [b.val, party.val] := by simpa [nats] using hu
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  step with extend_spec u tr.to_slice (by simp [lu]; omega) as ⟨v, hv⟩
  refine spec_mono (Pingo.commit_spec (laws hw) hw (alloc.vec.Vec.deref v) sd n (by simp [Short, hv, lu]) h) ?_
  rintro ⟨cm, pad⟩ g
  simpa [hv, eu] using g

end Bound
end Refine.Pingo
