import Refine.Frazil.Proof.Second.Added
import Refine.Frazil.Proof.Second.Read
import Refine.Frazil.Proof.Second.Serve
import Refine.Frazil.Proof.Keygen
import Refine.Frazil.Proof.SecondDraw.Move
import Refine.SeedEngine.Proof.Keys.Store
import Refine.SeedEngine.Proof.Setup.Start
/-! # The calls of a holder in a move -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys
open seed_engine.run (Run)
open Keygen (Outcome)
open Keygen.Proof (passed_on is_err word_of)
variable [X : Ext]

omit X in
theorem same_list (l m : List U8) : core.cmp.sameList core.cmp.PartialEqU8 l m = ok (decide (l = m)) := by
  unfold core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) l m
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
theorem starts_holds : Starts := by
  intro W sh on k on' k' F fresh x h hk hk' e
  unfold Mover.new Mover.started
  simp only [seed_engine.family.Family.impl.signers, seed_engine.family.Family.cheaters, seed_engine.family.Family.impl.digest,
    seed_engine.keys.Keys.family, bind_tc_ok, uncurry_apply_pair]
  step with program_spec sh.group.profile k.terms F.signers 0#u64 x e as ⟨r, hr, hs⟩
  subst hr
  match r, hs with
  | .Err a, _ => simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  | .Ok (plan, l), hs =>
    obtain ⟨i, ei, -⟩ := spec_imp_exists rule_MOVE_BOUND
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (Store.beside_spec W k' k hk' hk)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (share_fits_on W sh on k h hk)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ei, holds_eq, eb, ec, Slice.Insts.CoreCmpPartialEqArray.eq, same_list, deref_val, uncurry_apply_pair]
    by_cases c1 : Fits sh k
    swap
    · have : c = false := by simpa using fun t => c1 (hc.1 t)
      subst this
      by_cases c2 : F.f = sh.group.profile.cheaters <;> cases b <;> simp [c1, c2]
    obtain rfl : c = true := hc.2 c1
    by_cases c2 : F.f = sh.group.profile.cheaters
    swap
    · cases b <;> simp [c2]
    by_cases c3 : k'.terms = k.terms ∧ k'.me = k.me ∧ k'.pairs = k.pairs
    swap
    · have : b = false := by simpa using fun t => c3 (hb.1 t)
      subst this
      simp [c2]
      exact fun _ x y z => absurd ⟨x, y, z⟩ c3
    obtain rfl : b = true := hb.2 c3
    by_cases c4 : k'.tag.digest.val = F.digest.val
    swap
    · simp [c2, c4]
    simp only [c2, c4, if_true, bind_tc_ok, decide_true, lift]
    step with drawSalt_spec k sh.group.kid fresh as ⟨s, s1, s2, s3⟩
    step with bytesSalt_spec s as ⟨y, hy⟩
    step as ⟨out, ho⟩
    step with bound_spec W sh k' h hk' as ⟨z, hz⟩
    rw [if_pos ⟨c1, c3⟩]
    exact ⟨_, _, s, rfl, ⟨c1, hz.symm⟩, rfl, hs _ rfl, rfl, rfl, rfl, rfl, rfl, s1, Keygen.Proof.setup_iff s2, by rw [ho, hy, to_slice_val], s3⟩
section
variable (W : Words64) (M : Mover) {sh : Share} {on k on' k'} (h : ShareOn Tabled sh) (hk : FitBy on k) (hk' : FitBy on' k')
include W h hk hk'
theorem holds_eq' : Mover.holds M sh (k, k') = ok (decide (Same M sh k k')) := by
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (share_fits_on W sh on k h hk)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (bound_spec W sh k' h hk')
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (same_spec z.val.deref M.bound.val.deref)
  unfold Mover.holds Same
  simp only [uncurry_apply_pair, ec, ez, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ey]
  rw [deref_val, deref_val] at hy
  have : (boundOf sh k' = bytes M.bound.val.val) ↔ y = true := by rw [hy, ← hz]; exact ⟨fun e => bytes_injective e, fun e => by rw [e]⟩
  simp only [this, show Fits sh k ↔ c = true from hc.symm]
  cases c <;> cases y <;> simp
theorem step_of (b : Slice U8) (hs : Same M sh k k') (Q : Outcome (alloc.vec.Vec U8) → Mover → Prop)
    (t : (match M.waiting with
      | none => Mover.round { M with waiting := none } sh (k, k') b
      | some p => Mover.join { M with waiting := none } k p b) ⦃ y M' => match y with
        | .Ok _ => Q y M'
        | .Err _ => Q y { M' with run := none, masks := none } ⦄) : Mover.step M sh (k, k') b ⦃ y M' => Q y M' ⦄ := by
  unfold Mover.step
  simp only [core.option.Option.take, uncurry_apply_pair]
  rw [holds_eq' W _ h hk hk', bind_tc_ok, if_pos (decide_eq_true (show Same { M with waiting := none } sh k k' from hs))]
  obtain ⟨⟨y, M'⟩, e, t⟩ := spec_imp_exists t
  cases ew : M.waiting <;> rw [ew] at e <;> simp only [e, bind_tc_ok, uncurry_apply_pair, is_err] <;> cases y <;> simpa using t
end
omit X in
theorem residues_lt {ty} {l : List (UScalar ty)} {m n : ℕ} [NeZero m] {f : ℕ → ZMod m} (h : nats l = residues n f) : l.length = n ∧ ∀ y ∈ l, y.val < m := by
  refine ⟨by simpa [residues] using congrArg List.length h, fun x hx => ?_⟩
  obtain ⟨i, -, e⟩ := List.mem_map.1 (show x.val ∈ residues n f from h ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  exact e ▸ ZMod.val_lt _
theorem draws_holds : Draws := by
  intro aes A p k' rid S j h hk
  obtain ⟨a, b⟩ := kept_le h S j
  have := usize_big
  have v {n : ℕ} (hn : n ≤ 128) : (Script.word n).val = n := by
    obtain ⟨x, e⟩ : ∃ x : Usize, x.val = n := ⟨UScalar.ofNat n (by scalar_tac), by simp⟩
    rw [← word_of e, e]
  have e1 := v (show keptLanes p S j ≤ 128 by omega)
  have e2 := v (show keptGamma p S j ≤ 128 by omega)
  refine spec_mono (moveMasks_holds X aes A k' p rid _ _ hk (by omega) (by omega)) fun x ⟨h1, h2⟩ => ?_
  rw [e1] at h1; rw [e2] at h2
  exact ⟨residues_lt h1, residues_lt h2⟩
theorem steps_holds : Steps := by
  intro W M sh on k on' k' b h hk hk' p S j Refuses Sends
  have := h.group.row.sizes
  have := h.me
  refine ⟨fun hs => ?_, fun hs => ⟨fun s plan hw => ?_, fun hw => ⟨fun hr => ?_, fun r₀ x r hr e => ?_⟩⟩⟩
  · show Mover.step M sh (k, k') b ⦃ r M' => r = .Err .Order ∧ M' = ended M ⦄
    unfold Mover.step
    simp only [core.option.Option.take, uncurry_apply_pair]
    rw [holds_eq' W _ h hk hk', bind_tc_ok, if_neg (by simpa using (show ¬ Same { M with waiting := none } sh k k' from hs))]
    simp [is_err, ended]
  · obtain ⟨y, ey, hy⟩ := spec_imp_exists (decodeRequest_spec b)
    obtain ⟨own, eo, ho⟩ := spec_imp_exists (body_spec M.names)
    obtain ⟨i, ei, -⟩ := spec_imp_exists rule_MOVE_BODY
    unfold requestOf
    cases y with
    | Err a =>
      rw [dif_neg hy.2]
      refine step_of W M h hk hk' b hs _ ?_
      simp [hw, Mover.join, ey, core.result.Result.Insts.CoreOpsTry.branch, passed_on, hy.1, ended]
    | Ok q =>
      have ex : ∃ r, Formed r ∧ requestBytes r = bytes b.val := ⟨q, hy⟩
      have eq : ex.choose = q := (requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 hy.1 (by rw [ex.choose_spec.2, hy.2])).1
      have ne : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 q.body own = ok (decide (bytes q.body.val ≠ body M.names)) := by
        rw [Setup.vec_ne, ← ho]
        exact congrArg ok (decide_eq_decide.2 (not_congr ⟨fun e => by rw [e], fun e => bytes_injective e⟩))
      rw [dif_pos ex, eq]
      by_cases c : bytes q.body.val = body M.names
      · rw [if_pos c]
        intro nothing x hn e
        have : (Std.Array.empty U8).to_slice = nothing := Slice.ext _ _ (by rw [hn, to_slice_val]; exact List.length_eq_zero_iff.1 (Std.Array.empty U8).property)
        cases x with
        | Err a =>
          refine step_of W M h hk hk' b hs _ ?_
          simp [hw, Mover.join, ey, eo, ne, core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended, c, lift, this, e]
        | Ok x =>
          obtain ⟨r, out⟩ := x
          refine step_of W M h hk hk' b hs _ ?_
          simp [hw, Mover.join, ey, eo, ne, core.result.Result.Insts.CoreOpsTry.branch, c, lift, this, e]
      · rw [if_neg c]
        refine step_of W M h hk hk' b hs _ ?_
        simp [hw, Mover.join, ey, eo, ne, ei, holds_eq, core.result.Result.Insts.CoreOpsTry.branch, c, ended]
  · refine step_of W M h hk hk' b hs _ ?_
    simp [hw, Mover.round, hr, core.option.Option.take, ended]
  · cases x with
    | Err a =>
      refine step_of W M h hk hk' b hs _ ?_
      simp [hw, Mover.round, hr, core.option.Option.take, e, core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended]
    | Ok u =>
      dsimp only
      split
      · rename_i d0
        intro x ex hf hx hl ha y r' es
        have d0 : r.done = 0#usize := UScalar.eq_of_val_eq d0
        obtain ⟨⟨n, g⟩, ek, hn, hg⟩ := spec_imp_exists (kept_spec h.group.row M.names.signers sh.me (by omega))
        obtain ⟨_, eg, rfl⟩ := spec_imp_exists (give_spec { M with waiting := none, run := none } h hf hx hl ha)
        rw [← word_of hn, ← word_of hg] at ex
        cases y <;> refine step_of W M h hk hk' b hs _ ?_ <;>
          simp [hw, Mover.round, hr, core.option.Option.take, e, Run.impl.done, Run.impl.rid, d0, ek, ex, eg, es,
            core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended, p] 
      · rename_i d0
        intro y r' es
        have d0 : ¬ r.done = 0#usize := fun c => d0 (by rw [c]; rfl)
        cases y <;> refine step_of W M h hk hk' b hs _ ?_ <;>
          simp [hw, Mover.round, hr, core.option.Option.take, e, Run.impl.done, d0, es, core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended]
theorem finishes_holds : Finishes := by
  intro W M sh on k on' k' b h hk hk' p
  have := h.group.row.sizes
  have := h.me
  refine ⟨fun e => by simp [Mover.waits_for_verdict, e], fun r e => by simp [Mover.waits_for_verdict, e], fun c => ?_,
    fun r₀ x a r e1 e2 same e3 => ?_⟩
  · unfold Mover.finish
    cases e1 : M.run with
    | none => simp [core.option.Option.take, uncurry_apply_pair]
    | some r =>
      cases e2 : M.masks with
      | none => simp [core.option.Option.take, uncurry_apply_pair]
      | some w =>
        have no : ¬ Same { M with run := none, masks := none } sh k k' := show ¬ Same M sh k k' by simpa [e1, e2] using c
        simp only [core.option.Option.take, uncurry_apply_pair]
        rw [holds_eq' W _ h hk hk', bind_tc_ok, if_neg (by simpa using no)]
        simp
  · unfold Mover.finish
    simp only [e1, e2, core.option.Option.take, uncurry_apply_pair]
    rw [holds_eq' W _ h hk hk', bind_tc_ok, if_pos (decide_eq_true (show Same { M with run := none, masks := none } sh k k' from same)), e3]
    cases a with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    | Ok last =>
      intro hf hx hl hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (kept_spec h.group.row M.names.signers sh.me (by omega)) fun ⟨n, g⟩ ⟨hn, hg⟩ => ?_
      simp only [uncurry_apply_pair]
      step with places_spec 0#usize (by simp) as ⟨i, hi⟩
      step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 i rfl as ⟨v, hv⟩
      step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU32) v n (by
        obtain ⟨r, e, t⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
        simp [alloc.vec.CloneVec.clone, e, ← t]) as ⟨v1, h1⟩
      step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 g rfl as ⟨v2, h2⟩
      step with add_spec W { M with run := none, masks := none } h ⟨{ M.names with last }, v1, v2, _⟩ hl hr hx
        ⟨⟨by simp [h1, hn], fun y hy => by
            rw [h1] at hy
            rw [List.eq_of_mem_replicate hy, hv]
            exact ⟨by rw [List.length_replicate, hi]; rfl, fun z hz => by rw [List.eq_of_mem_replicate hz]; decide⟩⟩,
          by simp [h2, hg], fun z hz => by rw [h2] at hz; rw [List.eq_of_mem_replicate hz]; decide⟩ as ⟨o, o1, o2, o3⟩
      step with sealed_spec W o M.bound.val.deref (short h o2) as ⟨d, hd⟩
      exact ⟨_, rfl, o1, ⟨o2.lanes, o2.gamma⟩, ⟨hf, by rw [same.2, ← deref_val M.bound.val]; exact hd⟩, ⟨o3.lanes, o3.gamma⟩⟩

end Refine.Frazil.Second.Proof
