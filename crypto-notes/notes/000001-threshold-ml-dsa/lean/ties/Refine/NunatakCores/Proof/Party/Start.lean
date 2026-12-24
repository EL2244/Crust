import Refine.NunatakCores.Proof.Party.Fly
import Refine.NunatakCores.Proof.Sign
import Refine.NunatakCores.Proof.View
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores.Proof
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

omit X in
theorem rule_ok (k : I32) (h : 0 ≤ k.val) (h' : k.val < 64) : (1#u64 <<< k : Result U64) ⦃ _ => True ⦄ := by step
omit X in
theorem vec_get {T : Type} (v : alloc.vec.Vec T) (i : Usize) {a : T} (h : v.val[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i hi)
  exact e
omit X in
theorem vec_get_mut {T : Type} (v : alloc.vec.Vec T) (i : Usize) {a : T} (h : v.val[i.val]? = some a) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (a, v.set i) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i hi)
  exact e
omit X in
theorem arr_inj {N : Usize} {a b : Array U8 N} : bytes a.val = bytes b.val ↔ a = b := Pool.bytes_eq
omit X in
theorem allows_eq (a : pool.Open) (h : Array U8 64#usize) :
    pool.Open.allows a h ⦃ r => (r = true ↔ a.approvers.val = 0 ∨ a.approved.map (bytes ·.val) = some (bytes h.val)) ⦄ := by
  refine spec_mono (allows_spec a h) fun r e => e.trans (or_congr_right ?_)
  cases a.approved with
  | none => simp
  | some x => rw [Option.map_some, Option.some.injEq, Option.some.injEq, arr_inj]

theorem start_spec (W : Words64) {P : Party} (h : FitParty P) (A : Approval) (i : Usize) (out : alloc.vec.Vec U8) {a : pool.Open}
    (ha : P.pool.attempts.val[i.val]? = some a) (ho : out.val.length < 2 ^ 59) (cap : ℕ) :
    Party.start P A i out ⦃ r P' o => Did P (bytes out.val) cap (Signer.start P A (memory flying P.pool) i.val (opened flying a))
      (uncounted r) P' (bytes o.val) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.opened ha
  unfold Party.start Signer.start
  simp only [vec_get _ _ ha, bind_tc_ok, core.option.Option.is_some, view.Limits.holds, rule.ONCE, rule.APPROVALS, if_true]
  split
  · rename_i c
    refine spec_bind (rule_ok _ (by decide) (by decide)) fun _ _ => ?_
    rw [if_pos (.inl (by simpa [opened] using c))]
    exact (spec_ok _).2 ⟨rfl, h, rfl, rfl⟩
  · rename_i c
    refine spec_bind (allows_eq a A.message) fun b hb => ?_
    split
    · rename_i c'
      rw [if_neg (by have := hb.1 c'; simp only [opened, Option.isSome_map]; tauto)]
      refine spec_bind (first_spec ..) fun d hd => spec_bind (newView_spec W _ _ h.row h.limits (by simpa using h3.difference)) fun v hv => ?_
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      refine spec_bind ((sends_holds W P.share _ P.limits _ ⟨a.signers, d, 0#usize⟩ out h.share h.limits (by simpa using h.layer_length) h1 ho).1
        a.data h3 rfl) fun o e => ?_
      simp only [vec_get_mut _ _ ha, bind_tc_ok]
      refine ⟨rfl, h.refly ha _ ?_, rfl, Nat.zero_le _, ?_, ?_, ?_⟩
      · rintro _ ⟨⟩
        exact ⟨hv.1, SeedEngine.Proof.isF_zero.1, by simp, fun e => by simp at e⟩
      · simpa [Signer.layer, hd, opened] using e
      · exact ((lengths_holds P.share _ _ _ h.row h1).1 _).trans_le (sentBytes_le h.row _).2
      · rw [memory_refly flying ha, fly_eq]
        simp [flying, hd, hv.2, opened, SeedEngine.Proof.isF_zero.2, SeedEngine.Proof.elK_zero]
        rfl
    · rename_i c'
      refine spec_bind (rule_ok _ (by decide) (by decide)) fun _ _ => ?_
      rw [if_pos (.inr (by have := mt hb.2 c'; simp only [opened]; tauto))]
      exact (spec_ok _).2 ⟨rfl, h, rfl, rfl⟩

end Refine.NunatakCores
