import Refine.SeedEngineFirm.Proof.Dispute.Rings.SmallL
import Refine.SeedEngineFirm.Proof.Dispute.Rings.LanesL
/-! # The laws in the ring over 2^22 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Two Polys
namespace Two
theorem zero_words : lam.Lam.ZERO = Array.repeat 256#usize 0#u64 := by unfold lam.Lam.ZERO; rfl
/-- One word among zeros. -/
theorem el_one {n : ℕ} (i : Usize) (hi : i.val < 256) (x : U64) : elL n (Std.Array.set lam.Lam.ZERO i x) = x.val * genL n ^ i.val := by
  rw [elL_ev, ev_congr (f := fun j => if j = i.val then (x.val : Lam n) else 0) fun j _ => ?_, sm_one _ (by simpa using hi)]
  rw [Array.set_val_eq, rd_set, zero_words, rd_repeat _ Nat.cast_zero]
  exact if_congr (and_iff_left (by rw [len_array]; exact hi)) rfl rfl
theorem smallW {m b a y} (he : IsSmall b.e m) (h : Loose (deadL m) a y) :
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.small b a ⦃ r => elL 22 r = y ⦄ := by
  rw [Loose, if_pos wideL] at h
  unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.small
  refine spec_bind (wd_at a 0#usize (by simp)) fun i ei => ?_
  step as ⟨u, back, _, eb⟩
  refine spec_bind (from_array a 1#usize (by simp)) fun s ⟨es, ls⟩ => ?_
  simp only [Slice.Insts.CoreCmpPartialEqArray.eq, core.cmp.sameList]
  rw [if_pos (by simpa using ls), core.cmp.listEq_lawful _ fun _ _ => by simp, bind_tc_ok]
  split
  · next c =>
    have c : s.val = (Array.repeat 7#usize 0#u64).val := of_decide_eq_true c
    rw [spec_ok, eb, el_one _ (by simp), ← h, ofL, ei]
    simp only [show (0#usize : Usize).val = 0 from rfl, pow_zero, mul_one]
    rw [← along_const (zetaL m 22) (degree_pos he.1)]
    refine along_congr _ fun k _ => congrArg _ ?_
    rcases k with _ | k
    · rfl
    · have : (a.val[k + 1]!).val = (s.val[k]!).val := by rw [es]; simp
      rw [if_neg (by omega), Gr.nats_at, this, c, Gr.repeat_zero]
  · exact spec_bind (Slots.basis_spec he) fun z hz => spec_mono (Slots.embed32 he.1 (by norm_num) (by norm_num) (by simpa using hz) a) fun r k =>
      k.trans ((embedL_along ..).trans h)
theorem words_eq {N : Usize} (a b : Array U64 N) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice fun x y => by simp)
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, Slice.eq_iff]
  exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
theorem sameW (a b : lam.Lam) : lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.same a b ⦃ r => (r = true ↔ elL 22 a = elL 22 b) ⦄ := by
  unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.same
  refine spec_bind (lam_minus a b field.BITS (by rw [Two.bits_val]; norm_num)) fun d hd => ?_
  rw [Two.bits_val] at hd
  have z := zero_words ▸ lam_zero 22
  refine spec_mono (words_eq d _) fun r h => ?_
  rw [h, ← sub_eq_zero (a := elL 22 a), ← hd.2]
  exact ⟨fun k => (congrArg _ k).trans z.2, fun k => elL_inj (by norm_num) hd.1 z.1 (k.trans z.2.symm)⟩
theorem alongW (x : Slice U32) (h : x.val.length ≤ 256) : lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along x ⦃ r =>
    elL 22 r = along (genL 22) (nats x.val).length ((nats x.val)[·]!) ⦄ := by
  unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along_loop
  refine spec_bind (fill_loop _ (fun c (v : U64) => v.val = (nats x.val)[c]!) _ _ _ (by simp) (by simpa using h) ?_ ?_) fun r hr => (spec_ok _).2 ?_
  · intro i it it' o _ hi e _ _
    have hi : i.val < x.val.length := by simpa using hi
    simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along_loop.body, e, lift, bind_tc_ok]
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    exact ⟨UScalar.cast .U64 y, by rw [Gr.nats_at, getElem!_pos x.val _ hi, ← ey]; simp, by rw [ez]⟩
  · intro it it' o e
    simp [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along_loop.body, e]
  · rw [elL, nats_length, along_pad _ h]
    refine along_congr _ fun c _ => congrArg _ ?_
    rw [Gr.nats_at]
    split
    · exact hr.1 c (by simp) (by simpa)
    · rw [hr.2 c (.inr (by simp; omega)), Gr.repeat_zero]
theorem encode_one {n : Usize} {k : ℕ} (e : n.val = k) (h1 : 1 ≤ k) (a : lam.Lam) :
    encode 2 (.L n) (.two k [elL k a]) = pack k ((nats a.val).map (· % 2 ^ k)) := by
  subst e
  simp only [encode, Vec.ls_two, List.flatMap_singleton]
  rw [elL, coordsL_list h1]
  refine congrArg _ (List.ext_getElem (by simp) fun i h h' => ?_)
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem!_pos]
theorem decode_one {n : Usize} {k : ℕ} (e : n.val = k) (b : Bytes) : (decode (.L n) 1 b).map (fun v => (v.ls k).getD 0 0) =
    (unpack k 256 b).map fun l => along (genL k) 256 (l[·]!) := by
  subst e
  simp [decode, wholeL, Function.comp_def]
theorem takeW (W : Words64) (m : ℕ) (x : Slice U8) : lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.take x ⦃ r =>
    Option.Rel (deadL m).Is r ((deadL m).take True (bytes x.val)) ⦄ := by
  have e : (deadL m).take True (bytes x.val) = _ := (if_pos trivial).trans (decode_one word22 _)
  rw [e]
  unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.take
  refine spec_bind (lend_array _) ?_
  rintro ⟨s, back⟩ ⟨es, eb⟩
  refine spec_bind (take_wide_spec W x 256#usize field.BITS (by simp) (by rw [Two.bits_val]; norm_num)) fun r hr => ?_
  rw [Two.bits_val, show (256#usize : Usize).val = 256 from rfl] at hr
  cases u : unpack 22 256 (bytes x.val) with
  | none =>
    rw [u] at hr
    cases r with
    | Ok _ => exact hr.elim
    | Err _ =>
      simp only [core.result.Result.ok, bind_tc_ok]
      exact try_none rfl ((spec_ok _).2 Option.Rel.none)
  | some l =>
    rw [u] at hr
    cases r with
    | Err _ => exact hr.elim
    | Ok v =>
      have hv : nats v.val = l := hr
      have lv : v.val.length = 256 := by
        rw [← nats_length, hv]
        unfold unpack at u
        split at u <;> cases u
        simp [split]
      simp only [core.result.Result.ok, bind_tc_ok]
      refine try_some (spec_bind (copy_spec _ _ v.deref (by rw [es, deref_val, lv]; simp)) fun t et => (spec_ok _).2 (Option.Rel.some ⟨trivial, ?_⟩))
      show elL 22 _ = _
      rw [elL, eb _ (by rw [et, deref_val, lv]; rfl), et, deref_val, hv]
end Two

theorem lawsL (W : Words64) {P : Plan} (h : Valid P.terms) (w : firmBits P = 22) :
    Laws (deadL (deg P)) P lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole :=
  have e : field.BITS = ⟨.ofNat _ 22⟩ := UScalar.eq_of_val_eq (Two.bits_val.trans word22.symm)
  { toLaws := (Slots.weighsL W P (by norm_num) (by norm_num)).toLaws
    toAlgebra := algebraL h w
    known := .l w
    rings := ⟨by simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.RING, e]; rfl,
      by simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.SMALL, e]; rfl⟩
    base := base_of
    smalls := fun h _ => smallsL W h w
    small := fun _ _ _ hb k => spec_mono (smallW hb.2 k) fun _ k => ⟨trivial, k⟩
    same := fun a b _ _ => sameW a b
    is_zero := fun a _ => spec_bind (Pₘ := fun z => z = lam.Lam.ZERO) ((spec_ok _).2 rfl) fun z e => spec_mono (sameW a z) fun _ k => by
      rwa [e, (lam_zero 22).2] at k
    power := fun i hi => by
      have hi : i.val < 256 := hi
      show lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.power i ⦃ r => True ∧ elL 22 r = genL 22 ^ i.val ⦄
      unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.power
      step as ⟨r, er⟩
      rw [er, el_one i hi]; simp
    along := fun x hx _ => spec_mono (alongW x hx) fun _ k => ⟨trivial, k⟩
    coin := fun st t i z j g e => spec_mono (Slots.draw22 W _ Two.bits_val g) fun r k => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨r, st'⟩ := r
      exact ⟨⟨trivial, (k.1 22).trans (by simpa [drawn] using e1)⟩, by rw [← e2]; exact k.2⟩
    put := fun a out _ ho => by
      have e : (deadL (deg P)).put True (elL 22 a) = _ := (if_pos trivial).trans (encode_one word22 (by norm_num) a)
      have s : (deadL (deg P)).size True = 32 * 22 * 1 := (if_pos trivial).trans (congrArg (32 * · * 1) word22)
      show lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.put a out ⦃ _ ⦄
      unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.put
      simp only [lift, bind_tc_ok]
      refine spec_mono (put_wide_spec W out _ field.BITS ho (by simp) (by rw [Two.bits_val]; norm_num)) fun r k => ?_
      rw [Two.bits_val, Array.val_to_slice] at k
      exact ⟨k.trans (congrArg _ e.symm), (congrArg _ e).trans (s ▸ by simp [pack])⟩
    take := fun x _ => takeW W _ x
    lanes := fun b ring planes count first d v f hb hr hp h t h0 _ hf _ => lanesL W b ring planes count first d v f hb hr hp h t h0 hf
    group := fun b ring planes count a z d v hb hr hp h t _ => groupL W b ring planes count a z d v hb hr hp h t
    groupWide := fun b count a z d v hb _ h _ => groupWideL W b count a z d v hb h }

end Refine.SeedEngineFirm.Dispute
