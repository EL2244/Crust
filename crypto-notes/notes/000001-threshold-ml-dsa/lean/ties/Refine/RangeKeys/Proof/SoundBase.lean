import Refine.RangeKeys.Proof.Lives
import Refine.RangeKeys.Witness.Sound
/-! # Three honest parties of four, zero tables and marked digests -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical
open Refine.Nilas (label first)
open Refine.Nilas.Witness (firstRow)

/-- The first byte of a digest names its label, and the second names a dealer for a header. -/
def markOf (l : Bytes) : Fin 256 :=
  if l = label "range-keys/header" then 1 else if l = label "range-keys/digests" then 2 else if l = label "range-keys/deal" then 3
  else if l = label "range-keys/plan" then 4 else if l = label "range-keys/group" then 5 else if l = label "range-keys/request" then 6
  else 0
def loud : Oracles := { quiet with
  g := fun l x i => if i = 0 then markOf l else if i = 1 ∧ l = label "range-keys/header" then x[64]! else 0 }
theorem loud_lengths : Lengths loud := by
  refine ⟨fun _ => zeros_len _, fun _ _ y h => ?_, fun _ _ => zeros_len _, fun _ _ k h => ?_, fun _ k h => ?_, fun _ _ _ _ σ h => ?_,
    fun _ _ _ _ σ h => ?_, fun _ _ _ _ h => of_decide_eq_true h⟩ <;> cases h
  · exact ⟨zeros_len _, zeros_len _⟩
  · exact ⟨(zeros_len _).le, by simp⟩
  · exact ⟨zeros_len _, nofun⟩
  · exact (zeros_len _).le
  · exact zeros_len _
/-- Four parties, of which the last is corrupt and silent, one session and one nonce. The identity keys sign with a fixed string. -/
@[reducible] def trio : Setting where
  n := 4
  row := ⟨3, [1, 7], [1, 5], [1, 7, 49, 346, 949], [1, 7, 49, 277], 9, 227400, 4640, 46818⟩
  w := firstRow
  sh := ⟨1#usize, 0#usize, 0#usize⟩
  U := 1
  C := {3}
  set := .MlDsa65
  last := 0
  domain := arr 32#usize 0
  lasting _ := arr 32#usize 0
  SK := Unit
  keygen := (unif (Fin 4)).map fun i => (keyOfParty i, ())
  sign _ _ := .pure (some (zeros 8))
  own _ _ _ := keyOfParty 3
  O := loud
  X := calls
theorem trio_ok (h : Wide) : trio.Ok := by
  refine ⟨h, by decide, by decide, .inl rfl, by decide, rfl, first_is.2, fun t ht => ?_, ?_, fun k hk => ?_,
    fun _ _ _ => List.length_replicate, loud_lengths, calls_run⟩
  · obtain ⟨w, e, hw⟩ := spec_imp_exists (Refine.Nilas.params_row_spec t)
    rw [show t.val = 2 from ht] at hw
    rw [e, Option.some.inj (hw.symm.trans first_row)]
  · have : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
    exact ⟨le_rfl, by show 1 ≤ firstRow.cap.val; omega, by decide, by decide⟩
  · obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    exact List.length_replicate

/-! ## Zero tables -/

/-- All coins are zero, and the draws give zero vectors. -/
def T0 : Table trio.sam
  | .h _ => 0 | .g _ _ => 0 | .draw _ _ => (fun _ => 255, 0) | .seed _ => 0 | .coef _ => 0 | .mask _ _ => 0
def a0 : Rho × Mat := (0, 0)
def k0 (i : Fin 4) : Bytes × Unit := (keyOfParty i, ())
def R0 : Fresh trio := (0, 0, 0, 0)
def κ0 : Fin trio.U := ⟨0, Nat.one_pos⟩
abbrev g0 : Group := groupOf (Y := trio) a0 k0
theorem k0_drawn (i : Fin 4) : k0 i ∈ trio.keygen.support :=
  (PMF.mem_support_map_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, rfl⟩
theorem listed0 : trio.listed a0 (fun i => (k0 i).1) = keyOfParty := funext fun i => by
  unfold Setting.listed; split
  · rename_i c; rw [Finset.mem_singleton.1 c]
  · rfl
theorem group0 (h : Wide) : ∃ grp, GroupIs grp g0 := by
  have ok := trio_ok h
  have runs := ok.runs _ ((plain_based (a := a0)).lengths ok)
  obtain ⟨r, hr, is⟩ := group_made ok a0 k0 k0_drawn
  obtain ⟨wf, lo⟩ := listOf_encode (set := 65) (.inl rfl) rfl (t := 2) (n := 4) (last := 0) (by omega) (by norm_num)
    keyOfParty fun _ => List.length_replicate
  have eL : Refine.Nilas.encodeList trio.no g0.L = Refine.Nilas.encodeList 65 ⟨2, 4, 0, List.ofFn keyOfParty⟩ := by
    rw [← listed0]; rfl
  obtain ⟨v, hv, e⟩ := spec_imp_exists (vec_spec (Refine.Nilas.encodeList trio.no g0.L) (by
    have w : 2 ^ 62 ≤ Usize.max := h
    have fl := Bridge.flatten_length keyOfParty (m := 1952) fun _ => List.length_replicate
    rw [eL, Refine.Nilas.encodeList]
    simp only [nilas_le, List.length_append, le_length, fl]; omega))
  obtain ⟨r', hr', hs⟩ := spec_imp_exists ((groups (based trio a0)).1 (X := trio.X (based trio a0)) trio.domain v.deref h runs)
  rw [Refine.Nilas.Code.value_ok hv, Option.getD_some, Refine.Nilas.Code.value_ok hr'] at hr
  cases hr
  have nd : (List.ofFn keyOfParty).Nodup := List.nodup_ofFn.2 fun i j e => by
    have := congrArg Fin.val ((List.replicate_inj.1 e).2.resolve_left (by norm_num))
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  simp only [deref_val, e, eL, lo, wf, nd, not_true_eq_false, if_false] at hs
  obtain ⟨grp, rfl, -⟩ := (if_neg (by norm_num)).mp hs
  exact ⟨grp, is grp rfl⟩

end Refine.RangeKeys.Witness
