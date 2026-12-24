import Refine.MoulinMajorityFull.Main.BaseWitnessHash
import Refine.MoulinMajorityFull.Proof.FipsExpand
import Refine.MoulinMajorityFull.Proof.FipsSign
/-! # The witnesses on fips.rs, and all witnesses -/
open Common
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Base
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full Finset Refine.MoulinMajorityFull.Fips

def zeros : Tables where
  fn f := by cases f <;> exact fun _ => 0
  ora z := by cases z <;> exact 0
  K := ⟨fun _ => ([], []), fun _ c => ([], c), fun _ _ _ => 0, fun _ => True, fun _ => True⟩
  valid _ := false
  hx _ _ := 0
  ux _ := ⟨0, by decide +kernel⟩
  x128 _ _ := 0
  more _ _ := 0
  align := 0
@[reducible] def zeroExt : MoulinMajority.Rust.Ext := { toTables := zeros, heldTimes := fun _ _ => 0, heldLeast := fun _ => 0, calls := .of _ }
theorem full_zero : Full 0 := by unfold Full; decide +kernel
theorem accepts_zero (pk : PK) (mu : Bytes) (ct : Bytes) (h : Vec 6 Bool) :
    Accepts (fun _ => 0) pk mu ⟨ct, 0, h⟩ ↔ ct = take 48 0 :=
  and_iff_right (by
    show size (centred 0) < _
    rw [size, Finset.sup_lt_iff (by decide)]
    intro i _
    simp [centred])
theorem exists_words (v : Vec 6 (ZMod 16)) : ∃ w : Slice I64, IntsAre w.val fun i => (v i).val :=
  ⟨short (List.ofFn fun i => ⟨BitVec.ofNat 64 (v i).val⟩) (by rw [List.length_ofFn]; decide), by
    rw [short_val, IntsAre, ints, List.map_ofFn]
    refine congrArg _ (funext fun i => ?_)
    have := (v i).val_lt
    show (BitVec.ofNat 64 (v i).val).toInt = _
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩

theorem signs_met : SignsMet := by
  let X := zeroExt
  have hH : X.H = fun _ => 0 := rfl
  have full (y) : Full (X.H y) := full_zero
  obtain ⟨m, em, hm⟩ := spec_imp_exists (expand_spec (arr 32#usize 0))
  obtain ⟨t, ht⟩ : ∃ t : alloc.vec.Vec U32, Rust.Below q t.val (0 : Vec 6 Fq) :=
    ⟨⟨short (List.replicate 1536 0#u32) (by rw [List.length_replicate]; decide)⟩, by
      rw [Code.vec_mk_val, short_val, Rust.Below, nats, List.map_replicate]
      exact (List.ofFn_const (6 * 256) 0).symm⟩
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (new_spec hm ht)
  generalize X.ora (.a _) = A at hk
  obtain ⟨z, hz⟩ : ∃ z : Slice I64, IntsAre z.val (0 : Vec 5 ℤ) :=
    ⟨short (List.replicate 1280 0#i64) (by rw [List.length_replicate]; decide), by
      rw [short_val, IntsAre, ints, List.map_replicate]
      exact (List.ofFn_const (5 * 256) 0).symm⟩
  have mz : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
  let pk : PK := ⟨Rust.fixed 32 (arr 32#usize 0).val, A, high 0⟩
  let v : Vec 6 (ZMod 16) := fun i => useHint false (nearOf X.H pk (take 48 0) 0 i) + if i = 0 then 1 else 0
  obtain ⟨w1, h1⟩ := exists_words v
  have c0 : bytes (arr 48#usize 0).val = take 48 0 := by rw [bytes_arr]; decide +kernel
  have c1 : bytes (arr 48#usize 1).val ≠ take 48 0 := by rw [bytes_arr]; decide +kernel
  have l1 : (bytes (arr 48#usize 1).val).length = 48 := by rw [bytes_arr, List.length_ofFn]; rfl
  have cz (i) : -524288 < centred (0 : Vec 5 Fq) i ∧ centred (0 : Vec 5 Fq) i ≤ 524288 := by simp [centred]
  have hs : hintedSig X.H pk (take 48 0) 0 v = ⟨take 48 0, 0, fun i => decide (i = 0)⟩ := by
    rw [hintedSig]
    refine congrArg _ (funext fun i => decide_eq_decide.2 ?_)
    simp only [v, ne_eq, left_eq_add]
    split <;> simp [*]
    decide
  have one : #{i : Fin (6 * 256) | decide (i = 0) = true} = 1 := by simp [filter_eq']
  obtain ⟨r, er, hr⟩ := spec_imp_exists (signature_spec hk (arr 64#usize 0) (arr 48#usize 0) (full _) hz (fun _ => by simp) h1)
  obtain ⟨r', er', hr'⟩ := spec_imp_exists (signature_spec hk (arr 64#usize 0) (arr 48#usize 1) (full _) hz (fun _ => by simp) h1)
  dsimp only at hr hr'
  rw [c0, mz, hs, if_pos ⟨one.le.trans (by decide), (accepts_zero ..).2 rfl⟩] at hr
  rw [mz, if_neg fun a => c1 ((accepts_zero ..).1 a.2), Option.map_eq_none_iff] at hr'
  obtain ⟨sig, rfl, es⟩ := Option.map_eq_some_iff.1 hr
  have good : sigOf (bytes sig.val) = some ⟨take 48 0, 0, fun i => decide (i = 0)⟩ := by
    rw [es]
    exact sigOf_sigEncode (s := ⟨take 48 0, 0, _⟩) (take_length 48 (by decide) 0) cz (one.le.trans (by decide))
  let s : Sig := ⟨bytes (arr 48#usize 1).val, 0, fun _ => false⟩
  have back : sigOf (sigEncode s) = some s := sigOf_sigEncode l1 cz (by simp [s])
  obtain ⟨bad, eb⟩ : ∃ b : Slice U8, bytes b.val = sigEncode s :=
    ⟨short (unbytes (sigEncode s)) (by rw [unbytes_length, sigEncode_length l1]; decide), by rw [short_val, bytes_unbytes]⟩
  refine ⟨X, _, m, t, k, A, 0, _, _, _, z, w1, 0, v, sig, bad, em, ek, hk, full, hz, fun _ => by simp, h1, er, ⟨_, good, one⟩,
    hr' ▸ er', by rw [eb, back]; rfl, fun M => ⟨?_, ?_⟩⟩
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (verifies_spec hk M sig.deref fun _ => full _)
    rw [e, hb.2 ⟨_, by rw [Fips.deref_val]; exact good, (accepts_zero ..).2 rfl⟩]
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (verifies_spec hk M bad fun _ => full _)
    rw [e, Bool.eq_false_iff.2 (show b ≠ true from fun a => ?_)]
    obtain ⟨s', m', a'⟩ := hb.1 a
    rw [eb, back, Option.mem_def, Option.some.injEq] at m'
    exact c1 ((accepts_zero ..).1 (m' ▸ a' :))
theorem met : Met := ⟨⟨names_met, ⟨0, List.replicate 64 0, 0, 1, 1, true, fun _ => none, fun _ => true⟩, ⟨rfl, one_pos, 0, by decide⟩,
  List.length_replicate, by decide⟩, formed_met, values_met, ⟨attempts_met, spent_met, draws_met⟩, spans_met, signs_met⟩
end Refine.MoulinMajorityFull.Base
