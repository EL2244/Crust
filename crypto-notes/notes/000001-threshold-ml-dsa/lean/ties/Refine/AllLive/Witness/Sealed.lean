import Refine.AllLive.Witness.Link
import Fips204.Witness.Xofs
/-! # The seal bites under a changed record -/
noncomputable section
namespace AllLive.Tie.Witness.Sealed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row seedOf head₀ passes_zero mix_zero)
set_option maxRecDepth 100000
open Fips204 Fips204.Keccak Fips204.Twin in
theorem first_eq (l : String) (x : Bytes) (n : ℕ) (hn : n ≤ 136) (h : ascii ("all-live/" ++ l) ≠ []) : first (standard.h l x) n =
    integerToBytes (stream 136 4 (bytepad (encodeString [] ++ encodeString (ascii ("all-live/" ++ l))) 136 ++ x) 1) n := by
  rw [← Fips204.Witness.map_cshake [] _ x (fun c => h c.2) n hn]
  refine List.ext_getElem (by simp [first]) fun i h1 h2 => ?_
  simp only [first, List.getElem_ofFn, List.getElem_map, List.getElem_range, Stream.cut, standard, cshake256, Nat.zero_add]
theorem tags : recordTag 0 1 0 ≠ recordTag 0 1 1 := by
  rw [recordTag, recordTag, first_eq _ _ _ (by decide) (by decide +kernel), first_eq _ _ _ (by decide) (by decide +kernel)]
  rewrite [Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem heads : replyHead 0 1 1 [] ≠ replyHead 0 1 2 [] := by
  rw [replyHead, replyHead, first_eq _ _ _ (by decide) (by decide +kernel), first_eq _ _ _ (by decide) (by decide +kernel)]
  rewrite [Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
attribute [local irreducible] AllLive.pack AllLive.unpack Row.Passes recordTag
def record₁ : Record row := ⟨head₀, fun j => if j.val = 0 then 0 else 1⟩
def O₂ : Oracles := { O₀ with h := fun l x => if l = "group" ∧ x = recordBytes row record₁ then fun _ => 1 else O₀.h l x }
abbrev g₂ : (z : Ora row φ₀.kem) → z.Ans := oracle O₂
theorem q₂ {l : String} (h : l ≠ "group") (x) : O₂.h l x = O₀.h l x := if_neg fun c => h c.1
theorem q₃ (x) : O₂.h "group" x = if x = recordBytes row record₁ then fun _ => 1 else O₀.h "group" x := by
  unfold O₂; dsimp only; simp only [true_and]
theorem p1 (a) : value (α := Rime.Key) g₂ (H (.parcel a)) = 0 := by
  show (O₂.h "parcel" _).cut 0 32 = 0; rw [q₂ (by decide)]; exact at_parcel a
theorem p2 (a b c d) : value (α := Rime.Key) g₂ (H (.parcelTag a b c d)) = 0 := by
  show (O₂.h "parcel-tag" _).cut 0 32 = 0; rw [q₂ (by decide)]; exact at_parcelTag a b c d
theorem p3 (a) : value (α := Share row) g₂ (H (.parcelPad a)) = 0 := by
  show ((O₂.h "parcel-pad" _).cut 0 1408, fun j : row.Party => (O₂.h "parcel-pad" _).cut (1408 + 32 * j.val) 32) = 0
  rw [q₂ (by decide)]; exact at_parcelPad a
theorem load₂ (rec : Record row) (i : row.Party) (hi : rec.digests i = 0) (dk) :
    value g₂ (load rec i dk parcel₀) = some ⟨value g₂ (groupOf rec), i, 0, 0⟩ := by
  have u : AllLive.unpack (AllLive.pack 0) = 0 := Proof.packs row 0 AllLive.Witness.ok (passes_zero AllLive.Witness.ok)
  unfold load
  rw [value_bind, p1, if_pos hi.symm, value_bind, p2, if_pos (by rfl), value_bind, p3]
  simp only [mix_zero, parcel₀, u, if_pos (passes_zero AllLive.Witness.ok), value_map]
theorem differ : recordBytes row record₀ ≠ recordBytes row record₁ := fun c => by
  have e := recordBytes_inj fits₀ (show Fits record₁.toHead from fits₀) c
  have := congrFun (congrFun (congrArg Record.digests e) (1 : Fin 5)) 0
  revert this; decide
theorem gid0 : (value g₂ (groupOf record₀)).gid = 0 := by
  show (O₂.h "group" (recordBytes row record₀)).cut 0 64 = 0
  rw [q₃, if_neg differ]
  exact at_group record₀
theorem gid1 : (value g₂ (groupOf record₁)).gid = 1 := by
  show (O₂.h "group" (recordBytes row record₁)).cut 0 64 = 1
  rw [q₃, if_pos rfl]; rfl
theorem _root_.AllLive.Tie.Witness.sealBites : SealBites := by
  refine ⟨?_, tags, heads⟩
  let _ := calls φ₀ O₂
  have hX : Computes φ₀ O₂ := calls_compute φ₀ O₂
  obtain ⟨R, desk, ⟨M, -⟩, L, -⟩ := wraps φ₀ O₂ hX
  let i : row.Party := (0 : Fin 5)
  obtain ⟨pl, pp⟩ := parcelOf_parcelBytes (r := row) parcel₀
  obtain ⟨p, hp⟩ := holds_slice (parcelBytes parcel₀ ++ recordTag 0 1 0) (by
    rw [List.length_append, pl, recordTag, first_len]; decide)
  have hu : bytes (untagged p).val = parcelBytes parcel₀ := untagged_of hp (by rw [recordTag, first_len])
  have iv : (u16 (i.val + 1)).val = i.val + 1 := u16_val (by decide)
  have inner (rec : Record row) (f : Fits rec.toHead) (hi : rec.digests i = 0) : ∃ b w, (R row).signer w ⟨value g₂ (groupOf rec), i, 0, 0⟩ ∧
      party.Signer.load (arr 64#usize (seedOf i)) (u16 (i.val + 1)) b (untagged p) = ok (.Ok w) := by
    obtain ⟨b, hb⟩ := holds_slice (recordBytes row rec) (by rw [recordBytes_length]; decide)
    obtain ⟨res, e2, -, k⟩ := spec_imp_exists (M.load (arr 64#usize (seedOf i)) (u16 (i.val + 1)) b (untagged p))
    have k := k row row_mem rec f hb
    rw [dif_neg (by rw [iv]; decide), if_neg (not_not.2 ((bytes_length _).symm.trans (hu ▸ pl)))] at k
    simp only [iv, Nat.add_sub_cancel, Fin.eta, hu, pp] at k
    rw [show AllLive.Tie.run O₂ _ = some _ from load₂ rec i hi _] at k
    obtain ⟨w, rfl, hw, -⟩ := k
    exact ⟨b, w, hw, e2⟩
  obtain ⟨b, w, hw, e⟩ := inner record₀ fits₀ rfl
  obtain ⟨b', w', hw', e'⟩ := inner record₁ fits₀ rfl
  obtain ⟨out, eo, res, er, k⟩ := spec_imp_exists (L.load (arr 64#usize (seedOf i)) (u16 (i.val + 1)) b p)
  cases Result.ok_injective (e.symm.trans er)
  rw [k row row_mem _ hw, if_pos (by rw [hp, hu]; dsimp only; rw [gid0]; rfl)] at eo
  obtain ⟨out', eo', res', er', k'⟩ := spec_imp_exists (L.load (arr 64#usize (seedOf i)) (u16 (i.val + 1)) b' p)
  cases Result.ok_injective (e'.symm.trans er')
  rw [k' row row_mem _ hw', if_neg (by rw [hp, hu]; dsimp only; rw [gid1]; exact fun c => tags (List.append_cancel_left c))] at eo'
  exact ⟨φ₀, O₂, _, hX, _, _, b, b', p, ⟨_, eo⟩, ⟨_, e'⟩, eo'⟩
end AllLive.Tie.Witness.Sealed
