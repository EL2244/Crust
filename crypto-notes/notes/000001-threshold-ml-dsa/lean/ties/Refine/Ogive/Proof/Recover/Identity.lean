import Refine.Ogive.Proof.Recover.Base
import Refine.Ogive.Proof.Bytes.Frame
import Refine.Ogive.Proof.Sets.Parts
/-! # Identity keys and the bytes of a description -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}

theorem identity_seed_spec (hX : Computes φ) (s) :
    describe.identity_seed s ⦃ k => fix 32 (bytes k.val) = identitySeed φ (bytes s.val) ⦄ := by
  unfold describe.identity_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_lit hX "identity") fun f h => spec_bind (part_spec hX h _) fun f h1 => spec_mono (secret_spec hX h1 _) fun a e => ?_
  rw [e, to_slice_val]; rfl
theorem description_id_spec (hX : Computes φ) (b : Slice U8) :
    describe.description_id b ⦃ r => bytes r.val = φ.HK "description" [bytes b.val] ⦄ := by
  unfold describe.description_id
  simp only [lift, bind_tc_ok]
  exact spec_bind (hk_lit hX "description") fun f h => spec_bind (part_spec hX h _) fun f h1 => spec_mono (public_spec hX h1 _) fun a e => e
theorem identity_key_spec (hX : Computes φ) (seed) :
    describe.identity_key seed ⦃ r => Gave Same r (identityKey φ (bytes seed.val)) ⦄ := by
  unfold describe.identity_key
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => ?_
  have z : bytes (Array.repeat 32#usize 0#u8).to_slice.val = zeros 32 := by rw [to_slice_val, Array.repeat_val]; exact bytes_zeros _
  rw [z, to_slice_val] at hb
  simp only [identityKey]
  split
  · next c => rw [need_neg (by simpa [c] using hb)]; exact (spec_ok _).2 rfl
  next c =>
  rw [need_pos (by simpa [c] using hb)]
  refine spec_bind (identity_seed_spec hX seed) fun w hw => spec_bind (identity_spec hX w) fun vk hv => ?_
  rw [hw] at hv
  have l := congrArg List.length hv
  have k := consts.2.2.2.2.2.2.2.2.2.1
  by_cases m : φ.rime.made (identitySeed φ (bytes seed.val)) = true
  · rw [if_pos m] at hv l
    rw [List.length_ofFn, bytes_length] at l
    rw [if_pos (UScalar.eq_of_val_eq (by rw [k, vec_len_val, l])), step_ok, need_pos m]
    exact (spec_ok _).2 hv
  · rw [if_neg m] at l
    rw [if_neg fun q => by have := congrArg UScalar.val q; simp [k] at this l; simp [l] at this, step_ok, need_neg m]
    exact (spec_ok _).2 rfl
/-- The context of a signature under an identity key. -/
theorem context_spec (c : Slice U8) (t : String) (hc : bytes c.val = ascii t) (hl : t.length ≤ 64) :
    pack.join (Array.make 12#usize [114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8]).to_slice c
    ⦃ v => bytes v.deref.val = ascii ("rime/keygen/" ++ t) ∧ v.deref.length < 256 ⦄ := by
  have := usize_big
  have l : c.val.length ≤ 64 := by rw [← bytes_length, hc, Rime.Tie.ascii_length]; exact hl
  refine spec_mono (join_spec _ c (by simp [Slice.length]; omega)) fun v e => ?_
  refine ⟨?_, by simp [Slice.length, e]; omega⟩
  rw [deref_val, e, bytes_append, hc, ascii_append]; congr 1
theorem identity_sign_spec (hX : Computes φ) (seed) (nm : String) (context msg : Slice U8) (rnd) (h : bytes context.val = ascii nm)
    (hl : nm.length ≤ 64) : describe.identity_sign seed context msg rnd ⦃ r =>
      Gave Same r (identitySign φ (bytes seed.val) nm (bytes msg.val) (bytes rnd.val)) ∧ ∀ s, r = .Ok s → s.val.length = 4627 ⦄ := by
  unfold describe.identity_sign
  simp only [lift, bind_tc_ok]
  refine spec_bind (identity_seed_spec hX seed) fun w hw => spec_bind (context_spec context nm h hl) fun v ⟨hv, lv⟩ => ?_
  refine spec_bind (sign_spec hX w _ msg rnd lv) fun o e => ?_
  rw [hw, hv] at e
  rw [identitySign, show (fun x : Rime.B 4627 => x.bytes) = List.ofFn from rfl, ← e]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, by simp⟩
  | some sig =>
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    rintro s ⟨rfl⟩
    obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 e.symm
    have := congrArg List.length e
    rw [List.length_ofFn, bytes_length] at this
    exact this.symm
theorem identity_verify_spec (hX : Computes φ) {d : Description} {j : ℕ} (nm : String) (vk context msg sig : Slice U8)
    (hv : bytes vk.val = d.keys[j - 1]! ∧ vk.val.length = 2592) (h : bytes context.val = ascii nm) (hl : nm.length ≤ 64) :
    describe.identity_verify vk context msg sig ⦃ r => r = true ↔ d.Signed φ j nm (bytes msg.val) (bytes sig.val) ⦄ := by
  unfold describe.identity_verify
  simp only [lift, bind_tc_ok]
  refine spec_bind (context_spec context nm h hl) fun v ⟨e, _⟩ => spec_mono (verify_spec hX _ _ _ _) fun r hr => ?_
  rw [hr, e, hv.1, Description.Signed, bytes_length]
  exact and_iff_right hv.2
theorem description_key_spec {x d} (h : IsDescription φ x d) (j : U16) (hj : j.val ∈ d.τ.parties) :
    describe.Description.key x j ⦃ r => bytes r.val = d.keys[j.val - 1]! ∧ r.val.length = 2592 ⦄ := by
  have hj : 1 ≤ j.val ∧ j.val < 1 + d.τ.N := by simpa [Terms.parties, List.mem_range'_1] using hj
  obtain ⟨k1, k2, k3⟩ := h.keys
  have l : x.keys.val.length = d.τ.N := by rw [← k2, ← k1, owned_len]
  unfold describe.Description.key
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have hi : i.val = j.val - 1 := by simpa using hi
  step as ⟨v, hv⟩
  have e : bytes v.val = d.keys[j.val - 1]! := by rw [← k1, ← hi, owned_at (by omega), hv]
  rw [deref_val]
  refine ⟨e, ?_⟩
  rw [← bytes_length, e, getElem!_pos d.keys _ (by omega)]
  exact k3 _ (List.getElem_mem _)
theorem describe_loop_spec (keys : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec U8)
    (h : out.length + (owned keys.val).flatten.length ≤ Usize.max) :
    describe.describe_loop ⟨0#usize, keys.len⟩ keys out ⦃ r => bytes r.val = bytes out.val ++ (owned keys.val).flatten ⦄ := by
  unfold describe.describe_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ ((owned keys.val).take k).flatten)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < keys.val.length := by simpa using hj
    have t := owned_take hj
    have le : ((owned keys.val).take (j.val + 1)).flatten.length ≤ (owned keys.val).flatten.length :=
      (List.Sublist.flatten (List.take_sublist _ _)).length_le
    have lr := congrArg List.length hr
    rw [t] at le
    simp only [List.flatten_append, List.length_append, List.flatten_singleton, bytes_length] at le lr
    unfold describe.describe_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    have hv : v = keys.val[j.val] := by rw [hv]
    have h : out.val.length + (owned keys.val).flatten.length ≤ Usize.max := h
    refine spec_bind (extend_spec r _ (by rw [deref_val, hv]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, bytes_append, hr, t, deref_val, hv]; simp
  · intro it it' r e hr
    unfold describe.describe_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hr
theorem whole_spec (keys : Slice (alloc.vec.Vec U8)) : describe.whole keys ⦃ b => (b = true ↔ ∀ k ∈ owned keys.val, k.length = 2592) ⦄ := by
  have k := consts.2.2.2.2.2.2.2.2.2.1
  unfold describe.whole describe.whole_loop
  refine spec_mono (all_loop _ (fun j => ((owned keys.val)[j]!).length = 2592) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro j it it' b _ hj e
    have hj : j.val < keys.val.length := by simpa using hj
    simp only [describe.whole_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [owned_at hj, bytes_length, ← hv]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, k, vec_len_val]
  · intro it it' b e; simp only [describe.whole_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [h]
    simp only [true_and, List.forall_mem_iff_forall_getElem]
    refine ⟨fun q j hj => ?_, fun q j _ hj => ?_⟩
    · rw [← getElem!_pos (owned keys.val) j hj]; exact q j (by simp) (by simpa using hj)
    · rw [getElem!_pos (owned keys.val) j (by simpa using hj)]; exact q _ _
omit X in
theorem le_cast (n : Usize) : le 1 n.val = [byte (UScalar.cast .U8 n)] := by
  refine congrArg (fun x => [x]) (Fin.ext ?_)
  simp [UScalar.cast_val_eq, UScalarTy.numBits]
omit X in
theorem flatten_even {n : ℕ} {l : List Bytes} (h : ∀ k ∈ l, k.length = n) : l.flatten.length = n * l.length := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.flatten_cons, List.length_append, ih fun k m => h k (by simp [m]), h k (by simp), List.length_cons]; ring
theorem describe_spec (f) {x ρ} (T : U8) (team : U16) (title : Slice U8) (keys : Slice (alloc.vec.Vec U8)) (h : IsRow x ρ) :
    describe.describe f x T team title keys ⦃ r => Same r (written (form f) ρ T.val team.val (bytes title.val) (owned keys.val)) ⦄ := by
  have := usize_big
  unfold describe.describe written
  dsimp only
  rw [bytes_length, owned_len]
  by_cases c1 : title.len > 255#usize
  · rw [if_pos c1, if_neg fun c => by scalar_tac]; exact (spec_ok _).2 rfl
  by_cases c2 : keys.len > 255#usize
  · rw [if_neg c1, if_pos c2, if_neg fun c => by scalar_tac]; exact (spec_ok _).2 rfl
  rw [if_neg c1, if_neg c2]
  refine spec_bind (whole_spec keys) fun a ha => ?_
  by_cases c3 : a = true
  swap
  · rw [if_neg c3, if_neg fun c => c3 (ha.2 c.2.2)]; exact (spec_ok _).2 rfl
  have l1 : title.val.length < 256 := by scalar_tac
  have l2 : keys.val.length < 256 := by scalar_tac
  have fl := flatten_even (ha.1 c3)
  rw [owned_len] at fl
  rw [if_pos c3, if_pos ⟨l1, l2, ha.1 c3⟩]
  refine spec_bind (Pₘ := fun z : U8 => z.val = (form f).byte) (by cases f <;> exact (spec_ok _).2 rfl) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (join_spec _ _ (by simp [Slice.length]; omega)) fun v hv => ?_
  refine spec_bind (join_spec _ _ (by simp [Slice.length, hv]; omega)) fun o ho => ?_
  refine spec_mono (describe_loop_spec keys o (by simp only [alloc.vec.Vec.length, fl, ho, deref_val, hv]; simp; omega)) fun r hr => ?_
  have s : le 1 3 = [byte describe.VERSION] := by simp [describe.VERSION]; rfl
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [Same, hr, ← hb, ← h.fields.1, show keys.val.length = keys.len.val by simp, show title.val.length = title.len.val by simp, s,
    le_cast, le_cast, le_one, le_one, le_one, ← u16_to_le, ho, deref_val, hv]
  simp
end Refine.Ogive
