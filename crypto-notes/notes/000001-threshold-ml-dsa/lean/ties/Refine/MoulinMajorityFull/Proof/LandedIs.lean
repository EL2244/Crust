import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Rust.MoulinMajorityFull.Types.LinkReceived
open Common _root_.Rust MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games
variable {G : Setup}

structure LandedAt (x : Received) (t : MoulinMajority.Task G) (n : ℕ) (kept : Bool) (fs : List (MoulinMajority.Field G))
    (common private' : Bytes) : Prop where
  (group : QuorumIs x.quorum.val t)
  (small : Small t)
  (ok : t.Ok)
  (gok : G.Ok)
  (fields : List.Forall₂ (FieldIs t n kept) x.fields.val fs)
  (bytesC : bytes x.reply.common.val.val = common)
  (bytesP : bytes x.reply.private.val = private')
  (held : fs.length ≤ x.held.val.length)
  (short : 8 * common.length + 64 ≤ Usize.max ∧ 8 * private'.length + 64 ≤ Usize.max)
  (vecs : ∀ c ∈ x.fields.val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length + 32) ≤ Usize.max)

structure LandedIs (x : Received) (t : MoulinMajority.Task G) (n : ℕ) (kept : Bool) (fs : List (MoulinMajority.Field G))
    (common private' : Bytes) : Prop extends LandedAt x t n kept fs common private' where
  (plain : Field.packed 11 ∉ fs)

def CommonFitsAt (t : MoulinMajority.Task G) (fs : List (MoulinMajority.Field G)) (common : Bytes) : Prop := formsSize (formsOf (commonAt t) fs) = common.length
def CommonFits (t : MoulinMajority.Task G) (fs : List (MoulinMajority.Field G)) (common : Bytes) : Prop := formsSize (formsOf (·.common t) fs) = common.length
def PrivateFits (t : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G)) (private' : Bytes) : Prop :=
  formsSize (formsOf (privateForms t j) fs) = private'.length
def receivedOf (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (piece : Bytes) : Bytes :=
  match f with | .batched .. => piece.take (f.piece t).1.size | _ => piece

variable {x : Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}

theorem formsSize_take_succ (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (j : ℕ) (hj : j < fs.length) :
    formsSize (formsOf φ (fs.take (j + 1))) = formsSize (formsOf φ (fs.take j)) + formsSize (φ fs[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [formsOf, Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    formsSize_append]

theorem formsSize_take_le (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (j : ℕ) :
    formsSize (formsOf φ (fs.take j)) ≤ formsSize (formsOf φ fs) := by
  unfold formsOf
  conv_rhs => rw [← List.take_append_drop j fs]
  rw [List.flatMap_append, formsSize_append]; omega

theorem fieldForms_eq (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) :
    fieldForms φ fs i = φ fs[i] := by
  simp [fieldForms, List.getElem?_eq_getElem hi]

theorem party_of {t : MoulinMajority.Task G} {p : ℕ} {j : Party G} (hj : (allParties t)[p]? = some j) :
    ∃ hp : p < (allParties t).length, (allParties t)[p] = j := List.getElem?_eq_some_iff.1 hj

theorem bytesOf_length (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) (d : Bytes)
    (hd : formsSize (formsOf φ fs) = d.length) : (bytesOf φ fs i d).length = formsSize (φ fs[i]) := by
  have e := formsSize_take_succ φ fs i hi
  have le := formsSize_take_le φ fs (i + 1)
  simp only [bytesOf, fieldForms_eq _ _ _ hi, List.length_take, List.length_drop]
  omega

theorem LandedAt.vecs_two {x : Received} {t : MoulinMajority.Task G} {n kept fs common private'}
    (h : LandedAt x t n kept fs common private') {c : wire.Field} (hc : c ∈ x.fields.val) :
    (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max ∧
      (allParties t).length * (c.entry.val.length + 32) ≤ Usize.max :=
  ⟨le_trans (Nat.mul_le_mul_left _ (by omega)) (h.vecs c hc), le_trans (Nat.mul_le_mul_left _ (by omega)) (h.vecs c hc)⟩
theorem CommonFits.at (hc : CommonFits t fs common) (h : Field.packed 11 ∉ fs) : CommonFitsAt t fs common :=
  (congrArg formsSize (flatMap_commonAt h)).trans hc
theorem bytesOf_commonAt (h : Field.packed 11 ∉ fs) (i : ℕ) (d : Bytes) : bytesOf (commonAt t) fs i d = bytesOf (·.common t) fs i d := by
  have e : fieldForms (commonAt t) fs i = fieldForms (·.common t) fs i := by
    unfold fieldForms
    cases g : fs[i]? with
    | none => rfl
    | some f => exact commonAt_eq fun x => h (x ▸ List.mem_of_getElem? g)
  rw [bytesOf, bytesOf, e, formsOf, formsOf, flatMap_commonAt fun m => h (List.mem_of_mem_take m)]
end Refine.MoulinMajorityFull
