import Refine.Ogive.Statement.Keys
import Refine.Ogive.Proof.Bytes.Wipe
/-! # Descriptions as the proofs read them -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}

@[simp] theorem slice_val {T : Type} (w : alloc.vec.Vec T) : w.slice.val = w.val := rfl
variable (φ) in
structure IsDescription (x : describe.Description) (d : Description) : Prop where
  bytes : Same x.bytes d.bytes ∧ d.bytes.length < 2 ^ 16
  terms : IsTerms x.terms d.τ
  keys : Sames x.keys d.keys ∧ d.keys.length = d.τ.N ∧ ∀ k ∈ d.keys, k.length = 2592
  did : Rust.bytes x.did.val = d.did φ
omit X in
/-- The operator ? on a result that stands for s. -/
theorem try_gave {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Step β} (h : Gave P r s)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Step δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hk : ∀ a b, P a b → s = .ok b → f (.Continue a) ⦃ r => Gave Q r (g b) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ r => Gave Q r (s >>= g) ⦄ := by
  rcases h.cases with ⟨a, b, rfl, rfl, h⟩ | ⟨e, rfl, rfl⟩
  · simp only [branch_ok, bind_tc_ok]; exact hk a b h rfl
  · simp only [branch_err, bind_tc_ok, hb]; exact (spec_ok _).2 rfl
omit X in
theorem owned_at {l : List (alloc.vec.Vec U8)} {j : ℕ} (h : j < l.length) : (owned l)[j]! = bytes l[j].val := by
  simp [owned, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
omit X in
@[simp] theorem owned_len (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
omit X in
theorem owned_take {l : List (alloc.vec.Vec U8)} {j : ℕ} (h : j < l.length) : (owned l).take (j + 1) = (owned l).take j ++ [bytes l[j].val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]; simp [owned]
omit X in
theorem owned_push (l : List (alloc.vec.Vec U8)) (v) : owned (l ++ [v]) = owned l ++ [bytes v.val] := by simp [owned]
omit X in
theorem ascii_append (s t : String) : ascii (s ++ t) = ascii s ++ ascii t := by simp [ascii, String.toList_append]
omit X in
theorem slice_bytes (l : List U8) (a b : ℕ) : bytes (l.slice a b) = part (bytes l) a (b - a) := by rw [slice_part, bytes_part]
end Refine.Ogive
