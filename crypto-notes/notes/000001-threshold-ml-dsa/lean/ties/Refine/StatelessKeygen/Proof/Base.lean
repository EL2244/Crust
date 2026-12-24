import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.Ext
import Rust.Std.Spec
import Refine.StatelessKeygen.Statement.Values
import Refine.Stateless.Proof.Code
import Refine.Stateless.Proof.LinkRead
import Refine.Stateless.Proof.LinkSeal
/-! # Codes, oracle calls under named purposes, and the form of lemmas on readers -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii)

theorem parties : params.PARTIES.val = 4 := by unfold params.PARTIES; rfl
theorem parties_eq : params.PARTIES = 4#usize := by unfold params.PARTIES; rfl
theorem big64 (w : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have : Usize.numBits = 64 := by simpa [Usize.numBits, UScalarTy.numBits, Words64] using w
  simp [Usize.max, this]

/-! ## Codes -/

@[step] theorem code_new_spec : bytes.Code.new ⦃ c => c.bytes.val = [] ⦄ := by
  simp [bytes.Code.new, alloc.vec.Vec.with_capacity]
@[step] theorem code_with_room_spec (n : Usize) : bytes.Code.with_room n ⦃ c => c.bytes.val = [] ⦄ := by
  simp [bytes.Code.with_room, alloc.vec.Vec.with_capacity]
@[step] theorem code_number_spec (c : bytes.Code) (x : U32) (h : c.bytes.val.length + 4 ≤ Usize.max) :
    bytes.Code.number c x ⦃ r => bytes r.bytes.val = bytes c.bytes.val ++ n4 x.val ∧
      r.bytes.val.length = c.bytes.val.length + 4 ⦄ := by
  unfold bytes.Code.number
  step as ⟨v, e⟩
  exact ⟨e, by simpa using congrArg List.length e⟩
@[step] theorem code_fixed_spec (c : bytes.Code) (d : Slice U8) (h : c.bytes.val.length + d.val.length ≤ Usize.max) :
    bytes.Code.fixed c d ⦃ r => bytes r.bytes.val = bytes c.bytes.val ++ bytes d.val ∧
      r.bytes.val.length = c.bytes.val.length + d.val.length ⦄ := by
  unfold bytes.Code.fixed
  step as ⟨v, e⟩
  exact ⟨e, by simpa using congrArg List.length e⟩
@[step] theorem code_string_spec (c : bytes.Code) (d : Slice U8) (h : c.bytes.val.length + 8 + d.val.length ≤ Usize.max) :
    bytes.Code.string c d ⦃ r => bytes r.bytes.val = bytes c.bytes.val ++ str8 (bytes d.val) ∧
      r.bytes.val.length = c.bytes.val.length + 8 + d.val.length ⦄ := by
  unfold bytes.Code.string
  step as ⟨v, e⟩
  refine ⟨by simp [e, str8], ?_⟩
  have := congrArg List.length e
  simp at this; omega

/-! ## Oracle calls. The purpose is named after the call: e s (by rw [ep]; rfl) gives the value under the purpose s. -/

section
variable [Outside] {C : Calls} (law : Laws C)
include law
theorem view_spec (p x : Slice U8) (hp : p.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    oracle.view p x ⦃ r => ∀ s, bytes p.val = ascii s → bytes r.val = C.G s (bytes x.val) ⦄ :=
  spec_mono (law.view p x hp hx) fun _ e _ h => by rw [e, h]; rfl
theorem view_at_spec (v : U32) (p x : Slice U8) (hp : p.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    oracle.view_at v p x ⦃ r => ∀ s, bytes p.val = ascii s → bytes r.val = C.Gat v.val s (bytes x.val) ⦄ :=
  spec_mono (law.viewAt v p x hp hx) fun _ e _ h => by rw [e, h]; rfl
theorem mac_spec (k) (p x : Slice U8) (hp : p.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    oracle.mac k p x ⦃ r => ∀ s, bytes p.val = ascii s → bytes r.val = C.M (bytes k.val) s (bytes x.val) ⦄ :=
  spec_mono (law.mac k p x hp hx) fun _ e _ h => by rw [e, h]; rfl
theorem derive_spec (k) (p x : Slice U8) (hp : p.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    oracle.derive k p x ⦃ r => ∀ s, bytes p.val = ascii s → bytes r.val = C.key (bytes k.val) s (bytes x.val) ⦄ :=
  spec_mono (law.derive k p x hp hx) fun _ e _ h => by rw [e, h]; rfl
theorem prf_spec (k) (p x : Slice U8) (hp : p.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    oracle.prf k p x ⦃ r => ∀ s, bytes p.val = ascii s → Mldsa.Gives r (C.F (bytes k.val) s (bytes x.val)) 0 ⦄ :=
  spec_mono (law.prf k p x hp hx) fun _ e _ h => by rw [h] at e; exact e
end
@[simp] theorem Calls.Gat_length (C : Calls) (v p x) : (C.Gat v p x).length = 64 := by simp [Calls.Gat]
@[simp] theorem Calls.G_length (C : Calls) (p x) : (C.G p x).length = 64 := by simp [Calls.G]
@[simp] theorem Calls.M_length (C : Calls) (k p x) : (C.M k p x).length = 32 := by simp [Calls.M]
@[simp] theorem Calls.key_length (C : Calls) (k p x) : (C.key k p x).length = 32 := by simp [Calls.key, Mldsa.read]

/-! ## Values -/

@[simp] theorem vals_length (l : List U32) : (vals l).length = l.length := by simp [vals]
@[simp] theorem first_length {α : Type} (n : ℕ) (f : ℕ → α) : (first n f).length = n := by simp [first]
@[simp] theorem four_length {α : Type} (f : ℕ → α) : (four f).length = 4 := by simp [four]
theorem Has.length {n l f} (h : Has n l f) : l.length = n := by simpa using congrArg List.length h.2
theorem val_cast {x : U32} (h : x.val < q) : ((x.val : Fq)).val = x.val := ZMod.val_cast_of_lt h
theorem vals_inj {a b : List U32} (ha : Low a) (hb : Low b) : vals a = vals b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have l : a.length = b.length := by simpa using congrArg List.length e
  refine List.ext_getElem l fun i h1 h2 => ?_
  have := congrArg (fun x : List Fq => (x[i]?.map (·.val))) e
  simp only [vals, List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some,
    val_cast (ha _ (List.getElem_mem h1)), val_cast (hb _ (List.getElem_mem h2)), Option.some.injEq] at this
  exact UScalar.eq_of_val_eq this

/-! ## Readers -/

/-- The bytes that a reader has not taken. -/
def rest (r : bytes.Reader) : Bytes := (bytes r.bytes.val).drop r.at.val
/-- The reader's place lies within its bytes. -/
def Inside (r : bytes.Reader) : Prop := r.at.val ≤ r.bytes.val.length
/-- A call on the reader r gave y and left r', as the specification's reader p does. -/
def Parses {α β : Type} (p : Reads β) (abs : α → β) (good : α → Prop) (r : bytes.Reader)
    (y : core.result.Result α Abort) (r' : bytes.Reader) : Prop :=
  r'.bytes = r.bytes ∧ Inside r' ∧ match y with
    | .Ok a => p (rest r) = some (abs a, rest r') ∧ good a
    | .Err e => e = .Malformed ∧ p (rest r) = none

end Refine.StatelessKeygen
