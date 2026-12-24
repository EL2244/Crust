import Refine.MoulinUnaided.Statement.Suite
import Refine.MoulinUnaided.Proof.Bytes
/-! # A suite on the code's bytes exists -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common Common.Channels _root_.Moulin _root_.MoulinUnaided Classical

/-- A byte, with exclusive or as its sum. -/
structure Octet where (val : Fin 256)
namespace Octet
def plus (a b : Octet) : Octet := ⟨.ofNat 256 (a.val.val ^^^ b.val.val)⟩
theorem plus_val (a b : Octet) : (plus a b).val.val = a.val.val ^^^ b.val.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.val.isLt b.val.isLt)
theorem ext' {a b : Octet} (h : a.val.val = b.val.val) : a = b := by cases a; cases b; congr 1; exact Fin.ext h
instance : AddCommGroup Octet where
  add := plus
  zero := ⟨0⟩
  neg a := a
  nsmul := @nsmulRec _ ⟨⟨0⟩⟩ ⟨plus⟩
  zsmul := @zsmulRec _ ⟨⟨0⟩⟩ ⟨plus⟩ ⟨id⟩ (@nsmulRec _ ⟨⟨0⟩⟩ ⟨plus⟩)
  add_assoc a b c := ext' (show (plus (plus a b) c).val.val = (plus a (plus b c)).val.val by simp only [plus_val, Nat.xor_assoc])
  zero_add a := ext' ((plus_val _ _).trans (Nat.zero_xor _))
  add_zero a := ext' ((plus_val _ _).trans (Nat.xor_zero _))
  neg_add_cancel a := ext' ((plus_val _ _).trans (Nat.xor_self _))
  add_comm a b := ext' ((plus_val _ _).trans ((Nat.xor_comm _ _).trans (plus_val _ _).symm))
instance : Fintype Octet := .ofEquiv (Fin 256) ⟨mk, val, fun _ => rfl, fun _ => rfl⟩
end Octet
/-- The bytes of 17 octets, and back. -/
def octets (x : Fin 17 → Octet) : Bytes := List.ofFn fun i => (x i).val
def ofBytes (y : Bytes) : Fin 17 → Octet := fun i => ⟨y.getD i 0⟩
theorem ofFn_getD {n : ℕ} {y : Bytes} (h : y.length = n) : (List.ofFn fun i : Fin n => y.getD i 0) = y :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by simp [h2]
theorem octets_ofBytes {y : Bytes} (h : y.length = 17) : octets (ofBytes y) = y := ofFn_getD h
theorem octets_add (a b : Fin 17 → Octet) : octets (a + b) = xor (octets a) (octets b) :=
  List.ext_getElem (by simp [octets, xor]) fun i h1 h2 => by
    simp only [octets, xor, List.getElem_zipWith, List.getElem_ofFn]; rfl
theorem share_length (δ : F) : (packMod (List.ofFn (coords δ))).length = 17 := by simp [packMod, bitsOf_P]

/-- The rounds whose values are written onto all of F_P^count. -/
abbrev Onto := {s : Seen // Function.Surjective s.write}
def title (s : Seen) {A R : Type} : Label A (Fin 17 → Octet) R → String | .opening _ => s.opens | _ => s.commits
def said : Label (Fin 64 → Fin 256) (Fin 17 → Octet) (Fin 64 → Fin 256) → Bytes
  | .commitment c => List.ofFn c.1 ++ octets c.2 | .opening r => List.ofFn r | _ => []
@[reducible] def suite (O : Calls) (see : rounds.At → ℕ → Onto) : Suite rounds where
  KN := Unit
  W := Fin 17 → Octet
  Dig := Onto
  K := Fin 32 → Fin 256
  Tag := Fin 32 → Fin 256
  Rnd := Fin 64 → Fin 256
  Fp := Fin 64 → Fin 256
  keyOf _ := ()
  enc δ := ofBytes (packMod (List.ofFn (coords δ)))
  dec x := if Fits [.mod P 3] (octets x) then some (coords.symm fun a => (readMod P (octets x)).getD a 0) else none
  dec_enc δ := by
    rw [octets_ofBytes (share_length δ), if_pos (by simpa using fits_pack (List.ofFn (coords δ))), read_pack count_P]
    exact congrArg some (coords.symm_apply_eq.2 (funext fun a => by simp [-List.ofFn_succ]))
  digest v := see v.1 v.2.length
  F k x := let s := x.2.2.2.1; let ids := [s.number x.2.1, s.number x.2.2.1]
    (Function.surjInv x.2.2.2.2 (filled P s.count (O.prf (List.ofFn k) (purpose s.label) (ids ++ s.input))),
      coords.symm (filled P 3 (O.prf (List.ofFn k) (purpose "check") (ids ++ [s.dg]))),
      fun i => O.prf (List.ofFn k) (purpose "echo") [ascii (title s x.1), s.number x.2.1, s.number x.2.2.1, s.dg, said x.1] i)
def built (O : Calls) (see) (context : ℕ × ℕ → Bytes × String × (ℕ → Bytes)) : Built O (suite O see) where
  key := List.ofFn
  seen := Subtype.val
  tag := List.ofFn
  rnd := List.ofFn
  fp := List.ofFn
  w := octets
  context := context
  tag_inj := List.ofFn_injective
  fp_inj := List.ofFn_injective
  fp_len _ := List.length_ofFn
  w_len _ := List.length_ofFn
  add := octets_add
  sub a b := by rw [sub_eq_add_neg, add_comm]; exact octets_add b a
  enc δ := octets_ofBytes (share_length δ)
  dec _ := rfl
  pad _ _ _ d := Function.surjInv_eq d.2 _
  check _ _ _ _ := coords.apply_symm_apply _
  commitment _ _ _ _ _ := rfl
  opening _ _ _ _ _ := rfl
theorem hasSuite : HasSuite := fun O see context h => ⟨suite O fun a n => ⟨see a n, h a n⟩, built O _ context, fun _ => rfl, rfl,
  ⟨fun c j r => let v := veil O (context c).1 ((context c).2.2 j) (ascii (context c).2.1) (List.ofFn r) 17
    (fun i => v.1.getD i 0, ofBytes v.2), fun _ _ _ =>
    Prod.ext (ofFn_getD (by simp [veil, Stream.first])) (octets_ofBytes (by simp [veil, Stream.first]))⟩,
  fun y hy => ⟨fun i => y.getD i 0, ofFn_getD hy⟩, fun y hy => ⟨fun i => y.getD i 0, ofFn_getD hy⟩,
  fun y hy => ⟨fun i => y.getD i 0, ofFn_getD hy⟩, fun y hy => ⟨fun i => y.getD i 0, ofFn_getD hy⟩, fun y hy => ⟨ofBytes y, octets_ofBytes hy⟩⟩
end Refine.MoulinUnaided.Wire
