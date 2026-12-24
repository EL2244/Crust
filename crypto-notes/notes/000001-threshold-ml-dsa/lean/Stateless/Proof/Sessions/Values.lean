import Stateless.Proof.Sessions.Defs
/-! # The values that honest parties read, with two checks of a corrupt party's claims

Both take the true values of every attempt. They differ in how an honest verifier checks a claim of the corrupt
party `J` under a tag.

* `realValues` checks it under keys `χ`, as in the game once the tag keys are written as `χ` beside the tags that `J`
  holds (one-time pads of the rest).
* `simValues` takes it only if it is true and its tag is the one that `J` forms from the tags that it holds, as the
  simulator does. It reads no `χ`.
* A false claim that a step checks is kept as a record (`recOf`). The two checks differ on a step only if that record
  passes under `χ`. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-- The keys `χ` under which the prover `J` proves to each verifier. -/
abbrev Chi := Party → Poly → Fin 9 → Fin 256 → Fq
/-- `χ_p v` for one key. -/
def chiApply (χ : Poly → Fin 9 → Fin 256 → Fq) (p : Poly) (v : Fin 256 → Fq) : Tag := fun r => ∑ k, χ p r k * v k

section Values
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces) (n : Named)
  (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag)

/-- The tag that `J` forms for the verifier `W` from the tags that it holds, for a claim on `ps` of item `i` under the
challenge `c`. -/
def heldSum (W : Party) (l : Dig) (i : Item) (c : Fin 256 → ℤ) (ps : Finset Poly) : Tag :=
  ∑ p ∈ ps, (Hd l W (maskAt i p) p + ∑ k, (c k : Fq) • U W p k)

/-- The true values, where an honest verifier takes a claim of `J` only if it is true and its tag is the one that `J`
forms from the tags that it holds. -/
def simValues (mu : Bytes) : Values :=
  let V := trueValues H A s key F n.tagKey mu
  { V with ok := fun P W i cl => if P = J then (∀ p ∈ cl.ps, cl.val p = V.part W i p) ∧
      cl.tag = heldSum U Hd W (label mu) i (cOf H mu (V.w1 i)) cl.ps else V.ok P W i cl }

/-- The true values, where an honest verifier checks a claim of `J` under the keys `χ`. -/
def realValues (χ : Chi) (mu : Bytes) : Values :=
  let V := trueValues H A s key F n.tagKey mu
  { V with ok := fun P W i cl => if P = J then cl.tag = heldSum U Hd W (label mu) i (cOf H mu (V.w1 i)) cl.ps +
      ∑ p ∈ cl.ps, chiApply (χ W) p (cl.val p - V.part W i p) else V.ok P W i cl }
end Values

/-! ## Records of false claims -/

/-- A claim of `J` to the verifier `W`: the claimed polynomials, the error of the claimed values against the true ones,
and the gap between the claimed tag and the one that `J` forms from the tags that it holds. -/
structure Rec where (W : Party) (ps : Finset Poly) (err : Polys) (gap : Tag)
/-- The record's claim passes its check under `χ`. -/
def Rec.Passes (χ : Chi) (r : Rec) : Prop := ∑ p ∈ r.ps, chiApply (χ r.W) p (r.err p) = r.gap

section Records
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (s : Pair) (J : Party) (key : Party → KeyPiece)
  (F : Pieces) (n : Named) (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag)

/-- The record of a claim `cl` of `J` to `W` on item `i` of `μ`. -/
def recOfClaim (mu : Bytes) (W : Party) (i : Item) (cl : Claim) : Rec :=
  let V := simValues H A s J key F n U Hd mu
  ⟨W, cl.ps, cl.val - V.part W i, cl.tag - heldSum U Hd W (label mu) i (cOf H mu (V.w1 i)) cl.ps⟩
/-- The claim is false: it differs from the true value on a claimed polynomial. -/
def FalseClaim (mu : Bytes) (W : Party) (i : Item) (cl : Claim) : Prop :=
  ∃ p ∈ cl.ps, cl.val p ≠ (simValues H A s J key F n U Hd mu).part W i p
/-- The claims of `J` that a step checks: at step 7 those of step 6 on the listed attempts, at step 8 those of step 7 up
to the first that opens, at step 9 those of step 6 and those of step 8 on the attempts that pass, and in a check of tags
each listed claim that the simulator's check takes all claims before. Each is given with its verifier and item. -/
def Checked : Ask → Party → Item → Claim → Prop
  | .step7 S m6, W, i, cl => S.E₂ = J ∧ W = S.E₁ ∧ S.Lists i ∧ m6 i = some cl
  | .step8 S m7, W, i, cl => S.E₁ = J ∧ W = S.E₂ ∧ UpTo S (Opens m7) i ∧ m7 i = some cl
  | .step9 S m6 m8, W, i, cl => S.E₂ = J ∧ W = S.E₁ ∧
      ((S.Lists i ∧ m6 i = some cl) ∨
        (UpTo S (Pass7 H pk t (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m6) i ∧
          Pass7 H pk t (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m6 i ∧ ∃ e ∈ m8 i, e.1 = cl))
  | .check S V l, W, i, cl => S.other V = J ∧ W = V ∧ ∃ pre post, l = pre ++ (i, cl) :: post ∧ S.Lists i ∧
      ∀ x ∈ pre, S.Lists x.1 ∧ (simValues H A s J key F n U Hd (muOf H pk S.msg)).ok J V x.1 x.2
  | _, _, _, _ => False
/-- The message of a request. -/
def Ask.msg : Ask → Bytes
  | .nonces S | .attempts S | .step6 S | .step7 S _ | .step8 S _ | .step9 S _ _ | .check S _ _ => S.msg
/-- The record of one false claim that the step checks, if there is one. -/
def recOf (x : Ask) : Option Rec :=
  let mu := muOf H pk x.msg
  if h : ∃ W i cl, Checked H A pk t s J key F n U Hd x W i cl ∧ FalseClaim H A s J key F n U Hd mu W i cl then
    some (recOfClaim H A s J key F n U Hd mu (choose h) (choose (choose_spec h)) (choose (choose_spec (choose_spec h))))
  else none
end Records
end Stateless.Sessions
