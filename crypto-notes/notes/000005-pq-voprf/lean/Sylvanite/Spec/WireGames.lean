import Sylvanite.Spec.BytesGames
import Sylvanite.Spec.Encode
/-!
The honest parties on byte strings, and the one-more unforgeability game in which keys, tags, inputs, requests and
responses are byte strings and outputs keep their type. A party refuses a string that is not an encoding.
-/
open ENNReal
namespace Sylvanite
open Function (partialInv)

abbrev Bytes := List Byte

/-- How the messages of a suite are written. -/
structure Suite.Codec (S : Suite) where
  tag : S.H.Tag → Bytes
  input : S.H.Input → Bytes
  pk : PubKey S.H × S.pk.Proof → Bytes
  req : S.Request → Bytes
  resp : S.Response → Bytes

def Suite.Codec.inputs {S : Suite} (W : S.Codec) (xs : S.Inputs) : List Bytes :=
  List.ofFn fun i => W.input (xs i)

/-- The encodings of SPEC 9, for proofs written by `wcl` and `wpk`. -/
noncomputable def Consts.codec {P : Params} (C : Consts P) (N : Proofs P C.hashes)
    (wcl : N.cl.Proof → List Word) (wpk : N.pk.Proof → List Word) : (C.suite N).Codec where
  tag t := t.1.1
  input x := x.1
  pk k := C.encPk k.1 (wpk k.2)
  req r := Consts.encRequest r.ct (wcl r.π)
  resp := C.encResponse N

namespace Seeding
open Suite Bridge
variable {S : Suite} (Z : Seeding S) (W : S.Codec)

/-! ### The parties -/

noncomputable def wValidate (pk : Bytes) : Z.M (Option S.ClientKey) :=
  match partialInv W.pk pk with
  | some k => Z.lift (S.checkKey k.1 k.2)
  | none => pure none

/-- Blind, with the number of attempts made. -/
noncomputable def wBlind (ck : S.ClientKey) (info : Bytes) (inputs : List Bytes) (rnd : Z.Sd) :
    Z.M (ℕ × Option (Bytes × S.ClientState)) :=
  match partialInv W.tag info, partialInv W.inputs inputs with
  | some t, some xs => (fun r => (r.1, r.2.map fun o => (W.req o.1, o.2))) <$> Z.blindN ck t xs rnd
  | _, _ => pure (0, none)

noncomputable def wEvaluate (sk : S.ServerKey) (info req : Bytes) : Z.M (Option Bytes) :=
  match partialInv W.tag info, partialInv W.req req with
  | some t, some r => Option.map W.resp <$> Z.lift (S.evaluate sk t r)
  | _, _ => pure none

noncomputable def wFinalize (st : S.ClientState) (resp : Bytes) : Z.M (Option S.Outputs) :=
  match partialInv W.resp resp with
  | some r => Z.lift (S.finalize st r)
  | none => pure none

noncomputable def wPrf (kid : S.H.Kid) (k : S.P.Blk → S.P.F) (info input : Bytes) :
    Z.M (Option S.H.Out) :=
  match partialInv W.tag info, partialInv W.input input with
  | some t, some x => Z.lift (S.prf kid k t x)
  | _, _ => pure none

/-! ### One-more unforgeability, per tag -/

inductive WOQ (S : Suite)
  | eval (info req : Bytes)
  | check (info input : Bytes) (out : S.H.Out)

abbrev WOR : WOQ S → Type
  | .eval .. => Option Bytes
  | .check .. => Bool

def WOQ.wE : WOQ S → ℕ | .eval .. => 1 | _ => 0
def WOQ.wV : WOQ S → ℕ | .check .. => 1 | _ => 0

/-- The server. The state counts the answered requests of each tag. -/
noncomputable def wServer (sk : S.ServerKey) : ∀ q : WOQ S, (Bytes → ℕ) → Z.M (WOR q × (Bytes → ℕ))
  | .eval info req, n => (fun r => (r, if r.isSome then Function.update n info (n info + 1) else n))
      <$> Z.wEvaluate W sk info req
  | .check info input out, n =>
      (fun o => (decide (o = some out), n)) <$> Z.wPrf W sk.kid sk.coins.k info input

abbrev WForgery (S : Suite) := Bytes × List (Bytes × S.H.Out)

/-- A valid tag and one more distinct valid input than the answered requests allow. -/
def WOneMore (n : Bytes → ℕ) (fg : WForgery S) : Prop :=
  fg.2.length = n fg.1 * S.P.nMain + 1 ∧ (fg.2.map Prod.fst).Nodup ∧
    fg.1 ∈ Set.range W.tag ∧ ∀ io ∈ fg.2, io.1 ∈ Set.range W.input

variable {Z} {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R)

/-- The forger is given the encoded public key. -/
abbrev WireOmuAdv (S : Suite) (Bq A : Type) :=
  Bytes → Comp (Bq ⊕ WOQ S) (SumR (RB Bq A) WOR) (WForgery S)

def WireOmuAdv.Bounded (Adv : WireOmuAdv S Bq A) (qH qE qV : ℕ) : Prop :=
  ∀ pk, (Adv pk).Cost (str 1 fun _ => 0) qH ∧ (Adv pk).Cost (str 0 WOQ.wE) qE ∧
    (Adv pk).Cost (str 0 WOQ.wV) qV

open Classical in
noncomputable def wireOmuGame (Adv : WireOmuAdv S Bq A) : Comp Bq (RB Bq A) Bool := do
  let seed ← Comp.coin (PMF.uniformOfFintype Z.Sd)
  let some (_, sk) ← (Z.keyGen seed).subst β.read | pure false
  let (fg, n) ← (Adv (W.pk (sk.pk, sk.π))).sim (onStrings β (Z.wServer W sk)) fun _ => 0
  if WOneMore W n fg then
    (allC (fg.2.map fun io =>
      (fun o => decide (o = some io.2)) <$> Z.wPrf W sk.kid sk.coins.k fg.1 io.1)).subst β.read
  else pure false

noncomputable def wireOmuAdv (Adv : WireOmuAdv S Bq A) : ℝ≥0∞ :=
  Pr ((wireOmuGame W β Adv).run (ro (unif (RB Bq A))) []) fun o => o.1 = true

end Seeding
end Sylvanite
