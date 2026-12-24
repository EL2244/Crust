import Rust.NunatakStateless.Types
import Refine.Nunatak.Statement.Values
import Stateless.Statement
/-!
# Steps 6 to 9 on bytes

An evaluator reads a message of the other evaluator as a list of entries, each a claim of the model with the test that it
must meet, and the way in which the reading ends. It takes the entries in order, and stops at the first whose tag or test
fails. This file gives the readings and the replies in the terms of Stateless.Statement.Sessions, for the values that
one evaluator holds. The terms on words, tags and the hash are those of the tie of the three-party signer.
-/
noncomputable section
namespace Refine.Stateless
open Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H bitsAt tagBytes residuesAt sigBytes Accepts)
open nunatak_stateless (Abort)

/-! ## Claims and facts as bytes -/

/-- The six polynomials of ψ' and the five of ψ, in the order of the wire. -/
def lows : List Poly := (List.finRange 6).map .inr
def highs : List Poly := (List.finRange 5).map .inl
/-- The values of the polynomials ps at 23 bits each, and the tag. -/
def claimBytes (ps : List Poly) (v : Polys) (τ : Tag) : Bytes :=
  (ps.flatMap fun p => bitPack 23 fun k => (v p k).val) ++ tagBytes τ
/-- n bytes and the rest. -/
def cut (n : ℕ) (x : Bytes) : Option (Bytes × Bytes) := if n ≤ x.length then some (x.take n, x.drop n) else none
/-- A claim on the polynomials ps and the rest, or none if the bytes end early or a value is q or more. -/
def readClaim (ps : List Poly) (x : Bytes) : Option (Claim × Bytes) := do
  let (v, x) ← cut (736 * ps.length) x
  let (τ, x) ← cut 27 x
  let tag ← residuesAt 24 9 τ 0
  if ∀ j < 256 * ps.length, bitsAt 23 v 0 j < q then
    pure (⟨ps.toFinset, fun p k => if p ∈ ps then (bitsAt 23 v 0 (256 * ps.idxOf p + k) : Fq) else 0, tag⟩, x)
  else none
/-- A fact as the crate records it. A rounding carries its value. -/
inductive Told | rounding (ν : ℕ) (g : Vec 5 (ZMod 8)) | low (ν a : ℕ) | high (ν : ℕ)
def Told.bytes : Told → Bytes
  | .rounding ν g => 0 :: (le 4 ν ++ bitPack 3 fun i => (g i).val)
  | .low ν a => 1 :: (le 4 ν ++ le 4 a)
  | .high ν => 2 :: le 4 ν
/-- The facts on an attempt that fails (T1) or (T2). The last attempt ends its nonce. -/
def failed (i : Item) : List Told := .low i.1 i.2 :: if i.2.val = 1023 then [.high i.1] else []

/-! ## Readings -/

/-- What an entry claims beside its tag: nothing, a failure of (T1) in its polynomial, a failure or a pass of (T1) and (T2), a
failure of (T3) in its polynomial, or a release with a dither and masks shifted by 126. -/
inductive Test | none | window | low | pass | resp | final (u : Vec 5 (ZMod 8)) (m : Vec 5 ℕ)
structure Entry where (i : Item) (claim : Claim) (test : Test)
/-- The abort that the claim of an entry gives on the value v that the evaluator finds, if any. -/
def Entry.claims (e : Entry) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (v : Polys) : Option Abort :=
  let must (P : Prop) : Option Abort := if P then none else some .Claim
  match e.test with
  | .none => none
  | .window => must (∃ p ∈ e.claim.ps, ∃ k, ¬ InLowWindow (v p k))
  | .low => must (¬ PassesLow t c w1 v.low)
  | .pass => must (PassesLow t c w1 v.low)
  | .resp => must (∃ p ∈ e.claim.ps, ∃ k, ¬ InResponseWindow (v p k))
  | .final _ m => if ∃ k, ¬ InResponseWindow (v.resp k) then some .Claim else if ∃ k, 252 ≤ m k then some .Malformed else none
/-- The entries, and the abort with which the reading ends, if any. -/
abbrev Reading := List Entry × Option Abort
def stop (e : Abort) : Reading := ([], some e)
/-- The end of a message: nothing may follow. -/
def close (x : Bytes) : Reading := ([], if x = [] then none else some .Malformed)
/-- One entry on the polynomials ps, and then the reading of the rest. -/
def entry (i : Item) (ps : List Poly) (test : Test) (x : Bytes) (rest : Bytes → Reading) : Reading :=
  match readClaim ps x with
  | none => stop .Malformed
  | some (cl, x) => (⟨i, cl, test⟩ :: (rest x).1, (rest x).2)
/-- Step 6: ψ' of each listed attempt. -/
def read6 : List Item → Bytes → Reading
  | [], x => close x
  | i :: l, x => entry i lows .none x (read6 l)
/-- Step 7: an entry for each attempt up to the first that opens on its nonce, which has two claims. -/
def read7 : List Item → List Index → Bytes → Reading
  | [], _, x => close x
  | i :: l, opened, x => if i.1 ∈ opened then read7 l opened x else match x with
    | 0 :: p :: x => if h : p.val < 6 then entry i [.inr ⟨p, h⟩] .window x (read7 l opened) else stop .Malformed
    | 1 :: x => entry i lows .low x (read7 l opened)
    | 2 :: x => entry i lows .pass x fun x => entry i highs .none x (read7 l (i.1 :: opened))
    | _ => stop .Malformed
/-- Step 8: a decision for each listed nonce. passes gives the attempt that opened in step 7, last says that the session lists
the last attempt, and free says that all lower nonces failed. -/
def read8 (passes : Index → Option Index) (last : Index → Prop) : List Index → Bool → Bytes → Reading
  | [], _, x => close x
  | _ :: _, _, [] => stop .Malformed
  | ν :: l, free, kind :: x =>
    if kind = 0 then
      if free ∧ passes ν ≠ none then stop .Claim else read8 passes last l (free && decide (last ν ∧ passes ν = none)) x
    else match cut 4 x, passes ν with
      | none, _ => stop .Malformed
      | some _, none => stop .Claim
      | some (b, x), some a => if number b ≠ a.val then stop .Claim else
        if kind = 1 then match x with
          | [] => stop .Malformed
          | p :: x => if h : p.val < 5 then entry (ν, a) [.inl ⟨p, h⟩] .resp x (read8 passes last l free) else stop .Malformed
        else if kind ≠ 2 ∨ free = false then stop .Claim
        else if x.length < 5467 then entry (ν, a) highs .none x fun _ => stop .Malformed
        else entry (ν, a) highs (.final (fun j => (bitsAt 3 x 3707 j : ZMod 8)) fun j => bitsAt 8 x 4187 j) x fun y =>
          read8 passes last l false (y.drop 1760)

/-! ## What an evaluator holds -/

/-- The evaluator me of a session for attempts after the rounding, beside the evaluator other: the key and its pieces, the
message, the listed attempts with their pieces, g and w₁, the keys κ that check the other, and its own key tags and dealt tags.
It reads no value of piece me. -/
structure Setting where
  (a : Rho × Mat) (t : Vec 6 Fq) (key : Party → KeyPiece) (msg : Bytes) (items : List Item) (me other : Party)
  (X : Index → Party → NoncePiece) (P : Item → Party → AttemptPiece) (g : Index → Vec 5 (ZMod 8))
  (w1 : Item → Vec 6 (ZMod 16)) (κ : TagKey) (U : Poly → Fin 256 → Tag) (dealt : Item → Poly → Tag)
namespace Setting
variable (L : Setting)
def mu : Bytes := muOf H (.of L.a L.t) L.msg
def c (i : Item) : Fin 256 → ℤ := cOf H L.mu (L.w1 i)
/-- The listed nonces, in order. -/
def nonces : List Index := (L.items.map (·.1)).dedup
/-- (ψ_j, ψ'_j) of piece j. -/
def part (j : Party) (i : Item) : Polys := itemPart L.a.2 (L.X i.1 j) (L.P i j) + keyPart (L.c i) (L.key j)
/-- The sum of the shift and of the three pieces that the evaluator holds. -/
def own (i : Item) : Polys :=
  polys 0 (fun k => ((shiftOf L.a.2 (L.g i.1) k).val : Fq)) + ∑ j ∈ univ.erase L.me, L.part j i
/-- The piece that the other lacks, on the polynomials ps, with its tag. -/
def shows (i : Item) (ps : List Poly) : Bytes :=
  claimBytes ps (L.part L.other i) (ps.map fun p => L.dealt i p + ∑ k, (L.c i k : Fq) • L.U p k).sum
/-- (ψ, ψ') as the evaluator finds it from a claim. -/
def seen (i : Item) (cl : Claim) : Polys := L.own i + cl.val
/-- The signature of a release. -/
def sigAt (i : Item) (cl : Claim) (u : Vec 5 (ZMod 8)) (m : Vec 5 ℕ) : Sig :=
  signature L.a.2 L.t (ctOf H L.mu (L.w1 i)) (L.c i) (L.g i.1) (L.w1 i, 0, (L.seen i cl).resp)
    (ditherSum (update (fun j => dither (L.X i.1 j)) L.me u))
    fun k => ∑ j, update (fun j => maskOf (L.P i j)) L.me (fun k => (m k : ℤ) - 126) j k
/-- The abort that the test of an entry gives, if any. A release must also give a signature. -/
def tests (e : Entry) : Option Abort := (e.claims L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim)).or <| match e.test with
  | .final u m =>
    let σ := L.sigAt e.i e.claim u m
    if (∀ k, (8 : ℤ) ∣ ((L.seen e.i e.claim).resp k).val + (L.g e.i.1 k).val -
        ditherSum (update (fun j => dither (L.X e.i.1 j)) L.me u) k) ∧
      (∀ k, useHint (σ.h k) ((L.a.2.app σ.z - scale (L.c e.i) (scaleUp (high L.t))) k) = L.w1 e.i k) ∧
      Accepts L.a L.t L.msg σ then none else some .Verify
  | _ => none
/-- The tag of an entry is the one that the evaluator expects. -/
def Holds (e : Entry) : Prop := e.claim.tag = expectedTag L.κ (label L.mu) e.i (L.c e.i) e.claim.ps e.claim.val
/-- The first abort of a reading: a tag or a test in the order of the entries, and else its end. -/
def refusal (r : Reading) : Option Abort := (r.1.findSome? fun e => if L.Holds e then L.tests e else some .Tag).or r.2

/-! ## The steps -/

/-- The least polynomial with a value outside a window. -/
def firstOut {n : ℕ} (In : Fq → Prop) (v : Fin n → Fin 256 → Fq) : Option (Fin n) :=
  (List.finRange n).find? fun p => ∃ k, ¬ In (v p k)
/-- Step 6, at E₂. -/
def step6 : Bytes := L.items.flatMap fun i => L.shows i lows
/-- What step 7 sends, records and opens, from the entries of step 6. -/
def answer7 : List Entry → List Item → Bytes × List Told × List Item
  | [], opened => ([], [], opened)
  | e :: l, opened => if e.i.1 ∈ opened.map (·.1) then answer7 l opened else
    let v := L.seen e.i e.claim
    if PassesLow L.t (L.c e.i) (L.w1 e.i) v.low then
      let r := answer7 l (e.i :: opened); (2 :: (L.shows e.i lows ++ L.shows e.i highs) ++ r.1, r.2)
    else
      let r := answer7 l opened
      ((match firstOut InLowWindow fun p => v (.inr p) with
        | some p => 0 :: p.castLE (by norm_num) :: L.shows e.i [.inr p]
        | none => 1 :: L.shows e.i lows) ++ r.1, failed e.i ++ r.2.1, r.2.2)
/-- Step 7, at E₁: the message, the facts, and the attempts that opened. -/
def step7 (x : Bytes) : Except Abort (Bytes × List Told × List Item) :=
  let r := read6 L.items x
  (L.refusal r).elim (.ok (L.answer7 r.1 [])) .error
/-- What step 8 sends and records for the listed nonces, from the entries of step 7. -/
def answer8 (es : List Entry) : List Index → Bool → Bytes × List Told
  | [], _ => ([], [])
  | ν :: l, free =>
    let facts := (es.filter fun e => e.i.1 = ν ∧ (e.test matches .window | .low)).flatMap fun e => failed e.i
    match es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys with
    | none => let r := answer8 es l (free && decide ((ν, 1023) ∈ L.items)); (0 :: r.1, facts ++ r.2)
    | some e => match firstOut InResponseWindow fun p => L.seen e.i e.claim (.inl p) with
      | some p => let r := answer8 es l free
        (1 :: (le 4 e.i.2 ++ p.castLE (by norm_num) :: L.shows e.i [.inl p]) ++ r.1, facts ++ .high ν :: r.2)
      | none => let r := answer8 es l false
        ((if free then 2 :: (le 4 e.i.2 ++ L.shows e.i highs ++ bitPack 3 (fun k => (dither (L.X ν L.other) k).val) ++
          bitPack 8 fun k => ((L.P e.i L.other).1 k).val) else [0]) ++ r.1, facts ++ r.2)
/-- Step 8, at E₂: the message and the facts. -/
def step8 (x : Bytes) : Except Abort (Bytes × List Told) :=
  let r := read7 L.items [] x
  (L.refusal r).elim (.ok (L.answer8 r.1 L.nonces true)) .error
/-- The reading of a message of step 8, after the attempts `opened` were opened in step 7. -/
def _root_.Refine.Stateless.read9 (items opened : List Item) (x : Bytes) : Reading :=
  read8 (fun ν => (opened.find? (·.1 = ν)).map (·.2)) (fun ν => (ν, 1023) ∈ items) (items.map (·.1)).dedup true x
/-- Step 9, at E₁: the facts, and the signature if a release came. -/
def step9 (opened : List Item) (x : Bytes) : Except Abort (List Told × Option Bytes) :=
  let r := read9 L.items opened x
  (L.refusal r).elim (.ok ((r.1.filter fun e => e.test matches .resp).map fun e => .high e.i.1,
    r.1.findSome? fun e => match e.test with | .final u m => some (sigBytes (L.sigAt e.i e.claim u m)) | _ => none)) .error
end Setting

end Refine.Stateless
