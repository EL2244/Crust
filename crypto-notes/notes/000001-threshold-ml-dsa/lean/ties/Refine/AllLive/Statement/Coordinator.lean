import Refine.AllLive.Statement.Calls
import Fips204.Statement.Derived
/-! # The honest coordinator

The forgery game gives the coordinator's part to the adversary, so the model has no such steps. These are the steps of
the coordinator in section 6 of specs/all-live.md, on the model's values and functions, and the claims that the code's
Session computes them. No theorem of the model reads these steps, so the bounds on forgery do not depend on them. A
session is called with the group under which it began: the claims cover a group that is related to the session's record,
and a group whose record has another name, which each step refuses. A group of another record with the same name is not
covered. A refused call leaves the session as it was. -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record H)
open Rime (B Key Challenge cells)

/-- What the coordinator keeps of a session: the name of its group, the step that it took last (1 committed, 2 reveal,
3 revealed, 4 flagged, 5 responded), the digests, the padded sum, μ, the seeds, the attempts that it asked for, and the
number of attempts that all parties accepted. -/
structure Desk (r : Row) where
  (gid : Dig) (stage : ℕ) (cms : r.Party → Dig) (sum : r.Wraps) (mu : Bytes) (sds : r.Party → Seed)
  (asked : List (Fin r.K)) (passed : ℕ)

/-! ## Parsing the parties' values -/
section Parse
variable {r : Row}
/-- The Respond request for a list of attempts, two bytes each, in the list's order. -/
def wantBytesList {K : ℕ} (l : List (Fin K)) : Bytes := l.flatMap fun k => le16 k.val
/-- The first party, from 0, whose value has another length than len, if any. -/
def firstOff (vs : List Bytes) (len : ℕ) : Option ℕ := (List.range vs.length).find? fun j => (vs.getD j []).length ≠ len
/-- The first party, from 0, whose value encodes no string of K accept bits, if any. -/
def firstBadBits (vs : List Bytes) (K : ℕ) : Option ℕ :=
  (List.range vs.length).find? fun j => ¬ ∃ f : Fin K → Bool, vs.getD j [] = bitsBytes f
/-- The accept bits that bytes encode. -/
def bitsOf (K : ℕ) (b : Bytes) : Fin K → Bool := fun k => (b.getD (k.val / 8) 0).val.testBit (k.val % 8)
/-- The m-th response of bytes, as 1,280 values of 23 bits. -/
def responseOf (b : Bytes) (m : ℕ) : Fin (5 * 256) → ℕ := fun i => unpackAt b (3680 * m) 23 i.val
end Parse

/-! ## Steer, with what Combine reads of it -/
/-- What steering picks: the number of a candidate among eight, the cells, and the candidate's commitment hash and
challenge. -/
structure Picked where (j : Fin 8) (C : Rime.Cells) (ct : Bytes) (c : Challenge)
/-- Candidate j among the cells C, when H is F. -/
def pickedAt (F : Bytes → Out) (C : Rime.Cells) (mu : Bytes) (j : Fin 8) : Picked :=
  ⟨j, C, take 48 (F (mu ++ w1Encode (C.w1 j))), sampleInBall (F (take 48 (F (mu ++ w1Encode (C.w1 j)))))⟩
/-- Steer on the matrix A and the key t. The claim Steers says that this is the model's Row.steer. -/
def steerAt (F : Bytes → Out) (r : Row) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (w : Vec 6 Fq) : Option Picked :=
  (r.choose t (cells A r.hid w) fun j => (pickedAt F (cells A r.hid w) mu j).c).map fun j => pickedAt F (cells A r.hid w) mu j
/-- A vector of the games as a vector of the standard, and a matrix in the transform. -/
def polys {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n :=
  Vector.ofFn fun l => Vector.ofFn fun i => v (finProdFinEquiv (l, i))
def hat (A : Mat) : Vector (Vector Fips204.Rq 5) 6 := .ofFn fun l => .ofFn fun s => Fips204.ntt (.ofFn (A l s))

variable [X : all_live.Ext] (φ : Fns) (O : Oracles)

/-! ## The coordinator's steps on model values -/
section Steps
variable {r : Row} (rec : Record r)
/-- The name of the group of a record. -/
def gidOf : Dig := run (κ := φ) O (H (.group rec) : AllLive.Code r φ.kem Dig)
/-- The encoded public key of a record: pkEncode(ρ, t₁). -/
def pkBytes : Bytes := Standard.pkEncode Standards.Fips204.ML_DSA_65 rec.rho rec.t1
theorem pkBytes_form : pkBytes rec = bs rec.rho ++ bitPack 10 fun i => (rec.t1 i).val := PK.encode_form ⟨rec.rho, 0, rec.t1⟩
theorem pkBytes_fun : pkBytes (r := r) = fun rec => bs rec.rho ++ bitPack 10 fun i => (rec.t1 i).val := funext pkBytes_form
/-- The public key with its matrix, and t, as all parties read them from the record. -/
def pkOf : PK := ⟨rec.rho, O.mat rec.rho, rec.t1⟩
def tOf : Vec 6 Fq := scaleUp rec.t1 + modq rec.t0
/-- μ for a context and a message. -/
def muOf (ctx msg : Bytes) : Bytes :=
  run (κ := φ) O (digest (M := AllLive.Code r φ.kem) AllLive.fips (pkOf O rec) (AllLive.format ctx msg))
/-- The desk after the Commit values of all parties, which have their lengths. -/
def committedDesk (vs : List Bytes) : Desk r :=
  ⟨gidOf φ O rec, 1, fun j => part (vs.getD j.val []) 0 64, ∑ j : r.Party, wrapsAt r (vs.getD j.val []) 64,
    List.replicate 64 0, 0, [], 0⟩
/-- The summed commitment of attempt k, opened with the seeds of the desk. -/
def openedAt (d : Desk r) (k : Fin r.K) : Vec 6 Fq :=
  r.opened (d.sum k - ∑ j : r.Party, run (κ := φ) O (H (.commitPad d.gid j (d.sds j) k) : AllLive.Code r φ.kem _))
/-- The pick of attempt k at the desk. -/
def pickOf (d : Desk r) (k : Fin r.K) : Option Picked := steerAt O.fips r (O.mat rec.rho) (tOf rec) d.mu (openedAt φ O d k)
/-- The desk after Flag. -/
def flaggedDesk (d : Desk r) (asked : List (Fin r.K)) (all : Fin r.K → Bool) : Desk r :=
  { d with stage := 4, asked := asked, passed := d.passed + ((List.finRange r.K).filter fun k => all k).length }
/-- The attempts to ask for: the first two that all parties accept and that have a pick. -/
def askedOf (d : Desk r) (all : Fin r.K → Bool) : List (Fin r.K) :=
  ((List.finRange r.K).filter fun k => all k && (pickOf φ O rec d k).isSome).take 2
/-- Combine on the pick p and the summed responses z: the step from a public response to a signature, on z moved by the
pick's offset and on the pick's high bits. The claim Combines says that the game's verifier accepts what it gives. -/
def signatureOf (p : Picked) (z : Vec 5 Fq) : Option Bytes :=
  Refine.Mldsa.assembleOn Fips204.ml65 (hat (O.mat rec.rho)) (.ofFn p.c) (pkBytes rec) p.ct
    (polys (z + Rime.shiftOf p.C.shift)) (polys fun i => ((p.C.w1 p.j i).val : ℤ))
/-- The first party, from 0, among the responses to the m-th asked attempt, with a value from q on, if any. -/
def firstWide (vs : List Bytes) (m : ℕ) : Option ℕ :=
  (List.range vs.length).find? fun j => ∃ i, q ≤ responseOf (vs.getD j []) m i
/-- The first (m, j), in the order of m and then j, with such a value, if any: its party. -/
def firstWideAll (vs : List Bytes) (count : ℕ) : Option ℕ := ((List.range count).findSome? fun m => firstWide vs m)
/-- The signature of the first asked attempt whose summed responses combine, if any. -/
def firstSignature (d : Desk r) (vs : List Bytes) : Option Bytes :=
  (List.range d.asked.length).findSome? fun m =>
    (d.asked[m]?).bind fun k => (pickOf φ O rec d k).bind fun p =>
      signatureOf O rec p (∑ j : r.Party, fun i => ((responseOf (vs.getD j.val []) m i : ℕ) : Fq))
end Steps

/-- The claims on the coordinator's calls, for the relations R and a relation desk between the code's sessions and the
desks of the specification. -/
structure CoordinatorClaims (R : (r : Row) → Links r) (desk : (r : Row) → coordinator.Session → Record r → Desk r → Prop) :
    Prop where
  committed : ∀ r ∈ AllLive.rows, ∀ g rec, (R r).group g rec → ∀ vs : Slice (alloc.vec.Vec U8),
    coordinator.Session.committed g vs ⦃ res =>
    if vs.length ≠ r.N then Refuses res .refused else
    match firstOff (owned vs.val) (64 + 192 * r.bits * r.K) with
    | some j => Refuses res (.party (j + 1))
    | none => Gives res fun s => desk r s rec (committedDesk φ O rec (owned vs.val)) ⦄
  foreign : ∀ r ∈ AllLive.rows, ∀ s rec d, desk r s rec d → ∀ r' ∈ AllLive.rows, ∀ g rec',
    (R r').group g rec' → gidOf φ O rec' ≠ d.gid → ∀ (ctx msg : Slice U8) (vs : Slice (alloc.vec.Vec U8)),
    coordinator.Session.reveal s g ctx msg ⦃ y => Refuses y.1 .refused ∧ desk r y.2 rec d ⦄ ∧
    coordinator.Session.revealed s g vs ⦃ y => Refuses y.1 .refused ∧ desk r y.2 rec d ⦄ ∧
    coordinator.Session.flagged s g vs ⦃ y => Refuses y.1 .refused ∧ desk r y.2 rec d ⦄ ∧
    coordinator.Session.responded s g vs ⦃ y => Refuses y.1 .refused ∧ desk r y.2 rec d ⦄
  reveal : ∀ r ∈ AllLive.rows, ∀ s rec d g, desk r s rec d → (R r).group g rec → ∀ ctx msg : Slice U8,
    coordinator.Session.reveal s g ctx msg ⦃ y =>
    if d.stage ≠ 1 ∨ 256 ≤ ctx.length then Refuses y.1 .refused ∧ desk r y.2 rec d else
    Gives y.1 (fun out => bytes out.val = revealBytes d.cms d.sum) ∧
      desk r y.2 rec { d with stage := 2, mu := muOf φ O rec (bytes ctx.val) (bytes msg.val) } ⦄
  revealed : ∀ r ∈ AllLive.rows, ∀ s rec d g, desk r s rec d → (R r).group g rec →
    ∀ vs : Slice (alloc.vec.Vec U8), coordinator.Session.revealed s g vs ⦃ y =>
    if d.stage ≠ 2 ∨ vs.length ≠ r.N then Refuses y.1 .refused ∧ desk r y.2 rec d else
    match firstOff (owned vs.val) 48 with
    | some j => Refuses y.1 (.party (j + 1)) ∧ desk r y.2 rec d
    | none =>
      let sds : r.Party → Seed := fun j => part ((owned vs.val).getD j.val []) 0 48
      match firstFalseSeed φ O d.gid sds d.cms with
      | some j => Refuses y.1 (.party (j.val + 1)) ∧ desk r y.2 rec d
      | none => Gives y.1 (fun out => bytes out.val = seedsBytes sds) ∧ desk r y.2 rec { d with stage := 3, sds := sds } ⦄
  flagged : ∀ r ∈ AllLive.rows, ∀ s rec d g, desk r s rec d → (R r).group g rec →
    ∀ vs : Slice (alloc.vec.Vec U8), coordinator.Session.flagged s g vs ⦃ y =>
    if d.stage ≠ 3 ∨ vs.length ≠ r.N then Refuses y.1 .refused ∧ desk r y.2 rec d else
    match firstBadBits (owned vs.val) r.K with
    | some j => Refuses y.1 (.party (j + 1)) ∧ desk r y.2 rec d
    | none =>
      let all : Fin r.K → Bool := fun k => (List.range r.N).all fun j => bitsOf r.K ((owned vs.val).getD j []) k
      let asked := askedOf φ O rec d all
      Gives y.1 (fun out => out.map (fun v => bytes v.val) = if asked = [] then none else some (wantBytesList asked)) ∧
        desk r y.2 rec (flaggedDesk d asked all) ⦄
  responded : ∀ r ∈ AllLive.rows, ∀ s rec d g, desk r s rec d → (R r).group g rec →
    ∀ vs : Slice (alloc.vec.Vec U8), coordinator.Session.responded s g vs ⦃ y =>
    if d.stage ≠ 4 ∨ vs.length ≠ r.N then Refuses y.1 .refused ∧ desk r y.2 rec d else
    match firstOff (owned vs.val) (3680 * d.asked.length) with
    | some j => Refuses y.1 (.party (j + 1)) ∧ desk r y.2 rec d
    | none => match firstWideAll (owned vs.val) d.asked.length with
      | some j => Refuses y.1 (.party (j + 1)) ∧ desk r y.2 rec d
      | none => Gives y.1 (fun out => out.map (fun v => bytes v.val) = firstSignature φ O rec d (owned vs.val)) ∧
          desk r y.2 rec { d with stage := 5 } ⦄
  passed : ∀ r ∈ AllLive.rows, ∀ s rec d, desk r s rec d →
    coordinator.Session.impl.passed s ⦃ n => n.val = d.passed ⦄

omit X
/-- The coordinator steers as the parties of the model do. -/
def Steers : Prop := ∀ (φ : Fns) (O : Oracles) (r : Row) A t mu w,
  run (κ := φ) (r := r) O (r.steer AllLive.fips A t mu w) = (steerAt O.fips r A t mu w).map fun p => ⟨p.ct, p.c⟩
/-- The verifier of the game accepts each signature that Combine gives on a pick for μ, whatever the responses are. So the
claim does not say that honest responses give a signature, which Honest treats. Ends relates this verifier to FIPS 204. -/
def Combines : Prop := ∀ (φ : Fns) (O : Oracles) (r : Row) (rec : Record r) ctx msg w p z σ,
  steerAt O.fips r (O.mat rec.rho) (tOf rec) (muOf φ O rec ctx msg) w = some p → signatureOf O rec p z = some σ →
  run (κ := φ) (r := r) O (accepts AllLive.fips 55 (pkOf O rec) (AllLive.format ctx msg) (Fips204.decodeSig σ))
end AllLive.Tie
