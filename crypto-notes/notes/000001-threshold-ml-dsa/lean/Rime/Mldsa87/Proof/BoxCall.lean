import Rime.Mldsa87.Model.StampedSigning
import Rime.Mldsa87.Proof.Dealt
/-! # The stamped form: the box

The stage below the sessions. The box holds the hidden piece s_*, the key, the vectors and coins of all honest
commitments, FIPS 204's hash, a table gm that names commitments, and the entries of active commitments. The caller
plays handles, the digests cm, pads, the stamp, μ and masks. A commitment has the number of the Commits before it,
those whose draw failed included. It is eligible if its party is the honest party with the least number in its signer
set. An entry is a pair of an eligible commitment and a value μ, and it holds the session identifier, the digits and
the offsets. The slot of an active commitment holds its signer set, the total and the commitments that may answer with
it. -/
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Function Shared.Games Common
namespace Box
variable (ρ : Row) (W : World ρ.n)
abbrev Gs : Setting := setting ρ W
/-- A value for each piece. -/
abbrev Pieces := PieceSet (Gs ρ W) → Pair
/-- The caller's calls. f, gm, ct (the session identifier), digits and offset are the oracles, and the last three give a
fixed value while the commitment is not active. tries, deal and load are those of the game after key generation.
commit draws vectors and shows the top bits of their images. activate comes at the Bind of an eligible commitment,
with the total and the commitments that its list names. ask is a Sign of commitment n on the entry (tk, μ). askOff is
a Sign of a commitment that is not eligible, in a session with no entry, where the caller gives the challenges. -/
inductive Call
  | f (y : Bytes) | gm (h : B 55) | ct (tk : Fin W.qC) (mu : Dig) | digits (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K)
  | offset (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K) | tries | deal (img : PieceSet (Gs ρ W) → Vec 8 Fq)
  | load (i : Fin ρ.n) (E : Pieces ρ W) | commit (i : Fin ρ.n) (S : SignerSet (Gs ρ W))
  | activate (tk : Fin W.qC) (total : Parts ρ) (lists : Fin ρ.n → Option (Fin W.qC))
  | ask (n tk : Fin W.qC) (mu : Dig) | askOff (n : Fin W.qC) (ct : Dig) (c : Fin ρ.K → Option Challenge)
variable {ρ W}
/-- At ask and askOff, none is a refusal and some none the abort. An answer of ask gives each flag, with the sum of the
honest responses before the masks for each attempt that all honest signers have now accepted. -/
abbrev Call.Reply : Call ρ W → Type
  | f _ => Out | gm _ => B 9 | ct .. => Dig | digits .. => Digits ρ | offset .. => Offsets | tries => Option (Fin 64)
  | deal _ => Option (Vec 8 Fq) | load .. | activate .. => Bool | commit .. => Option (Wh ρ)
  | ask .. => Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq))) | askOff .. => Option (Option (Fin ρ.K → Bool))
def Call.isOra : Call ρ W → Bool | f _ | gm _ | ct .. | digits .. | offset .. => true | _ => false

/-- The first 55 bytes of μ. -/
def head (mu : Dig) : B 55 := B.take 55 mu
/-- The last nine bytes of μ. -/
def tail (mu : Dig) : B 9 := B.slice 55 9 mu
/-- The number of a commitment in nine bytes. -/
def tag (n : ℕ) : B 9 := fun j => .ofNat 256 (n / 256 ^ j.val)
/-- μ names commitment n, where g is the value of the table gm at the head of μ. -/
def Named (n : ℕ) (mu : Dig) (g : B 9) : Prop := tail mu = tag n + g

/-- The honest signers of a signer set. -/
def honest (S : SignerSet (Gs ρ W)) : Finset (Fin ρ.n) := S.1 \ W.C
/-- Party i is the honest party with the least number in the signer set. -/
def Leads (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) : Prop := i ∈ honest S ∧ ∀ j ∈ honest S, i ≤ j
/-- What activate fixes: the signer set, the total, and for each party the commitment that may answer there. -/
structure Slot (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (Gs ρ W)) (total : Parts ρ) (mates : Fin ρ.n → Option (Fin W.qC))
/-- The name of a session: an entry, or the session identifier that askOff names. -/
abbrev Content (ρ : Row) (W : World ρ.n) := Fin W.qC × Dig ⊕ Dig
/-- The records that need no secret: the count of Commits, each commitment's party and signer set, the slots of active
commitments, the commitments that were asked, the session and flags of each answer, and the released challenge inputs. -/
structure Book (ρ : Row) (W : World ρ.n) where
  (next : ℕ) (toks : Fin W.qC → Option (Fin ρ.n × SignerSet (Gs ρ W))) (slots : Fin W.qC → Option (Slot ρ W))
  (asked : Finset (Fin W.qC)) (said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))) (given : List Bytes)
namespace Book
variable (b : Book ρ W)
def empty : Book ρ W := ⟨0, fun _ => none, fun _ => none, ∅, fun _ => none, []⟩
/-- The number of the next commitment, if the cap leaves room. -/
def fresh : Option (Fin W.qC) := if h : b.next < W.qC then some ⟨b.next, h⟩ else none
/-- The record of a Commit, where x is none if a draw failed. -/
def made (n : Fin W.qC) (x : Option (Fin ρ.n × SignerSet (Gs ρ W))) : Book ρ W :=
  { b with next := b.next + 1, toks := update b.toks n x }
/-- Makes an eligible commitment active, once. A listed commitment is kept if that party made it for the same signer set. -/
def activate (tk : Fin W.qC) (total : Parts ρ) (lists : Fin ρ.n → Option (Fin W.qC)) : Bool × Book ρ W :=
  match b.toks tk with
  | some (i, S) => if Leads i S ∧ b.slots tk = none then (true, { b with slots := update b.slots tk (some
      ⟨S, total, fun j => if j = i then some tk else (lists j).filter (b.toks · = some (j, S))⟩) }) else (false, b)
  | none => (false, b)
def contents : Finset (Content ρ W) := univ.biUnion fun n => ((b.said n).map (·.1)).toFinset
/-- The cap on sessions leaves room for an answer on c. -/
def Room (c : Content ρ W) : Prop := c ∈ b.contents ∨ #b.contents < W.qS
/-- The party of commitment n and the slot of tk, if n may be asked on the entry. -/
def may (n tk : Fin W.qC) (mu : Dig) : Option (Fin ρ.n × Slot ρ W) := do
  let x ← b.toks n; let a ← b.slots tk
  if a.mates x.1 = some n ∧ n ∉ b.asked ∧ b.Room (.inl (tk, mu)) then some (x.1, a) else none
/-- The party and signer set of commitment n, if it may be asked under the name ct. -/
def mayOff (n : Fin W.qC) (ct : Dig) : Option (Fin ρ.n × SignerSet (Gs ρ W)) := (b.toks n).filter fun x =>
  ¬ Leads x.1 x.2 ∧ n ∉ b.asked ∧ b.Room (.inr ct) ∧
    ∀ m, (b.said m).map (·.1) = some (.inr ct) → ∀ y ∈ b.toks m, y.2 = x.2 ∧ y.1 ≠ x.1
/-- The record of an abort. -/
def stop (n : Fin W.qC) : Book ρ W := { b with asked := insert n b.asked }
/-- The record of an answer. -/
def note (n : Fin W.qC) (c : Content ρ W) (f : Fin ρ.K → Bool) : Book ρ W :=
  { b with asked := insert n b.asked, said := update b.said n (some (c, f)) }
/-- Each honest signer of the slot has answered on c with flag k set. -/
def Released (a : Slot ρ W) (c : Content ρ W) (k : Fin ρ.K) : Prop :=
  ∀ j ∈ honest a.S, ∃ n ∈ a.mates j, ∃ f, b.said n = some (c, f) ∧ f k
/-- The record of an answer on an entry, with the challenge inputs of the attempts that are now released. -/
def give (n : Fin W.qC) (a : Slot ρ W) (c : Content ρ W) (f : Fin ρ.K → Bool) (x : Fin ρ.K → Bytes) : Book ρ W :=
  let b := b.note n c f
  { b with given := ((List.finRange ρ.K).filter (b.Released a c ·)).map x ++ b.given }
end Book

/-- The points of the box's oracles. -/
inductive Cell (ρ : Row) (W : World ρ.n)
  | f (y : Bytes) | gm (h : B 55) | ct (tk : Fin W.qC) (mu : Dig) | digits (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K)
  | offset (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K)
abbrev Cell.Ans : Cell ρ W → Type | f _ => Out | gm _ => B 9 | ct .. => Dig | digits .. => Digits ρ | offset .. => Offsets
def Cell.law : (z : Cell ρ W) → PMF z.Ans | f _ | gm _ | ct .. | digits .. | offset .. => unif _
/-- The state: the seed rho, A, the hidden piece with the number of its try, the images, the loaded pieces, a mark that a
load failed, the records, each commitment's vectors and its responses before the masks. -/
structure State (ρ : Row) (W : World ρ.n) where
  (rho : Key) (A : Mat) (star : Option (Option (Fin 64 × Pair))) (img : Option (PieceSet (Gs ρ W) → Vec 8 Fq))
  (shares : Fin ρ.n → Option (Pieces ρ W)) (lost : Bool) (book : Book ρ W) (body : Fin W.qC → Body ρ)
  (bares : Fin W.qC → Fin ρ.K → Vec 7 Fq)
abbrev X (ρ : Row) (W : World ρ.n) := Prog (Cell ρ W) Cell.Ans
def cell (z : Cell ρ W) : X ρ W z.Ans := call z
/-- The vectors of a Commit, drawn on uniform bytes. -/
def bodyLaw (ρ : Row) : PMF (Option (Body ρ)) := (unif (Fin ρ.slots → Strings)).map fun X => Body.of fun j => ρ.draw j (X j)
/-- The coin of an abort. -/
def abortLaw (ρ : Row) : PMF Bool := (unif Seed).map (low ρ.eb)
/-- The sum over the commitments of the honest signers of a slot. -/
def Slot.sum {M : Type} [AddCommMonoid M] (a : Slot ρ W) (v : Fin W.qC → M) : M := ∑ j ∈ honest a.S, (a.mates j).elim 0 v
variable (C' : PieceSet (Gs ρ W))
/-- How the box answers each call. -/
def answer : (x : Call ρ W) → State ρ W → X ρ W (x.Reply × State ρ W)
  | .f y, s => (·, s) <$> cell (.f y)
  | .gm h, s => (·, s) <$> cell (.gm h)
  | .ct tk mu, s => (·, s) <$> if (s.book.slots tk).isSome then cell (.ct tk mu) else pure 0
  | .digits tk mu k, s => (·, s) <$> if (s.book.slots tk).isSome then cell (.digits tk mu k) else pure 0
  | .offset tk mu k, s => (·, s) <$> if (s.book.slots tk).isSome then cell (.offset tk mu k) else pure (Classical.arbitrary _)
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample (pieceLaw (Gs ρ W) (List.finRange 64))
    else pure (none, s)
  | .deal img, s => pure <| match s.star, s.img with
    | some (some x), none => (some (image s.A x.2), { s with img := some (update img C' (image s.A x.2)) })
    | _, _ => (none, s)
  | .load i E, s => pure <| match s.star, s.img with
    | some (some x), some img => if i ∉ W.C ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if (∀ C ∈ held (G := Gs ρ W) i, image s.A (E C) = img C) ∧
            ∀ S : SignerSet (Gs ρ W), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf E i S) then
          (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true })
      else (false, s)
    | _, _ => (false, s)
  | .commit i S, s => match s.book.fresh with
    | some n => if i ∈ honest S ∧ ∀ j ∉ W.C, (s.shares j).isSome then (fun
        | some b => (some (shown s.A b), { s with book := s.book.made n (some (i, S)), body := update s.body n b })
        | none => (none, { s with book := s.book.made n none })) <$> sample (bodyLaw ρ)
      else pure (none, s)
    | none => pure (none, s)
  | .activate tk total lists, s => let r := s.book.activate tk total lists; pure (r.1, { s with book := r.2 })
  | .ask n tk mu, s => match s.book.may n tk mu with
    | some (i, a) => do
      let g ← cell (.gm (head mu)); let ct ← cell (.ct tk mu); let u ← each ρ.K fun k => cell (.digits tk mu k)
      if Named tk mu g ∧ low ρ.wb ct ∧ narrow u then do
        if ← sample (abortLaw ρ) then pure (some none, { s with book := s.book.stop n }) else do
          let x ← each ρ.K fun k => (fun y => pointAt s.A ρ.hidden mu (aim s.A a.total k y (u k))) <$> cell (.offset tk mu k)
          let p ← each ρ.K fun k => pick (fun y => cell (.f y)) ρ.filt (x k)
          let r ← sample (unif (Fin ρ.K → Fin 64 → B 8)); let N := shareOf ((s.shares i).getD 0) i a.S
          let f (k : Fin ρ.K) : Bool := (p k).any fun y => accept ρ.Z ρ.L ρ.lnMZ y.c N ((s.body n).x k) (r k)
          let z := update s.bares n fun k => (p k).elim 0 fun y => bare (s.body n) k (u k) y.c N
          let b := s.book.give n a (.inl (tk, mu)) f x
          pure (some (some fun k => (f k, if b.Released a (.inl (tk, mu)) k then some (a.sum (z · k)) else none)),
            { s with book := b, bares := z })
      else pure (none, s)
    | none => pure (none, s)
  | .askOff n ct c, s => match s.book.mayOff n ct with
    | some (i, S) => do
      if ← sample (abortLaw ρ) then pure (some none, { s with book := s.book.stop n }) else do
        let r ← sample (unif (Fin ρ.K → Fin 64 → B 8)); let N := shareOf ((s.shares i).getD 0) i S
        let f (k : Fin ρ.K) : Bool := ((c k).filter (admissible ρ.filt)).any fun c => accept ρ.Z ρ.L ρ.lnMZ c N ((s.body n).x k) (r k)
        pure (some (some f), { s with book := s.book.note n (.inr ct) f })
    | none => pure (none, s)
end Box
/-- The candidate w₁ of Verify_internal, from the challenge. -/
def w1At (k : PK) (s : Sig) (c : Challenge) : Vec 8 (ZMod 16) :=
  fun i => useHint (s.h i) ((k.A.app s.z - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
/-- The challenge input of a string that decodes and verifies with the given μ, or none. -/
def accepted {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k : PK) (mu : Dig) (y : Bytes) : Prog Q R (Option Bytes) :=
  (Strong.sigDecode y).elim (pure none) fun s => do
    let x := mu.bytes ++ w1Encode (w1At k s (sampleInBall (← hash s.ct)))
    pure (if size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (← hash x) then some x else none)
/-- The caller gets the seed rho and A, and ends with μ and a string. It wins if the string verifies on an input that is
not released. It loses if a load failed or no key was dealt. -/
def box (ρ : Row) (W : World ρ.n) (C' : PieceSet (Box.Gs ρ W)) : Game (Key × Mat) (Box.Call.Reply (ρ := ρ) (W := W)) (Dig × Bytes) where
  σ := Box.State ρ W
  Z := Box.Cell ρ W
  V := Box.Cell.Ans
  ν := Box.Cell.law
  first _ := do
    let i ← sample (unif (Key × Mat)); pure (i, ⟨i.1, i.2, none, none, fun _ => none, false, .empty, fun _ => ⟨0, 0, 0⟩, 0⟩)
  host x s := lower (Box.answer C' x s)
  last o s := lower <| s.img.elim (pure false) fun img => (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, x ∉ s.book.given)) <$>
    accepted (fun y => Box.cell (.f y)) ⟨s.rho, s.A, high (∑ C, img C)⟩ o.1 o.2
end Rime.Mldsa87
