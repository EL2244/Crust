import Refine.Yedoma.Statement.Dealt
import Refine.Yedoma.Statement.Pieces
import Refine.Yedoma.Statement.Key
import Refine.SeedEngine.Statement.Roots
import Rust.YedomaEngine.Funs.Keygen
/-! # Key generation

Section 8 of specs/yedoma.md: one batch of all holders on the engine. Each slot draws candidates from trits, takes their bits
from lines modulo q, and keeps those whose lines modulo p open a top that is not zero. In the sealed form of section 10 all holders are
guards, and the salt is sealed. -/
noncomputable section
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical Deal
open _root_.seed_engine (keys.Terms keys.Keys keys.Origin name.Salt name.Request Abort)
open _root_.seed_engine.program (Wire Public Picks Ring)
open Refine.SeedEngine (Matches Words64 Either digest termBytes Formed requestBytes rid trits)
open Refine.SeedEngine.Seal (delta)
open Fips204 (ml65 real expandA matrixVectorNTT ntt intt)
open Common (Bytes q)

/-- The lines of a slot with count coefficients, five candidates to a line. -/
def groups (count : ℕ) : ℕ := upTo (count + count / 16 + 3 * count.sqrt / 2 + 8) 5
/-- What step 1 makes in a slot: the count of coefficients, the lines modulo q and p, a with its square and cube, and W less the line. -/
structure First where (count : ℕ) (long short : Lines) (a squares : Wire) (cubes : Public) (opened : List (Wire × Public))
/-- With the kept lines, the opened digits, and on two or more slots the coefficients as given and as kept again. -/
structure Slot extends First where (picks : Picks) (digits : List Public) (inLong : Option (Wire × Wire)) (inShort : Option (Wire × List Wire))
structure Layout where (code : Code) (dealing : Dealing) (slots : List Slot) (tops : ℕ) (rho : Public) (t : List (Wire × Public))

variable [X : Engine]
/-! ## The program -/
section Program
open Builder (Makes on turnTo gates)
variable (p : Profile)
/-- Step 1 in slot s. -/
def first (s : ℕ) (D : Dealing) : Makes (First × Dealing) := do
  let U := (← get).preparers
  let count := Pieces.size 2816 p.slots s
  let (long, D) ← D.lines s true [⟨groups count, s, none⟩] .First
  need (5 * long.count < lanes)
  let (short, D) ← D.lines s false [⟨5 * long.count, s, none⟩] .No
  turnTo s
  let a ← on (Build.source .All .Residue (2 * short.count + 8))
  let squares ← on (Build.keep [(a, a)] none U)
  let cubes ← on (Build.open [(a, squares)] none U 0)
  pure (⟨count, long, short, a, squares, cubes, ← Pieces.pieces (if 1 < p.slots then 1 else p.n) (← get).narrow long.count 2⟩, D)
/-- Step 3 in one slot: bit b of the five candidates of each line joins the lines modulo p. It gives the low digits and the tops. -/
def folds (D : Dealing) (x : First) : Makes (List Wire × List Public) := do
  let bits ← gates.keyBits D.code (← D.words x.long)
  need (x.long.count < lanes)
  let four ← (List.range 4).mapM fun b => do
    gates.concat (← (List.range 5).mapM fun i => do pure (← entry bits (4 * i + b), 0, x.long.count))
  gates.digit D.code (← D.words x.short) [(four, 15)]
/-- A given vector that is kept once more, with its mask also in these slots. -/
def again (ring : Ring) (count r : ℕ) (slots : U32) : Makes (Wire × List Wire) := do
  let here ← on (Build.given ring count r)
  pure (here, ← on (Build.keepIn [] (some here) (← get).preparers slots))
/-- Step 4 in slot s, after round tops. The vectors modulo p are listed by slot. -/
def fourth (tops s : ℕ) (x : First) (low : List Wire) (top : List Public) : Makes Slot := do
  turnTo s
  let picks ← on (Build.picks x.count tops)
  let digits ← (List.range 6).mapM fun i => do Builder.open (← on (Build.pick [← entry low i] picks)) tops
  if 1 < p.slots then do
    let (here, kept) ← again .Residue x.count tops (word32 (if 0 < s then 1 else 0))
    let last ← entry kept (kept.length - 1)
    let (here', kept) ← again .Short x.count (tops + 1) (word32 (2 ^ p.slots - 1) ^^^ word32 (2 ^ s))
    need (s < kept.length)
    pure ⟨x, picks, digits ++ top, some (here, last), some (here', (kept.drop 1).take s ++ kept.take 1 ++ kept.drop (s + 1))⟩
  else pure ⟨x, picks, digits ++ top, none, none⟩
/-- All steps, or none unless the tops open after the late numbers and all digits by the round after the tops. -/
def steps (k : Code) (all : U32) : Makes (Option Layout) := do
  let (made, D) ← (List.range p.slots).foldlM (init := ([], Dealing.new k all)) fun (made, D) s => do
    let (x, D) ← first p s D
    pure (made ++ [x], D)
  let D ← (← D.open false 1).open true 4
  let (folded, tops) ← made.zipIdx.foldlM (init := ([], 0)) fun (folded, tops) x => do
    turnTo x.2
    let y ← folds D x.1
    pure (folded ++ [y], max tops (← Pieces.latest y.2))
  need (tops + 2 < late)
  let slots ← (made.zip folded).zipIdx.mapM fun x => fourth p tops x.2 x.1.1 x.1.2.1 x.1.2.2
  let last ← slots.mapM (Pieces.latest ·.digits)
  if 3 < tops ∧ ∀ r ∈ last, r ≤ tops + 1 then do
    turnTo 0
    let rho ← on (Build.open [] (some (← on (Build.source .All .Bit 256))) (panel all 0 (p.f + 1)) (tops + 1))
    pure (some ⟨k, D, slots, tops, rho, ← Pieces.pieces p.n (p.f + 1) 1536 (tops + 2)⟩)
  else pure none
/-- The plan and its layout. Order unless the profile is valid and fits the terms. -/
def program (t : keys.Terms) : Option (Except Abort (X.Plan × Layout)) :=
  if p.Valid ∧ p.Fits t then (Code.of p.f p.n).elim (some (.error .Order)) fun k => do
    let all := word32 (2 ^ p.n - 1)
    let (L, c) ← steps p k all (← Builder.begin p t all all)
    L.elim (some (.error .Order)) fun L => (·.map (·, L)) <$> Build.finish c.program
  else some (.error .Order)
end Program

/-! ## A holder -/
/-- The profile, the terms, the digest of the own keys and the own number; the salt and the plan until the request comes, and then the
run; the candidates and kept lanes of each slot, and the points of the key so far. -/
structure Holder where
  (profile : Profile) (terms : keys.Terms) (setup : Bytes) (me : ℕ) (layout : Layout)
  (waiting : Option (name.Salt × X.Plan)) (run : Option X.Run) (drawn kept : List (List ℕ)) (long short : List ℕ)
/-- What stands for kid in the salts and the request. -/
def standIn (p : Profile) (t : keys.Terms) : Tag := tagOf (digest "yedoma/profile" (p.bytes ++ termBytes t))
def salt (k : keys.Keys) (kid : Tag) (fresh : Bytes) : name.Salt :=
  ⟨kid, saltSetup k fresh, tagOf (digest "seed-engine/salt" (fresh ++ bytes kid.val ++ bytes k.«name».val ++ le 1 k.me.val)), none⟩
/-- The one formed request with these bytes. -/
def request (b : Bytes) : Except Abort name.Request := if h : ∃ r, Formed r ∧ requestBytes r = b then .ok h.choose else .error .Malformed
/-- ρ from its 256 bits. -/
def seed (words : List U64) : Bytes := (words.take 4).flatMap (le 8 ·.val)
/-- The points of A s₁ + s₂. -/
def image (rho : Bytes) (s : List ℕ) : List ℕ :=
  let t := (matrixVectorNTT (Mldsa.matrixOf ml65 real Mldsa.used rho) ((polys 5 s).map ntt)).map intt
  (List.range 1536).map fun i => ((t[i / 256]!)[i % 256]!.val + s[1280 + i]!) % q
/-- The forms of D: a constant less the line, plus 16^i times candidate i of the line. -/
def spread (k : Code) (sums all : List ℕ) : List ℕ := (List.range sums.length).map fun l =>
  ((0x44444 - k.keyConstant - sums[l]! + ∑ i ∈ Finset.range 5, (all[i * sums.length + l]! : Common.Fq) * 16 ^ i : Common.Fq)).val
/-- Candidate i of n is trit i plus three times trit n + i. -/
abbrev paired (y : List Common.Fq) (n : ℕ) : List ℕ := (List.range n).map fun i => (y[i]! + 3 * y[n + i]!).val
/-- A coefficient modulo p: the opened fold less the line and a constant. -/
abbrev shortPoint (k : Code) (fold sum : ℕ) : ℕ := (fold - (k.shortConstant + 4) - sum : ZMod 1021).val

namespace Holder
open Play
variable (h : Holder)
/-- A holder that waits for the request with the salt s, and its first message. -/
def begin (p : Profile) (k : keys.Keys) (s : name.Salt) (a : X.Plan × Layout) : Holder × Bytes :=
  (⟨p, k.terms, delta k, k.me.val, a.2, some (s, a.1), none, [], [], [], []⟩, bytes s.bytes.val)
/-- Order unless profile and keys are plain and the keys have the dealer and the holders that the caller names by their public keys. -/
def new (p : Profile) (k : keys.Keys) (dealer : Option Bytes) (kems : List Bytes) (fresh : Bytes) : Option (Except Abort (Holder × Bytes)) :=
  if p.Sealed ∨ k.«seal».isSome ∨ ¬ Recorded k dealer kems then some (.error .Order) else
  (·.map (begin p k (salt k (standIn p k.terms) fresh))) <$> program p k.terms
/-- The same for a sealed profile on sealed keys. It also gives the keys, whose count rises unless the call refuses. -/
def sealed (p : Profile) (k : keys.Keys) (dealer : Option Bytes) (kems : List Bytes) (fresh : Bytes) :
    Option (Except Abort (Holder × Bytes) × keys.Keys) :=
  if ¬ p.Sealed ∨ k.«seal».isNone ∨ ¬ Recorded k dealer kems then some (.error .Order, k) else
  (fun o => match o, sealedSalt k (standIn p k.terms) (standIn p k.terms) fresh with
    | .ok a, .ok s => (.ok (begin p k s.1 a), s.2)
    | .error e, _ | _, .error e => (.error e, k)) <$> program p k.terms
/-- After the cubes: the candidates, and the forms of D. -/
def candidates (x : Slot) : Plays (Except Abort (List ℕ)) := do
  let n := x.short.count
  let (a, b, c) := (← residues q x.a, ← residues q x.squares, ← (← shown).residues q x.cubes)
  need (a.length = c.length ∧ b.length = c.length ∧ 2 * n ≤ c.length)
  match trits a b c (2 * n) with
  | .error e => pure (.error e)
  | .ok y => do
    let all := paired y n
    let line ← h.layout.dealing.mixed x.long
    need (n = 5 * line.length ∧ ∀ a ∈ line, a < q)
    Pieces.give x.opened (spread h.layout.code line all)
    pure (.ok all)
/-- The lines modulo q absorb what has opened. -/
def absorb : Plays Unit := do
  let D := h.layout.dealing
  D.enter h.me true (← h.layout.slots.foldlM (init := D.blank) fun all x => do
    D.absorb h.me x.long (← Pieces.opened (← shown) x.opened) all)
/-- The first lanes whose top is not zero, up to the count of the slot. -/
def keptLanes (x : Slot) : Plays (List ℕ) := do
  need (6 ≤ x.digits.length ∧ x.short.count < lanes)
  (List.range x.short.count).foldlM (init := []) fun out l => do
    if out.length < x.count then
      pure (if (← Pieces.number (← shown) (x.digits.drop 6) l) ≠ 0 then out ++ [l] else out)
    else pure out
/-- The kept candidates of slot number s, or false if they do not suffice. -/
def pick (x : Slot) (s : ℕ) : Plays (Bool × Holder) := do
  let kept ← keptLanes x
  if kept.length < x.count then pure (false, h) else do
    let points ← kept.mapM (entry (← entry h.drawn s))
    givePicks x.picks kept
    need (h.long.length < lanes ∧ h.kept.length < lanes)
    let h := { h with kept := h.kept ++ [kept] }
    x.inLong.elim (pure (true, { h with long := h.long ++ points })) fun w => do
      giveResidues w.1 points
      pure (true, h)
/-- The points modulo p of slot number s. -/
def points (x : Slot) (s : ℕ) : Plays Holder := do
  let sums ← h.layout.dealing.mixed x.short
  let kept ← entry h.kept s
  need (x.digits.length = 10 ∧ x.count < lanes ∧ h.long.length < lanes ∧ h.short.length < lanes ∧ ∀ a ∈ sums, a < 1021)
  let out ← (List.range x.count).mapM fun i => do
    let l ← entry kept i
    let fold := (← Pieces.number (← shown) (x.digits.take 6) i) + 64 * (← Pieces.number (← shown) (x.digits.drop 6) l)
    pure (shortPoint h.layout.code fold (← entry sums l))
  match x.inLong, x.inShort with
  | some a, some b => do
    let moved ← residues q a.2
    giveResidues b.1 out
    pure { h with long := h.long ++ moved }
  | _, _ => pure { h with short := h.short ++ out }
/-- After ρ: the points of A s₁ + s₂. Test if ExpandA runs out of bytes. -/
def side : Plays (Except Abort Unit) := do
  let words ← (← shown).bits h.layout.rho
  need (4 ≤ words.length)
  if (expandA ml65 real Mldsa.used (seed words)).isSome then do
    need (2816 ≤ h.long.length ∧ ∀ a ∈ h.long, a < q)
    .ok <$> Pieces.give h.layout.t (image (seed words) h.long)
  else pure (.error .Test)
/-- What the next round needs. -/
def work : Plays (Except Abort Unit × Holder) := do
  let r ← done
  let (L, tops) := (h.layout, h.layout.tops)
  if r = 0 then do L.dealing.enter h.me false []; pure (.ok (), h)
  else if r = 2 then do
    let o ← L.slots.foldlM (init := Except.ok h.drawn) fun (o : Except Abort _) x => match o with
      | .ok drawn => do need (drawn.length < lanes); (·.map fun all => drawn ++ [all]) <$> h.candidates x
      | .error e => pure (.error e)
    pure (o.map fun _ => (), { h with drawn := o.toOption.getD [] })
  else if r = 3 then do h.absorb; pure (.ok (), h)
  else if r = tops then do
    let (good, h) ← L.slots.zipIdx.foldlM (init := (true, h)) fun (good, h) x => if good then h.pick x.1 x.2 else pure (false, h)
    pure (if good then .ok () else .error .Test, { h with drawn := [] })
  else if r = tops + 1 then (.ok (), ·) <$> L.slots.zipIdx.foldlM (init := h) fun h x => h.points x.1 x.2
  else if r = tops + 2 then (·, h) <$> h.side
  else pure (.ok (), h)
/-- A reply: the engine takes it, the holder works, and the engine sends. -/
def round (k : keys.Keys) (reply : Slice U8) : Option (Except Abort Bytes × Holder) :=
  h.run.elim (some (.error .Order, h)) fun r => do
    let (o, r) ← take k reply r
    if let .error e := o then pure (.error e, h) else
    let ((o, h), r) ← { h with run := none }.work r
    if let .error e := o then pure (.error e, h) else
    let (o, r) ← send k r
    pure (o, { h with run := some r })
/-- The request, which has no body. -/
def join (k : keys.Keys) (s : name.Salt) (P : X.Plan) (incoming : Bytes) : Option (Except Abort Bytes × Holder) :=
  match request incoming with
  | .error e => some (.error e, h)
  | .ok r => if r.body.val = [] then (fun o => (o.map (·.2), { h with run := o.toOption.map (·.1) })) <$> start k s r [] P
    else some (.error .Order, h)
/-- Each refusal ends the key generation for good. -/
def stop : Holder := { h with run := none, drawn := [], long := [], short := [] }
/-- Takes the request, and then each reply but the last. Order on keys with another digest than those of the first call. -/
def step (k : keys.Keys) (incoming : Slice U8) : Option (Except Abort Bytes × Holder) :=
  let h' := { h with waiting := none }
  (fun a => (a.1, if a.1.toOption = none then a.2.stop else a.2)) <$>
    if delta k ≠ h.setup then some (.error .Order, h') else
      h.waiting.elim (h'.round k incoming) fun w => h'.join k w.1 w.2 (bytes incoming.val)
def waits : Option Bool := h.run.elim (some false) fun r => (Play.waits r).map (·.1)
/-- The share after a pass. Test if ExpandA runs out of bytes. The step is none unless the points are formed. The code does not test this,
and KeygenReturns shows it under the laws. -/
def share (last : Digest) : Plays (Except Abort Share) := do
  let t ← Pieces.opened (← shown) h.layout.t
  let words ← (← shown).bits h.layout.rho
  need (4 ≤ words.length ∧ t.length = 1536 ∧ h.setup.length = 64 ∧ h.short.length < lanes)
  let G : Group := ⟨h.profile, h.terms.holders, tagOf (digest "seed-engine/keyname" (bytes last.val)), seed words, t⟩
  if G.Expands then do
    let short ← (List.range h.layout.slots.length).mapM fun r => do
      pure (h.short ++ (← (h.layout.slots.filterMap (·.inShort)).mapM fun w => do residues 1021 (← entry w.2 r)).flatten)
    let s : Share := ⟨G, h.me, h.long, short, .Run, tagOf []⟩
    need s.Formed
    pure (.ok (s.bind .Run h.setup))
  else pure (.error .Test)
/-- Takes the reply to Verdict. -/
def finish (reply : Slice U8) : Option (Except Abort Share) :=
  h.run.elim (some (.error .Order)) fun r => do
    match ← Play.finish reply r with
    | (.ok last, r) => (·.1) <$> h.share last r
    | (.error e, _) => pure (.error e)
end Holder

/-! ## The coordinator -/
structure Host where (profile : Profile) (terms : keys.Terms) (setup : Digest) (plan : Option X.Plan) (relay : Option X.Relay)
namespace Host
def new (p : Profile) (t : keys.Terms) (setup : Digest) : Option (Except Abort Host) :=
  (·.map fun a => ⟨p, t, setup, some a.1, none⟩) <$> program p t
/-- Takes the salts and gives the request for each holder, and then takes messages and gives replies. -/
def round (h : Host) (m : Slice (alloc.vec.Vec U8)) : Option (Except Abort (List Bytes) × Host) :=
  match h.relay, h.plan with
  | some c, _ => (fun a => (a.1, { h with relay := if a.1.toOption = none then none else some a.2 })) <$> Pass.round m c
  | none, none => some (.error .Order, h)
  | none, some P =>
    let h := { h with plan := none }
    if m.val.length ≠ h.terms.n.val then some (.error .Order, h)
    else if ∃ b ∈ m.val, b.val.length ≠ 64 then some (.error .Malformed, h) else
      let r : name.Request := ⟨standIn h.profile h.terms, h.setup, word32 (2 ^ h.terms.n.val - 1), 0#u32, vec [],
        vec (m.val.map fun b => tagOf (bytes b.val))⟩
      (fun c => (.ok (.replicate h.terms.n.val (requestBytes r)), { h with relay := some c })) <$> Pass.new P (tagOf (rid r []))
end Host

/-! ## Readings of the code's values -/
def First.of (count : Usize) (l : Array deal.Lines 2#usize) (trits : Wire × Wire × Public) (opened : alloc.vec.Vec (Wire × Public)) : First :=
  ⟨count.val, .of l.val[0], .of l.val[1], trits.1, trits.2.1, trits.2.2, opened.val⟩
def Slot.of (x : keygen.Slot) : Slot :=
  ⟨.of x.count x.lines x.trits x.opened, x.picks, x.digits.val, x.long, x.short.map fun w => (w.1, w.2.val)⟩
def IsLayout (l : keygen.Layout) (L : Layout) : Prop := IsCode l.code L.code ∧ L.code.Known ∧ IsDealing l.dealing L.dealing ∧
  l.slots.val.length ≤ 32 ∧ l.tops.val + 2 < late ∧ L = ⟨L.code, L.dealing, l.slots.val.map .of, l.tops.val, l.rho, l.t.val⟩
def IsHolder (c : keygen.Keygen) (h : Holder) : Prop := IsLayout c.layout h.layout ∧ h = ⟨.of c.profile, c.terms, bytes c.setup.val.val,
  c.me.val, h.layout, c.waiting, c.run, secrets c.drawn.val, c.kept.val.map (nats ·.val), secret c.long, secret c.short⟩
def IsHost (c : keygen.Host) (h : Host) : Prop := SeedEngine.Valid c.terms ∧ h = ⟨.of c.profile, c.terms, c.setup, c.plan, c.relay⟩
abbrev Same (a : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes a.val = b

/-- **The code follows these steps**, on plain and sealed keys on all sets and lists within FewKeys. -/
def KeygenFollows : Prop := Words64 → ∀ [Engine],
  (∀ c k dealer kems (fresh : Tag), Either k → FewKeys kems →
    Tells (keygen.Keygen.new c (k, dealer, kems) fresh) (Holder.new (.of c) k (keyBytes dealer) (owned kems.val) (bytes fresh.val))
      (Matches fun a b => IsHolder a.1 b.1 ∧ Same a.2 b.2) ∧
    Follows (keygen.Keygen.sealed c (k, dealer, kems) fresh) (Holder.sealed (.of c) k (keyBytes dealer) (owned kems.val) (bytes fresh.val))
      (Matches fun a b => IsHolder a.1 b.1 ∧ Same a.2 b.2) Eq) ∧
  (∀ c h, IsHolder c h → Tells (keygen.Keygen.waits_for_verdict c) h.waits Eq ∧ ∀ b : Slice U8,
    (∀ k, Either k → Follows (keygen.Keygen.step c k b) (h.step k b) (Matches Same) IsHolder) ∧
    Tells (keygen.Keygen.finish c b) (h.finish b) (Matches fun x s => GroupSound x.group ∧ Share.of x = s)) ∧
  (∀ c t setup, Tells (keygen.Host.new c t setup) (Host.new (.of c) t setup) (Matches IsHost)) ∧
  ∀ c h m, IsHost c h → Follows (keygen.Host.round c m) (h.round m) (Matches (owned ·.val = ·)) IsHost

end Refine.Yedoma.Keygen
