import Refine.FrazilLarge.Statement.Batch
import Refine.FrazilLarge.Statement.Dealer
import Refine.LargeEngine.Statement.List
import Rust.FrazilLargeRun.Funs.Keygen
/-! # Key generation

Section 2 and the stored key of section 7 in specs/frazil-large.md. The programs are scripts. The calls of a run and of a relay are taken as
they return, and at a pass the outputs have the sizes of the program. After an error a holder answers each call with Order. Profiles with few
signers are taken here. The claims speak of one call at a time. None follows a history, and that finish and a salt serve once rests on moves of values,
which the translation drops. -/
noncomputable section
namespace Refine.FrazilLarge.Generation
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical Script
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open frazil_large.keygen (Keygen Host First Stage)
open large_engine.base (Ring Data)
open large_engine.points (Terms)
open large_engine.program (Program Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used matrixOf read)

/-! ## Programs -/
/-- W. -/
def wiresOf (p : Profile) : ℕ := if p.absent then 4 * upTo (upTo 2816 (valuesOf p)) 4 else upTo 2816 (valuesOf p)
/-- The table of the values 0 to 8. -/
def nine : frazil.tables.Table := let (a, b) := (855175710492#u64, 977343669134#u64)
  ⟨40#usize, vec ([(a, 7#u8), (a, 7#u8), (a, 7#u8), (a, 8#u8), (a, 8#u8), (a, 8#u8), (a, 7#u8), (b, 8#u8), (0#u64, 8#u8)] ++
    [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8].map (0#u64, ·))⟩
def first (p : Profile) : Calls First := do
  let W := wiresOf p
  let packed ← keep (← raised .Wide 0 W (← digitForms nine (← bits 44 W)) none) none
  let equal ← part (← byValues (linear packed) .Equal) 0 2816
  let stored ← if p.absent then do part (← byValues (linear packed) .Rows) 0 704 else pure equal
  let s ← sum [(equal, 1)] (2 ^ 64 - 4)
  let s₁ ← part s 0 1280
  let twelve ← sum [(← part s 1280 1536, 12)] 0
  let whole ← byValues (star (← join [s₁, twelve]) s 256 11) (.Same .Equal)
  let held ← part whole 0 128
  let squares ← (List.range' 1 127).mapM fun i => (fun x => (x, x)) <$> part whole i 1
  let gamma ← byValues (linear held) (.Same .OnePlain)
  let spread ← byValues (products squares) (.Same .OnePlain)
  let drawn ← (List.range 64).mapM (drawnBit · 1)
  let ρ ← byValues (products (drawn.map (·.2))) .Slots
  let masks ← ([(Ring.Wide, false), (.Wide, true), (.Q, false), (.Q, false), (.Q, false), (.Q, false), (.Q, true)] : List (Ring × Bool)).mapM fun x =>
    if x.2 then chosen x.1 .Equal 12 else chosen x.1 .Lanes W
  pure ⟨packed, equal, stored, gamma, spread, ρ, vec (drawn.map (·.1)), vec masks, ← source .Bit .OneWhole 32⟩
/-- The levels of the comparisons, on halves of these sizes. -/
def levels : List ℕ → Wire → Wire → Calls Wire
  | [], lt, _ => pure lt
  | h :: l, lt, eq => do
    let low ← part lt 0 h
    let high ← part lt h h
    let top ← part eq h h
    let lt ← keep [(top, low)] (some high)
    levels l lt (← if l = [] then pure eq else do keep [(top, ← part eq 0 h)] none)
def second (p : Profile) : Calls (List Wire) := do
  let gap ← given .Q .Lanes (4 * wiresOf p)
  let picks ← given .Q .Lanes (turnsOf p)
  let x ← given .Bit .Lanes 128
  let y ← given .Bit .Lanes 128
  let key ← byValues (linear gap) .Equal
  let stored ← if p.absent then do byValues (linear (← part key 0 1280)) (.Same .OnePlain) else turns p picks key
  let lt ← keep [(y, ← sum [(x, 1)] 1)] none
  pure [key, stored, ← levels [64, 32, 16, 8, 4, 2] lt (← sum [(x, 1), (y, 1)] 1)]

/-! ## Names and public values -/
/-- The parts of the four lists. -/
def partsOf (p : Profile) (i : ℕ) : List large_engine.list.Part :=
  let (f, d) := (p.terms.f, word (deg p.terms))
  if i = 1 then [⟨.Wide, word (wiresOf p), d⟩, ⟨.Wide, 1#usize, f⟩] else if i = 2 then [⟨.Bit, 1#usize, d⟩, ⟨.Wide, 12#usize, d⟩, ⟨.Q, 12#usize, d⟩]
  else if i = 3 then [⟨.Bit, 32#usize, f⟩] else [⟨.Q, word (upTo 1536 p.terms.slots.val), word (deg p.terms + p.terms.slots.val - 1)⟩]
/-- nm, and what stands for kid. -/
def named (g : Bytes) (i : ℕ) (y : List Vector) : Bytes := digest "frazil-large/keygen" (g ++ le 1 i ++ y.flatMap Vector.bytes)
def standIn (p : Profile) : Bytes := digest "frazil-large/profile" (profileBytes p)
/-- The planes of part i of a list, and value v of wire t in shown slots. -/
def partNo (y : List Vector) (i : ℕ) : Grid := (y.getD i none).grid
def valueOf (ρ : Ring) (g : Grid) (v t : ℕ) : ℕ := (outAt ρ (v % 4) (g.point ρ (v / 4) t) % size ρ).toNat
/-- In: from values to the point of a holder on the wire of degree under κ. -/
def enter (ρ : Ring) (t : Terms) (j : ℕ) : Mat := ⟨coords ρ, lanes ρ * t.slots.val, fun c v =>
  coord ρ (weightAt ((List.range t.slots.val).map (slotAt ρ)) (pointAt t ρ j) (v / lanes ρ) * laneIn ρ (v % lanes ρ)) c⟩
/-- ρ from the slots of list 3, and the number k with its six digits reversed, for the lanes 2k and 2k + 1. -/
def seedOf (g : Grid) : Bytes := (List.range 8).flatMap fun c => pack 1 (g.shown .Bit 1 c)
def place (i : ℕ) : ℕ := ∑ b ∈ Finset.range 6, ((i / 2).testBit b).toNat * 2 ^ (5 - b)
/-- The group, from ρ and the slots of list 4. -/
def groupOf (p : Profile) (setup ν ρ : Bytes) (y : List Vector) : Except Abort Group :=
  let t := (List.range 1536).map fun i => low .Q 23 ((partNo y 0).val (i % p.terms.slots.val) (i / p.terms.slots.val))
  if h : ∃ g, FitGroup g ∧ groupBytes g = profileBytes p ++ setup ++ named ν 5 y ++ ρ ++ pack 23 t then .ok h.choose else .error .Test
/-- The one request for all holders with these bytes. -/
def requestOf (p : Profile) (b : Bytes) : Except Abort Request :=
  if h : ∃ r : Request, r.salts.val.length = p.terms.n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = b then .ok h.choose else .error .Malformed
/-- The masks r and m, in both rings. -/
def masks (p : Profile) (fresh kept request : Bytes) : List Vector :=
  let (t, W, κ) := (oracle "frazil-large/masks" (fresh ++ kept ++ request), wiresOf p, p.terms.slots.val)
  let r (v i : ℕ) : ℤ := (number (read t (5 * (v * W + i)) 5) % 2 ^ 33 : ℕ)
  let m (_ k : ℕ) : ℤ := (number (read t (20 * κ * W + 7 * k) 7) : ℕ)
  [some (.Wide, ⟨4 * κ, W, r⟩), some (.Wide, ⟨1, 12, m⟩)] ++ (List.range 4).map (fun b => some (.Q, ⟨κ, W, fun s => r (4 * s + b)⟩)) ++ [some (.Q, ⟨1, 12, m⟩)]

/-! ## A holder -/
/-- The points that a holder keeps. key and turns come from the second batch. -/
structure Kept where (equal stored gamma bits : Grid) (masks : List Grid) (tests seed key turns : Grid)
def kept (x : keygen.Kept) : Kept := ⟨seen .Wide x.equal, seen .Wide x.stored, seen .Wide x.gamma, seen .Bit x.bits, x.masks.val.map (seen .Q),
  seen .Wide x.tests, seen .Bit x.seed, seen .Q x.key, seen .Q x.turns⟩
def IsKept (x : keygen.Kept) (y : Kept) : Prop := Holds .Wide x.equal y.equal ∧ Holds .Wide x.stored y.stored ∧ Holds .Wide x.gamma y.gamma ∧
  Holds .Bit x.bits y.bits ∧ List.Forall₂ (Holds .Q) x.masks.val y.masks ∧ Holds .Wide x.tests y.tests ∧ Holds .Bit x.seed y.seed ∧
  Holds .Q x.key y.key ∧ Holds .Q x.turns y.turns
def sizes (g : Grid) : ℕ × ℕ := (g.planes, g.count)
/-- The sizes of these points, where late says that the second batch has passed. -/
def Sizes (p : Profile) (late : Prop) (y : Kept) : Prop := let W := wiresOf p
  [y.equal, y.stored, y.gamma, y.bits, y.tests, y.seed].map sizes = [(8, 2816), (8, if p.absent then 704 else 2816), (8, 128), (8, 128), (8, 12), (8, 32)] ∧
  y.masks.map sizes = [(1, W), (1, W), (1, W), (1, W), (1, 12)] ∧ [y.key, y.turns].map sizes = if late then [(1, 2816), (1, 1280)] else [(1, 0), (1, 0)]
/-- The own points fit the parts of list i. -/
def Owns (p : Profile) (i : ℕ) (own : List Data) : Prop :=
  ∃ v, AreData own v ∧ List.Forall₂ (fun x (y : large_engine.list.Part) => ∃ g, x = some (y.ring, g) ∧ sizes g = (coords y.ring, y.count.val)) v (partsOf p i)
def ownOf (K : Keygen) : List Vector := epsilon (AreData K.own.val)
structure FitHolder (K : Keygen) : Prop where
  row : Listed K.profile ∧ nats K.caps.val = [138100, 1912958658]
  stage : let has (late : Prop) := ∃ x ∈ K.kept, IsKept x (kept x) ∧ Sizes K.profile late (kept x)
    match K.stage with
    | .Opened _ => has False ∧ Owns K.profile 1 K.own.val
    | .Second _ _ => has False
    | .Listed i => 2 ≤ i.val ∧ i.val ≤ 4 ∧ has True ∧ Owns K.profile i.val K.own.val
    | .First _ w => w.bits.val.length = 64 ∧ w.masks.val.length = 7
    | _ => True
/-- The keys have the digest that the holder keeps, and its terms. Keys with this digest and other terms would be a collision, and no claim covers them. -/
def On (K : Keygen) (k : Keys) : Prop := LargeEngine.Fit k ∧ keptOf k = bytes K.keys.val.val ∧ k.terms = K.profile.terms
/-- The holder has stopped. -/
def Stopped (K K' : Keygen) : Prop := K'.stage = .Ended ∧ K'.kept = none ∧ K'.own.val = [] ∧ K'.profile = K.profile ∧ K'.caps = K.caps ∧ K'.keys = K.keys
/-- The outputs of the first batch: what is kept, and the own points of list 1. -/
def Passed₁ (p : Profile) (r : Run) (w : First) (y : Kept) (own : List Vector) : Prop := let W := wiresOf p
  ∃ packed spread ρ mask, ∃ bit : ℕ → Grid, Sizes p False y ∧ Shows .Wide r [w.packed] 0 8 W packed ∧ Shows .Wide r [w.spread] 0 8 1 spread ∧
    Shows .Wide r [w.rho] 0 8 p.terms.slots.val ρ ∧ Shows .Wide r w.masks.val 0 8 W mask ∧ (∀ i < 64, Shows .Bit r w.bits.val i 8 1 (bit i)) ∧
    Shows .Wide r [w.equal] 0 8 2816 y.equal ∧ Shows .Wide r [w.stored] 0 8 y.stored.count y.stored ∧ Shows .Wide r [w.gamma] 0 8 128 y.gamma ∧
    Shows .Wide r w.masks.val 1 8 12 y.tests ∧ Shows .Bit r [w.seed] 0 8 32 y.seed ∧ (∀ i < 5, ∀ g ∈ y.masks[i]?, Shows .Q r w.masks.val (2 + i) 1 g.count g) ∧
    y.bits = ⟨8, 128, fun c i => (bit (place i)).val c 0⟩ ∧ own = [some (.Wide, packed.addScaled mask 1), some (.Wide, .ofPoints .Wide 1 fun _ =>
      ρ.point .Wide 0 0 + laneIn .Wide 0 * y.gamma.point .Wide 0 0 + laneIn .Wide 1 * spread.point .Wide 0 0)]
/-- The given vectors of the second batch, from the slots of list 1. -/
def givenOf (p : Profile) (j : ℕ) (y : Kept) (shown : List Vector) : List Vector :=
  let W := wiresOf p
  let gap := (enter .Q p.terms j).times ⟨p.terms.slots.val, 4 * W, fun s i => (valueOf .Wide (partNo shown 0) (4 * s + i / W) (i % W) : ℤ) - 4⟩
  let bound (b i : ℕ) : ℕ := (valueOf .Wide (partNo shown 1) b 0 + if i % 2 = 0 then 1 else 2 ^ 64 - [138100, 1912958658][b]!) % 2 ^ 64
  [some (.Q, { gap with val := fun c i => gap.val c i - (y.masks.getD (i / W) (.zero 0 0)).val 0 (i % W) }),
    some (.Q, ⟨1, turnsOf p, (enter .Q p.terms j).val⟩), some (.Bit, y.bits),
    some (.Bit, (enter .Bit p.terms j).times ⟨valuesOf p, 128, fun b i => if b < 2 then ((bound b i).testBit (place i)).toNat else 0⟩)]
/-- The own points of list 2, for the weights c. -/
def testsOf (y : Kept) (under : Grid) (c : List ℕ) : List Vector :=
  let plus (g x : Grid) (a : ℤ) : Grid := { g with val := fun e k => g.val e k + ∑ i ∈ Finset.range 2816, (x.val e i + a) * (c.getD (2816 * k + i) 0 : ℕ) }
  [some (.Bit, (under.part 0 1).addScaled (under.part 1 1) 1), some (.Wide, plus y.tests y.equal 0), some (.Q, plus (y.masks.getD 4 (.zero 0 0)) y.key 4)]
/-- The tests on list 2. -/
def Judged (D : List ℕ) (shown : List Vector) : Prop :=
  (∀ b < 2, valueOf .Bit (partNo shown 0) b 0 + (if D[b]! < [138100, 1912958658][b]! then 1 else 0) = 1) ∧
  ∀ k < 12, low .Wide 64 ((partNo shown 1).val 0 k) % q = low .Q 23 ((partNo shown 2).val 0 k)
/-- The own points of list 4. -/
def publicPoints (p : Profile) (j : ℕ) (y : Kept) (ρ : Bytes) : List Vector := let κ := p.terms.slots.val
  [some (.Q, (enter .Q p.terms j).times ⟨κ, upTo 1536 κ, fun s i => ((publicOf ρ (y.key.val 0 ·)).getD (κ * i + s) 0 : ℕ)⟩)]
/-- The stored points: s modulo 2^17, Γ and the turns. -/
def IsStored (y : Kept) (v : key.Vectors) : Prop :=
  Holds .Small v.ring { y.stored with val := fun c i => low .Small 17 (y.stored.val c i - if c = 0 then 4 else 0) } ∧ Holds .Wide v.gamma y.gamma ∧
    Holds .Q v.turns y.turns
/-- The engine takes the first half of the fresh bytes. -/
def half (fresh : Digest) : Array U8 32#usize := arr 32#usize (fixed _ fresh.val)
abbrev Step := Result (core.result.Result (alloc.vec.Vec U8) Abort × Keygen)
def Fails (call : Step) (K : Keygen) (e : Abort) : Prop := call ⦃ r K' => r = .Err e ∧ Stopped K K' ⦄
/-- The call sends b and moves to a state that meets c. -/
def Sends (call : Step) (b : Bytes) (c : Keygen → Prop) : Prop := call ⦃ r K' => (∃ v, r = .Ok v ∧ bytes v.val = b) ∧ FitHolder K' ∧ c K' ⦄
/-- The call ends as the start z of a run does. -/
def Joins (call : Step) (K : Keygen) (z : Result (core.result.Result (Run × alloc.vec.Vec U8) Abort)) (next : Run → Keygen → Prop) : Prop :=
  ∀ x, z = .ok x → match x with
    | .Ok x => Sends call (bytes x.2.val) (next x.1)
    | .Err e => Fails call K e
/-- The call ends as the step z of a run does, up to its pass. -/
def Goes (call : Step) (K : Keygen) (z : Result (core.result.Result (Option (alloc.vec.Vec U8)) Abort × Run)) (stage : Run → Stage)
    (pass : Run → Digest → Prop) : Prop := ∀ x r, z = .ok (x, r) → match x with
  | .Err e => Fails call K e
  | .Ok (some out) => Sends call (bytes out.val) (· = { K with stage := stage r })
  | .Ok none => ∀ g, Run.digest r = .ok (.Ok g) → pass r g
/-- The call ends as a test does. -/
def After {α : Type} (call : Step) (K : Keygen) (x : Except Abort α) (next : α → Prop) : Prop := match x with
  | .ok a => next a
  | .error e => Fails call K e

/-! ## Claims -/
/-- **The programs are these scripts.** -/
def Programs : Prop := Words64 → ∀ p, Listed p → keygen.first p = (Program.new p.terms >>= ends (first p)) ∧
  (fun | .Ok x => .Ok (x.1.val, x.2) | .Err e => .Err e) <$> keygen.second p = (Program.new p.terms >>= ends (second p))

/-- **The start, other keys and calls out of turn.** On bytes that are all zero the salt lacks the name of the keys, so that Refine.LargeEngine.Starts refuses
it on them, and its value is left open. -/
def Starts : Prop := Words64 →
  (∀ (p : Profile) kems k (fresh : Digest), p.terms.f.val < 2 ^ 62 → LargeEngine.Fit k → Keygen.new p kems k fresh ⦃ r => match r with
    | .Ok (K, out) => FitHolder K ∧ On K k ∧ Serves k p ∧ Recorded k (owned kems.val) ∧ K.profile = p ∧ K.without.val = 0 ∧ K.kept = none ∧ K.own.val = [] ∧
        bytes K.view.val = zeros 64 ∧ nats K.shown.val = [0, 0] ∧ bytes K.rho.val = zeros 32 ∧ ∃ s, K.stage = .Salted s ∧ bytes s.kid.val = standIn p ∧
        (s.setup = k.«name» ↔ ¬ Unfilled (bytes fresh.val)) ∧ bytes s.bytes.val = saltFor k (standIn p) (bytes fresh.val) ∧ out.val = s.bytes.val
    | .Err e => e = .Order ∧ ¬ (Listed p ∧ Serves k p ∧ Recorded k (owned kems.val)) ⦄) ∧
  ∀ K k (b : Slice U8) fresh, LargeEngine.Fit k → Keygen.waits_for_end K ⦃ r => (r = true ↔ K.stage = .Listed 4#usize) ⦄ ∧
    (keptOf k ≠ bytes K.keys.val.val ∨ K.stage = .Ended ∨ K.stage = .Listed 4#usize → Fails (Keygen.step K k b fresh) K .Order)

/-- **The batches,** on all replies under 2^56 bytes. The first call refuses bytes that give the salt of the start again. The pass of the second one asks that the stream of weights holds enough good strings. -/
def Batches : Prop := Words64 → ∀ K k (b : Slice U8) (fresh : Digest), FitHolder K → On K k → b.val.length < 2 ^ 56 →
  let (p, call, j) := (K.profile, Keygen.step K k b fresh, k.me.val)
  match K.stage with
  | .Salted s => After call K (test (saltFor k (standIn p) (bytes fresh.val) ≠ bytes s.bytes.val) .Used) fun _ =>
    After call K (requestOf p (bytes b.val)) fun q => ∀ x, keygen.first p = .ok x → match x with
    | .Err e => Fails call K e
    | .Ok (w, P) => After call K (test (q.body.val = []) .Order) fun _ => ∃ C : alloc.vec.Vec Data,
      AreData C.val (masks p (bytes fresh.val) (keptOf k) (bytes b.val)) ∧
      Joins call K (Run.start k P q s (.new _, C) (half fresh)) fun r K' => K' = { K with stage := .First r w }
  | .First r w => Goes call K (Run.step r k b (half fresh)) (.First · w) fun r g => ∀ y own, Passed₁ p r w y own →
    let ν := named (bytes g.val) 0 []; let salt := saltFor k (standIn p) (bytes fresh.val)
    Sends call (listSent k ν own ++ salt) fun K' => K' = { K with stage := K'.stage, kept := K'.kept, view := K'.view, own := K'.own } ∧
      (∃ s, K'.stage = .Opened s ∧ bytes s.kid.val = standIn p ∧ s.setup = k.«name» ∧ bytes s.bytes.val = salt) ∧
      (∃ x ∈ K'.kept, IsKept x y) ∧ bytes K'.view.val = ν ∧ AreData K'.own.val own
  | .Opened s => let len := handedBytes (partsOf p 1) + 32
    After call K (listTaken k (bytes K.view.val) (partsOf p 1) (ownOf K) ((bytes b.val).take len)) fun shown =>
    After call K (requestOf p ((bytes b.val).drop len)) fun q => ∀ x, keygen.second p = .ok x → match x with
    | .Err e => Fails call K e
    | .Ok (w, P) => let D := [valueOf .Wide (partNo shown 1) 0 0, valueOf .Wide (partNo shown 1) 1 0]
      After call K (test (bytes q.body.val = named (bytes K.view.val) 1 shown) .Order *> test (2 ^ 64 - 1 ∉ D) .Test) fun _ =>
      ∀ y ∈ K.kept, ∃ G : alloc.vec.Vec Data, AreData G.val (givenOf p j (kept y) shown) ∧
      Joins call K (Run.start k P q s (G, .new _) (half fresh)) fun r K' => K' = { K with stage := .Second r w, shown := K'.shown } ∧ nats K'.shown.val = D
  | .Second r w => Goes call K (Run.step r k b (half fresh)) (.Second · w) fun r g => ∀ y ∈ K.kept, ∀ key turns under c,
    Shows .Q r w.val 0 1 (valuesOf p * wiresOf p) key → Shows .Q r w.val 1 1 1280 turns → Shows .Bit r w.val 2 8 2 under →
    let ν := named (bytes g.val) 2 []; let y' := { kept y with key := key.part 0 2816, turns }
    manyBelowQ (oracle "frazil-large/weights" ν) (12 * 2816) 0 = some c →
    Sends call (listSent k ν (testsOf y' under c.1)) fun K' => K' = { K with stage := .Listed 2#usize, kept := K'.kept, view := K'.view, own := K'.own } ∧
      (∃ x ∈ K'.kept, IsKept x y') ∧ bytes K'.view.val = ν ∧ AreData K'.own.val (testsOf y' under c.1)
  | _ => True

/-- **The lists 2 to 4,** on all replies. The share comes in the stage of the last list alone, and it is made on these keys if they serve the profile. -/
def Lists : Prop := Words64 → ∀ K k (b : Slice U8), FitHolder K → On K k → ∀ y ∈ K.kept, let (p, ν) := (K.profile, bytes K.view.val)
  (∀ fresh i, K.stage = .Listed i → i.val < 4 → let call := Keygen.step K k b fresh
    After call K (listTaken k ν (partsOf p i.val) (ownOf K) (bytes b.val)) fun shown =>
    let ρ := if i.val = 2 then bytes K.rho.val else seedOf (partNo shown 0)
    let own := if i.val = 2 then [some (.Bit, (kept y).seed)] else publicPoints p k.me.val (kept y) ρ
    After call K (test (if i.val = 2 then Judged (nats K.shown.val) shown else (expandA ml65 real used ρ).isSome) .Test) fun _ =>
    Sends call (listSent k (named ν (i.val + 1) shown) own) fun K' =>
      K' = { K with stage := .Listed (word (i.val + 1)), view := K'.view, own := K'.own, rho := K'.rho } ∧
      bytes K'.view.val = named ν (i.val + 1) shown ∧ AreData K'.own.val own ∧ bytes K'.rho.val = ρ) ∧
  ∀ (stored : Slice Digest) (fresh : Array U8 32#usize), K.stage = .Listed 4#usize → Serves k p → Keygen.finish K k stored b fresh ⦃ r =>
    Matches (fun sh g => IsNew g k sh.vectors (bytes fresh.val) sh ∧ IsStored (kept y) sh.vectors ∧ FitShare sh ∧ MadeOn sh k) r do
      let g ← groupOf p (bytes k.«name».val) ν (bytes K.rho.val) (← listTaken k ν (partsOf p 4) (ownOf K) (bytes b.val))
      test (g.tr ∉ stored.val) .Used
      pure g ⦄
/-- **No share out of turn or on other keys.** -/
def Ends : Prop := Words64 → ∀ K k stored b fresh, LargeEngine.Fit k → K.stage ≠ .Listed 4#usize ∨ K.kept = none ∨ keptOf k ≠ bytes K.keys.val.val →
  Keygen.finish K k stored b fresh = .ok (.Err .Order)

/-! ## The coordinator's part -/
abbrev Round := Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort × Host)
def FitHost (H : Host) : Prop := Listed H.profile ∧ H.number.val ≤ 5 ∧ ∀ r ∈ H.relay, LargeEngine.Formed r.plan ∧ 1 ≤ H.number.val
def Halts (call : Round) (H : Host) (e : Abort) : Prop := call ⦃ r H' => r = .Err e ∧ H' = { H with relay := none, number := 5#usize } ⦄
def Replies (call : Round) (l : List Bytes) (c : Host → Prop) : Prop := call ⦃ r H' => (∃ v, r = .Ok v ∧ owned v.val = l) ∧ FitHost H' ∧ c H' ⦄
/-- The call starts a relay on the plan of x, for the salts that end the messages, and appends the request to the replies l. -/
def Asks {α : Type} (call : Round) (H : Host) (x : Result (core.result.Result (α × Plan) Abort)) (body : Bytes) (m l : List Bytes) : Prop :=
  ∀ y, x = .ok y → match y with
  | .Err e => Halts call H e
  | .Ok y => ∃ q : Request, bytes q.kid.val = standIn H.profile ∧ q.setup = H.setup ∧ bytes q.body.val = body ∧
    digests q.salts = m.map (fun b => b.drop (b.length - 64)) ∧ ∀ z, Relay.new y.2 q = .ok z → match z with
    | .Err e => Halts call H e
    | .Ok r => LargeEngine.Formed r.plan → Replies call (l.map (· ++ requestBytes q)) (· = { H with relay := some r, number := word (H.number.val + 1) })
/-- **The host,** on all messages, where plans and relays return and a relay keeps a plan with the engine's rules of shape. -/
def Hosts : Prop := Words64 →
  (∀ (p : Profile) setup, p.terms.f.val < 2 ^ 62 → Host.new p setup ⦃ r => match r with
    | .Ok H => FitHost H ∧ H.profile = p ∧ H.setup = setup ∧ H.relay = none ∧ H.number.val = 0 ∧ bytes H.view.val = zeros 64 ∧
        bytes H.rho.val = zeros 32 ∧ H.group = none
    | .Err e => e = .Order ∧ ¬ Listed p ⦄) ∧
  ∀ H (m : Slice (alloc.vec.Vec U8)), FitHost H → Host.impl.group H = .ok H.group ∧
    let (p, i, ν, call, l) := (H.profile, H.number.val, bytes H.view.val, Host.round H m, owned m.val)
    match H.relay with
    | some r => ∀ x r', Relay.impl.round r m = .ok (x, r') → LargeEngine.Formed r'.plan → match x with
      | .Err e => Halts call H e
      | .Ok out => Replies call (owned out.val) fun H' => if r'.stopped = false ∧ r'.round.val = rounds r'.plan then
          H' = { H with relay := none, view := H'.view } ∧ bytes H'.view.val = named (bytes r'.view.val) (2 * (i - 1)) [] else H' = { H with relay := some r' }
    | none => let salted := if i < 2 then 64 else 0
      if 4 < i ∨ l.length ≠ p.terms.n.val then Halts call H .Order
      else if ∃ x ∈ l, x.length < salted ∨ i = 0 ∧ x.length ≠ 64 then Halts call H .Malformed
      else if i = 0 then Asks call H (keygen.first p) [] l (List.replicate l.length [])
      else match listRelayed p.terms (partsOf p i) (l.map fun x => x.take (x.length - salted)) with
        | .error e => Halts call H e
        | .ok (out, shown) => if i = 1 then Asks call H (keygen.second p) (named ν 1 shown) l out
          else if i = 4 then match groupOf p (bytes H.setup.val) ν (bytes H.rho.val) shown with
            | .error e => Halts call H e
            | .ok g => Replies call out (· = { H with number := 5#usize, group := some g })
          else Replies call out fun H' => H' = { H with number := word (i + 1), view := H'.view, rho := H'.rho } ∧
            bytes H'.view.val = named ν (i + 1) shown ∧ bytes H'.rho.val = if i = 3 then seedOf (partNo shown 0) else bytes H.rho.val

end Refine.FrazilLarge.Generation
