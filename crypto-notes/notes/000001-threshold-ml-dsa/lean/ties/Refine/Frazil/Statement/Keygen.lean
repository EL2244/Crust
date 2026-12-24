import Refine.Frazil.Statement.Digits
import Refine.Frazil.Statement.Families
import Refine.Frazil.Statement.Keys
import Refine.Frazil.Statement.Moved
import Refine.Frazil.Statement.Script
import Refine.SeedEngine.Statement.Name
import Rust.FrazilRun.Funs.Keygen
/-! # Key generation

Section 3 of specs/frazil.md, with key generation in its section 11. The calls of the engine are taken as they return. Serves and Ends say what a run of this program
holds after a reply, and which wires it takes. -/
noncomputable section
namespace Refine.Frazil.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical Script
open frazil.profile (Profile)
open frazil.keygen (Layout Work Host)
open seed_engine (Abort)
open seed_engine.program (Wire Public Plan Program)
open seed_engine.run (Run)
open seed_engine.store (Data)
open seed_engine.name (Request)
open seed_engine.keys (Keys Terms)
open Refine.SeedEngine.Large (P Fp RedP)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (used read)
open _root_.MoulinTables (unwrapped)

abbrev Factors := Array Wire 3#usize
abbrev Outcome (α : Type) := core.result.Result α Abort

/-! ## The program -/
/-- The profile is one of the eleven rows of specs/frazil.md, off the robust form and with no option but late approval, or valid refuses it. -/
def Older (p : Profile) : Prop := Tabled p → Listed p
section
variable (p : Profile)
/-- The places of piece k among n places, and the arcs of 2f + 1 and of f + 1 holders. -/
def size (n k : ℕ) : ℕ := cut p n (k + 1) - cut p n k
def wide (a : ℕ) : ℕ := arc p a (2 * p.f.val + 1)
def narrow (a : ℕ) : ℕ := arc p a (p.f.val + 1)
/-- The two panels of the program. Under a sealed profile they hold all holders. -/
def wide₀ : ℕ := widened p (wide p 0)
def narrow₀ : ℕ := widened p (narrow p 0)
/-- Three given wires modulo P. -/
def factors (a b c ready : ℕ) : Calls Factors := do
  pure (Array.make 3#usize [← given .Large a ready, ← given .Large b ready, ← given .Large c ready])
def formOf (x : Factors) : seed_engine.program.Form := product x.val[0] x.val[1] (some x.val[2])
/-- A form that opens in N pieces. -/
def pieces (ring : seed_engine.program.Ring) (n ready : ℕ) : Calls (List (Wire × Public)) := (List.range p.n.val).mapM fun k => do
  let w ← given ring (size p n k) ready
  pure (w, ← opens (linear w) (narrow p k))
/-- The kept levels of count comparisons, with these widths. -/
def levels (widths : List ℕ) (count ready : ℕ) : Calls (List (Factors × Wire)) := widths.zipIdx.mapM fun x => do
  let n := count * products x.1
  let a ← factors n n n (ready + x.2)
  pure (a, ← keep (formOf a) (widened p (wide p (5 * (ready + x.2)))))
/-- The calls, in the order of the list in section 3. -/
def calls : Calls Layout := do
  let trits ← (List.range p.n.val).mapM fun k => do
    let a ← source .Large (size p 5632 k)
    let squares ← keep (product a a) (wide p k)
    pure (a, squares, ← opens (product a squares) (wide p k))
  let a ← source .Large 134
  let squares ← opens (product a a) (wide₀ p)
  let moved ← pieces p .Large 2816 2
  let g ← factors 2816 2816 128 2
  let gamma ← keep (star g.val[0] g.val[1] g.val[2]) (wide p (2 * p.f.val + 1))
  let rest ← given .Large 256 3
  let zero ← given .Large 1 3
  let spread ← keep (star rest rest zero) (wide₀ p)
  let picks ← levels p [9, 5, 3] 6 1
  let last ← factors 6 6 6 4
  let picked ← opens (formOf last) (wide₀ p)
  let sums ← given .Large 2 5
  let masked ← opens (linear sums) (narrow₀ p)
  let tests ← levels p [49, 25, 13, 7, 4, 2] 4 6
  let b₁ ← given .Large 1 12
  let b₂ ← given .Large 1 12
  let verdict ← opens (product b₁ b₂) (wide₀ p)
  let rho ← opens (linear (← source .Bit 256)) (narrow₀ p) 13
  let t ← pieces p .Residue 1536 14
  pure ⟨vec trits, (a, squares), vec moved, (g, gamma), (Array.make 2#usize [rest, zero], spread), vec picks, (last, picked),
    (sums, masked), vec tests, (Array.make 2#usize [b₁, b₂], verdict), rho, vec t⟩
/-- The plan and its wires. All holders prepare. -/
def planned (t : Terms) : Result (Outcome (Plan × Layout)) :=
  if Listed p ∧ Serves t p then do
    let c ← Program.new t ⟨set (everyone p), 0#u32, set (wide p 0), set (narrow p 0), decide (Folds p)⟩
    let x ← calls p c
    let y ← Program.finish x.2
    pure (match y with | .Ok plan => .Ok (plan, x.1) | .Err e => .Err e)
  else pure (.Err .Order)
/-- What stands for kid in salts and request. -/
def standIn (t : Terms) : Bytes := digest "frazil/profile" (profileBytes p ++ termBytes t)
end

/-! ## What a run holds and takes -/
/-- The points of a wire modulo P, and public vectors of residues modulo P, of bits in words, and of residues modulo q. -/
def wideIn : Option Data → List U64 | some (.Wide v) => v.val | _ => []
def wordsIn : Option Data → List U64 | some (.Words v) => v.val | _ => []
def residuesIn : Option Data → List U32 | some (.Residues v) => v.val | _ => []
def points (r : Run) (w : Wire) : List Fp := residues (wideIn r.store.points.val[w.val]?)
def shown (r : Run) (u : Public) : List Fp := residues (wideIn r.store.publics.val[u.val]?)
/-- The 32 bytes of ρ, and t. -/
def rhoIn (v : List Data) (l : Layout) : Bytes := ((wordsIn v[l.rho.val]?).take 4).flatMap fun x => le 8 x.val
def tIn (v : List Data) (l : Layout) : List ℕ := l.t.val.flatMap fun x => nats (residuesIn v[x.2.val]?)
/-- ρ has opened with four words, and t with 1,536 residues. -/
def HasRho (v : List Data) (l : Layout) : Prop := 4 ≤ (wordsIn v[l.rho.val]?).length
def HasT (v : List Data) (l : Layout) : Prop := (∀ x ∈ l.t.val, x.2.val < v.length) ∧ (tIn v l).length = 1536 ∧ ∀ x ∈ tIn v l, x < q
/-- Wire w is no given wire and has n points under P, and u has opened with n values under P. -/
def Has (r : Run) (x : Wire × ℕ) : Prop := (wideIn r.store.points.val[x.1.val]?).length = x.2 ∧ RedP (wideIn r.store.points.val[x.1.val]?) ∧
  ∀ node ∈ r.plan.nodes.val[x.1.val]?, node.op ≠ .Given
def Shows (r : Run) (x : Public × ℕ) : Prop :=
  (wideIn r.store.publics.val[x.1.val]?).length = x.2 ∧ RedP (wideIn r.store.publics.val[x.1.val]?)
/-- The run takes n points in this ring for the given wire w. -/
def Takes (r : Run) (ring : seed_engine.program.Ring) (x : Wire × ℕ) : Prop :=
  (r.stage = .Ready ∨ r.stage = .Prepared) ∧ x.1.val < r.store.points.val.length ∧
  ∃ node ∈ r.plan.nodes.val[x.1.val]?, node.ring = ring ∧ node.op = .Given ∧ node.count.val = x.2 ∧ r.done.val ≤ node.ready.val
/-- Points for a wire, modulo P or modulo q, and the run after they are given. -/
def large (w : Wire) (l : List Fp) : Wire × Data := (w, .Wide (vec (l.map fun x => ⟨.ofNat _ x.val⟩)))
def small (w : Wire) (l : List Fq) : Wire × Data := (w, .Residues (vec (l.map fun x => ⟨.ofNat _ x.val⟩)))
def give (r : Run) (x : Wire × Data) : Run := { r with store.points := vec (r.store.points.val.set x.1.val x.2) }

/-! ## Between two rounds -/
/-- What a holder keeps: the opened sums of key and mask, the points of the bits, and the level of the comparisons. -/
structure Held where
  opened : ℕ → ℤ
  bits : List Fp
  level : Level
/-- The width and the number of the comparisons after round d. -/
def shape (d : ℕ) : ℕ × ℕ :=
  [(9, 0), (9, 6), (5, 6), (3, 6), (2, 6), (2, 6), (49, 4), (25, 4), (13, 4), (7, 4), (4, 4)].getD d (2, 4)
/-- The state of the code after round d, for the masks of σ. -/
structure Holds (σ : Source) (p : Profile) (d : ℕ) (w : Work) (h : Held) : Prop where
  keys : Seeded σ.keys ∧ Serves σ.keys.terms p
  covers : if d < 2 then σ.Covers w.masks else w.masks.large.val = []
  masks : if d < 3 then σ.Masked p w.masks else σ.Moved p h.opened w.masks
  bits : Hold w.bits.val.val h.bits ∧ h.bits.length = if d = 0 then 0 else if d < 5 then 134 else 232
  level : IsLevel w.tree h.level ∧ (h.level.width, h.level.rows.length) = shape d

/-- Coefficient i is three times trit i plus trit 2,816 + i, and the weights of Γ are 1 and 12. -/
def coefficients (y : List Fp) : List Fp := (List.range 2816).map fun i => 3 * y[i]! + y[2816 + i]!
def weighted (s : List Fp) : List Fp := s.mapIdx fun i x => x * if i < 1280 then 1 else 12
/-- The first two candidates under 460, unless there are fewer or a reply is above 1. -/
def chosen (under : List ℕ) : Option (ℕ × ℕ) := match (List.range 6).filter (under[·]! = 1) with
  | i :: j :: _ => if ∀ x ∈ under, x ≤ 1 then some (i, j) else none
  | _ => none
/-- The 49 bits of mask number n, topped by candidate i, and the number with these bits. -/
def maskBits (bits : List Fp) (i n : ℕ) : List Fp := (bits.drop (54 + 40 * n)).take 40 ++ (bits.drop (9 * i)).take 9
def numberOf (bits : List Fp) : Fp := (bits.mapIdx fun b x => x * 2 ^ b).sum
/-- The caps y₁ and y₂ of the key test. -/
def cap (i : ℕ) : ℕ := if i = 0 then 138100 else 1912958658
/-- Polynomials from places, and the points of A s₁ + s₂ for the transform A. -/
def polys (n : ℕ) (x : ℕ → Fq) : Vector Rq n := Vector.ofFn fun i => Vector.ofFn fun j => x (256 * i + j)
def image (A : Vector (Vector Rq 5) 6) (s : ℕ → Fq) : List Fq :=
  let v := (matrixVectorNTT A ((polys 5 s).map ntt)).map intt
  (List.range 1536).map fun i => (v[i / 256]!)[i % 256]! + s (1280 + i)

section
variable (σ : Source) (p : Profile) (l : Layout) (r : Run) (h : Held)
/-- Piece k of a vector goes to wire k. -/
def inPieces {α : Type} (n : ℕ) (parts : List (Wire × Public)) (v : List α) : List (Wire × List α) :=
  parts.mapIdx fun k x => (x.1, (v.drop (cut p n k)).take (size p n k))
def need (c : Prop) (x : Held × List (Wire × Data)) : Except Abort (Held × List (Wire × Data)) := if c then .ok x else .error .Test
/-- The values and tests after round d, and the points that are given. -/
def values : ℕ → Except Abort (Held × List (Wire × Data))
  | 1 => let bits := bitPoints (points r l.bits.1) (shown r l.bits.2)
    need (∀ y ∈ shown r l.bits.2, Square y)
      ({ h with bits, level := (List.range 6).foldl (fun T i => T.add (bits.drop (9 * i)) 460) h.level }, [])
  | 2 => let s := coefficients (l.trits.val.flatMap fun x => tritPoints (points r x.1) (points r x.2.1) (shown r x.2.2))
    let sums := s.mapIdx fun i x => x + σ.overM P 0 (σ.moving i)
    need (∀ x ∈ l.trits.val, ∀ y ∈ shown r x.2.2, Cube y) (h, (inPieces p 2816 l.moved.val sums).map (fun x => large x.1 x.2) ++
      [large l.gamma.1.val[0] (weighted s), large l.gamma.1.val[1] s, large l.gamma.1.val[2] (List.replicate 128 0)])
  | 3 => .ok ({ h with opened := fun i => unwrapped (l.moved.val.flatMap fun x => shown r x.2)[i]! },
      [large l.spread.1.val[0] (0 :: (points r l.gamma.2).tail ++ List.replicate 128 0), large l.spread.1.val[1] [0]])
  | 5 => match chosen ((shown r l.picked.2).map ZMod.val) with
    | some (i, j) => .ok ({ h with bits := h.bits ++ maskBits h.bits i 0 ++ maskBits h.bits j 1 }, [large l.masked.1
        [(points r l.gamma.2)[0]! + numberOf (maskBits h.bits i 0), (points r l.spread.2)[0]! + numberOf (maskBits h.bits j 1)]])
    | none => .error .Test
  | 6 => let D := shown r l.masked.2
    .ok ({ h with level := (List.range 2).foldl (init := ⟨49, []⟩) fun T i =>
      (T.add (h.bits.drop (134 + 49 * i)) (D[i]!.val + 1)).add (h.bits.drop (134 + 49 * i)) (D[i]! - cap i).val }, [])
  | 12 => let roots := points r l.tests.val[5]!.2
    .ok (h, (List.range 2).map fun i =>
      large l.verdict.1.val[i]! [verdictBit roots[2 * i]! roots[2 * i + 1]! (shown r l.masked.2)[i]!.val (cap i)])
  | 13 => need (shown r l.verdict.2 = [1]) (h, [])
  | 14 => match expandA ml65 real used (rhoIn r.store.publics.val l) with
    | some A => .ok (h, (inPieces p 1536 l.t.val (image A fun i => h.opened i - σ.overQ 0 (σ.moving i))).map fun x => small x.1 x.2)
    | none => .error .Test
  | _ => .ok (h, [])
/-- The kept values of the level that round d brings, and the factors of the next level. -/
def keptAt (d : ℕ) : Option Wire :=
  if 2 ≤ d ∧ d ≤ 4 then some l.picks.val[d - 2]!.2 else if 7 ≤ d ∧ d ≤ 11 then some l.tests.val[d - 7]!.2 else none
def factorsAt (d : ℕ) : Option Factors :=
  if 1 ≤ d ∧ d ≤ 3 then some l.picks.val[d - 1]!.1 else if d = 4 then some l.picked.1
  else if 6 ≤ d ∧ d ≤ 11 then some l.tests.val[d - 6]!.1 else none
/-- All that happens between the reply to round d = r.done and the next message. -/
def between : Except Abort (Held × Run) := do
  let d := r.done.val
  let x ← values σ p l r h d
  let T := (keptAt l d).elim x.1.level fun w => x.1.level.take (points r w)
  let forms := (factorsAt l d).elim [] fun a =>
    [large a.val[0] (T.forms.map (·.1)), large a.val[1] (T.forms.map (·.2.1)), large a.val[2] (T.forms.map (·.2.2))]
  pure ({ x.1 with level := T }, (x.2 ++ forms).foldl give r)

/-- The products of all comparisons after round d. -/
def formCount (d : ℕ) : ℕ := (shape d).2 * products (shape d).1
def sized (n : ℕ) (parts : List Wire) : List (Wire × ℕ) := parts.mapIdx fun k w => (w, size p n k)
/-- The wires and the public vectors modulo P that are read after round d, and the wires that are given, with their lengths. -/
def reads (d : ℕ) : List (Wire × ℕ) := ((keptAt l d).toList.map (·, formCount (d - 1))) ++ match d with
  | 1 => [(l.bits.1, 134)]
  | 2 => sized p 5632 (l.trits.val.map (·.1)) ++ sized p 5632 (l.trits.val.map (·.2.1))
  | 3 => [(l.gamma.2, 128)]
  | 5 => [(l.gamma.2, 128), (l.spread.2, 1)]
  | 12 => [(l.tests.val[5]!.2, 4)]
  | _ => []
def sees : ℕ → List (Public × ℕ)
  | 1 => [(l.bits.2, 134)]
  | 2 => l.trits.val.mapIdx fun k x => (x.2.2, size p 5632 k)
  | 3 => l.moved.val.mapIdx fun k x => (x.2, size p 2816 k)
  | 5 => [(l.picked.2, 6)]
  | 6 | 12 => [(l.masked.2, 2)]
  | 13 => [(l.verdict.2, 1)]
  | _ => []
def gives (d : ℕ) : List (Wire × ℕ) := ((factorsAt l d).toList.flatMap fun a => a.val.map (·, formCount d)) ++ match d with
  | 2 => sized p 2816 (l.moved.val.map (·.1)) ++ l.gamma.1.val.zip [2816, 2816, 128]
  | 3 => l.spread.1.val.zip [256, 1]
  | 5 => [(l.masked.1, 2)]
  | 12 => l.verdict.1.val.zip [1, 1]
  | 14 => sized p 1536 (l.t.val.map (·.1))
  | _ => []
/-- **Premise on the engine.** After the reply to round d the run holds what is read, and takes what is given. -/
def Serves : Prop := let d := r.done.val
  (∀ x ∈ reads p l d, Has r x) ∧ (∀ x ∈ sees p l d, Shows r x) ∧ (∀ x ∈ gives p l d, Takes r (if d = 14 then .Residue else .Large) x) ∧
  (d = 14 → HasRho r.store.publics.val l)
/-- **Premise on the engine.** After a pass, ρ, t and Γ can be read. -/
def Ends : Prop := HasRho r.store.publics.val l ∧ HasT r.store.publics.val l ∧ Has r (l.gamma.2, 128)
end

/-! ## Holders and the coordinator -/
/-- The lists of a layout have their lengths. -/
def Sized (p : Profile) (l : Layout) : Prop := l.trits.val.length = p.n.val ∧ l.moved.val.length = p.n.val ∧ l.t.val.length = p.n.val ∧
  l.picks.val.length = 3 ∧ l.tests.val.length = 6
/-- The holder has a row of the kind R, a layout of these lengths and the caps. -/
def FitsOn (R : Profile → Prop) (K : keygen.Keygen) : Prop := R K.profile ∧ Sized K.profile K.layout ∧ nats K.caps.val = [cap 0, cap 1]
abbrev Fits := FitsOn Listed
/-- The digest that the holder keeps from the first call is that of the stored form of these keys, or their δ if they are sealed. -/
def Same (K : keygen.Keygen) (k : Keys) : Prop :=
  bytes K.keys.val.val = if k.«seal».isSome then Seal.delta k else digest "frazil/stored" (stored k)
/-- Each refusal ends the holder for good. -/
def ended (K : keygen.Keygen) : keygen.Keygen := { K with waiting := none, run := none, work := none }
/-- The request that the bytes hold, which must have no body. -/
def requestOf (b : Bytes) : Except Abort Request :=
  if h : ∃ r, Formed r ∧ requestBytes r = b then if h.choose.body.val = [] then .ok h.choose else .error .Order else .error .Malformed
/-- What the holder keeps before it acts on the reply to round r.done. After Join it draws the masks of the move. -/
def Before (aes : Cipher) (K : keygen.Keygen) (k : Keys) (r : Run) (σ : Source) (h : Held) : Prop :=
  if r.done.val = 0 then σ = ofMove aes k (bytes r.rid.val) ∧ h = ⟨0, [], ⟨9, []⟩⟩
  else ∃ w, K.work = some w ∧ Holds σ K.profile (r.done.val - 1) w h
/-- g is the group of ρ and t after the last digest, or ExpandA runs out of bytes. -/
def IsGroupOn (R : Profile → Prop) (p : Profile) (holders setup : Array U8 64#usize) (last : Bytes) (v : List Data) (l : Layout) : Option key.Group → Prop
  | some g => GroupOn R g ∧ g.profile = p ∧ g.holders = holders ∧ g.setup = setup ∧ bytes g.kid.val = digest "seed-engine/keyname" last ∧
      rho g = rhoIn v l ∧ g.t.val.flatMap (nats ·.val) = tIn v l
  | none => expandA ml65 real used (rhoIn v l) = none
/-- The share holds the forms of the key in each lane and slot, and g₀ Γ. -/
structure IsShareOn (R : Profile → Prop) (σ : Source) (h : Held) (gamma : List Fp) (k : Keys) (fresh : Bytes) (sh : key.Share) : Prop where
  fit : ShareOn R sh ∧ sh.me = k.me ∧ bytes sh.keys.val = keysDigest sh k
  own : bytes sh.own.val = drawnOwn sh fresh
  lanes : sh.lanes.val.map (nats ·.val) = (List.range (lanes sh.group.profile)).map fun s =>
    Frazil.residues 1280 fun i => (h.opened i - σ.overQ (s + 1) (σ.moving i) : Fq)
  ring : sh.ring.val.map (nats ·.val) = (List.range sh.group.profile.slots.val).map fun s =>
    planes 2816 fun i => (h.opened i : GR σ.deg _) - σ.overG (heldBits sh.group.profile) s (σ.moving i)
  gamma : Hold sh.gamma.val (gamma.map (· * (rowOf sh.group.profile).gain))
abbrev IsShare := IsShareOn Listed

/-- A list of strings under the caps. -/
def Capped (kems : Slice (alloc.vec.Vec U8)) : Prop := kems.val.length < 2 ^ 31 ∧ ∀ x ∈ kems.val, x.val.length < 2 ^ 32
/-- The digest of the holders is that of these ML-KEM keys, one of 1,568 bytes for each holder. -/
def Among (k : Keys) (kems : List Bytes) : Prop := kems.length = k.terms.n.val ∧ (∀ x ∈ kems, x.length = 1568) ∧
  bytes k.terms.holders.val = digest "seed-engine/holders" kems.flatten

/-! ## Claims -/
variable [X : Ext]
/-- **new tests the list of ML-KEM keys,** and goes on as the crate's own call started, on which the next claims speak. -/
def Lists : Prop := Words64 → ∀ p k kems (fresh : Array U8 64#usize), Capped kems →
  keygen.Keygen.new p k kems fresh = if Among k (owned kems.val) then keygen.Keygen.started p k fresh else .ok (.Err .Order)
/-- **A new holder** has the plan of the script, and sends its salt, which names another set-up if the fresh bytes are all zero. It refuses keys that
do not come from a run among the holders. -/
def Starts : Prop := Words64 → ∀ p k (fresh : Array U8 64#usize) x, Older p → Fit k → planned p k.terms = .ok x →
  keygen.Keygen.started p k fresh ⦃ r => match x with
    | .Err e => r = .Err e
    | .Ok (plan, l) => if k.origin ≠ .Run then r = .Err .Order else ∃ K out s, r = .Ok (K, out) ∧ Fits K ∧ Same K k ∧ K.profile = p ∧ K.layout = l ∧ K.waiting = some (s, plan) ∧
        K.run = none ∧ K.work = none ∧ bytes s.kid.val = standIn p k.terms ∧ (s.setup = k.«name» ↔ bytes fresh.val ≠ List.replicate 64 0) ∧ out.val = s.bytes.val ∧
        bytes s.bytes.val = digest "seed-engine/salt" (bytes fresh.val ++ standIn p k.terms ++ bytes k.«name».val ++ le 1 k.me.val) ⦄

/-- What step does, where the run returns. Keys with the digest that the first call kept are taken to serve the profile, which fails only at a
collision of the oracle. -/
def Stepping (aes : Cipher) (K : keygen.Keygen) (k : Keys) (b : Slice U8) : Prop :=
  let Refuses e := keygen.Keygen.step K k b ⦃ r K' => r = .Err e ∧ K' = ended K ⦄
  (¬ Same K k → Refuses .Order) ∧ (Same K k → Frazil.Serves k.terms K.profile →
    (∀ s plan, K.waiting = some (s, plan) → match requestOf (bytes b.val) with
      | .error e => Refuses e
      | .ok q => ∀ (nothing : Slice U8) x, nothing.val = [] → Run.start k s q nothing plan = .ok x → match x with
        | .Err e => Refuses e
        | .Ok (r, out) => keygen.Keygen.step K k b ⦃ y K' => y = .Ok out ∧ K' = { K with waiting := none, run := some r } ⦄) ∧
    (K.waiting = none → (K.run = none → Refuses .Order) ∧ ∀ r₀ x r, K.run = some r₀ → Run.take r₀ k b = .ok (x, r) → match x with
      | .Err e => Refuses e
      | .Ok _ => (K.work = none → r.done.val ≠ 0 → Refuses .Order) ∧ ∀ σ h, Before aes K k r σ h → Serves K.profile K.layout r →
        match between σ K.profile K.layout r h with
        | .error e => Refuses e
        | .ok (h', r') => ∀ y r'', Run.send r' k = .ok (y, r'') → match y with
          | .Err e => Refuses e
          | .Ok out => keygen.Keygen.step K k b ⦃ z K' => z = .Ok out ∧
              ∃ w, K' = { K with run := some r'', work := some w } ∧ Holds σ K.profile r.done.val w h' ⦄))
/-- **step.** -/
def Steps : Prop := ∀ aes, Real X aes → ∀ K k b, Fits K → Fit k → Stepping aes K k b

/-- What finish does, where the run returns. It is a premise that the key has moved (3 ≤ d) and that the keys serve the profile. -/
def Finishing (R : Profile → Prop) (K : keygen.Keygen) (k : Keys) (b : Slice U8) (fresh : Array U8 32#usize) : Prop :=
  (K.run = none → keygen.Keygen.waits_for_verdict K = .ok false) ∧
  (∀ r, K.run = some r → keygen.Keygen.waits_for_verdict K = Run.waits_for_verdict r) ∧
  (K.run = none ∨ K.work = none ∨ ¬ Same K k → keygen.Keygen.finish K k b fresh ⦃ y => y = .Err .Order ⦄) ∧
  ∀ r₀ w x r, K.run = some r₀ → K.work = some w → Same K k → Run.finish r₀ b = .ok (x, r) → match x with
    | .Err e => keygen.Keygen.finish K k b fresh ⦃ y => y = .Err e ⦄
    | .Ok last => ∀ σ d h, Frazil.Serves k.terms K.profile → 3 ≤ d → Holds σ K.profile d w h → Ends K.layout r →
      keygen.Keygen.finish K k b fresh ⦃ y => ∃ g, IsGroupOn R K.profile k.terms.holders k.«name» (bytes last.val) r.store.publics.val K.layout g ∧
        match g with
        | none => y = .Err .Test
        | some g => ∃ sh, y = .Ok sh ∧ sh.group = g ∧ IsShareOn R σ h (points r K.layout.gamma.2) k (bytes fresh.val) sh ⦄
/-- **finish.** -/
def Finishes : Prop := ∀ aes, Real X aes → ∀ K k b fresh, Fits K → Fit k → Finishing Listed K k b fresh

/-- The coordinator asks once, on one salt from each holder, and then relays. Each refusal ends it. -/
def Relays (H : Host) : Prop := ∀ m : Slice (alloc.vec.Vec U8), let Refuses e := Host.round H m ⦃ r H' => r = .Err e ∧ H' = { H with plan := none, relay := none } ⦄
      (∀ v x v', H.relay = some v → seed_engine.relay.Relay.round v m = .ok (x, v') → Host.round H m ⦃ r H' => r = x ∧
        H' = { H with relay := match x with | .Ok _ => some v' | .Err _ => none } ⦄) ∧
      (H.relay = none → (H.plan = none ∨ m.val.length ≠ H.terms.n.val → Refuses .Order) ∧
        ∀ plan, H.plan = some plan → m.val.length = H.terms.n.val → ((∃ x ∈ m.val, x.val.length ≠ 64) → Refuses .Malformed) ∧
          ∀ (q : Request) (id : Array U8 64#usize) v, bytes q.kid.val = standIn H.profile H.terms → q.setup = H.setup →
            q.preparers.val = everyone H.profile → q.outsiders.val = 0 → q.body.val = [] → q.salts.val.map (·.val) = m.val.map (·.val) →
            bytes id.val = rid q [] → seed_engine.relay.Relay.new plan id = .ok v → Host.round H m ⦃ r H' =>
              (∃ out, r = .Ok out ∧ out.val.map (bytes ·.val) = List.replicate H.terms.n.val (requestBytes q)) ∧
              H' = { H with plan := none, relay := some v } ⦄)
/-- It gives the group of a run that has ended. -/
def Grouping (R : Profile → Prop) (H : Host) : Prop := (H.relay = none → Host.group H ⦃ g => g = none ⦄) ∧
  ∀ v c, H.relay = some v → seed_engine.relay.Relay.ended v = .ok c → (c = false → Host.group H ⦃ g => g = none ⦄) ∧
    (c = true → HasRho v.publics.val H.layout → HasT v.publics.val H.layout →
      Host.group H ⦃ IsGroupOn R H.profile H.terms.holders H.setup (bytes v.g.val) v.publics.val H.layout ⦄)
/-- **The coordinator** has the plan of the script, relays, and gives the group of the run. -/
def Hosts : Prop := Words64 →
  (∀ p t setup x, Older p → planned p t = .ok x → Host.new p t setup ⦃ r => match x with
    | .Err e => r = .Err e
    | .Ok (plan, l) => r = .Ok ⟨p, t, setup, l, some plan, none⟩ ∧ Listed p ∧ Frazil.Serves t p ⦄) ∧
  ∀ H : Host, Listed H.profile → Frazil.Serves H.terms H.profile →
    Relays H ∧ Grouping Listed H

/-- The same script under each row of specs/frazil.md, specs/moulin-on-coverings.md and specs/frazil-robust.md. Off all sets it calls on a covering first. Under
a sealed profile all holders guard, and
no place is packed. -/
def plannedOn (p : Profile) (t : Terms) : Result (Outcome (Plan × Layout)) :=
  if Tabled p ∧ Frazil.Serves t p then do
    let c ← Program.new t ⟨set (everyone p), 0#u32, set (wide₀ p), set (narrow₀ p), decide (Folds p)⟩
    let c ← (if p.seeds = .All then pure c else seed_engine.program.covering.Program.on_covering c)
    let c ← (if Guarded p then seed_engine.program.sealed.Program.guard c (set (everyone p)) false >>= (Program.pack · false) else pure c)
    let x ← calls p c
    let y ← Program.finish x.2
    pure (match y with | .Ok plan => .Ok (plan, x.1) | .Err e => .Err e)
  else pure (.Err .Order)
/-- The holder K waits with the salt s and this plan, and sends s. -/
def Waits (p : Profile) (k : Keys) (plan : Plan) (l : Layout) (s : seed_engine.name.Salt) (K : keygen.Keygen) (out : alloc.vec.Vec U8) : Prop :=
  Sized p l ∧ Same K k ∧ K = { K with profile := p, layout := l, waiting := some (s, plan), run := none, work := none } ∧
    nats K.caps.val = [cap 0, cap 1] ∧ out.val = s.bytes.val
/-- What a start on plain keys gives, where the calls of the plan return: keys that lie off the family of the row, do not come from a run or
are sealed are refused. The salt names another set-up if the fresh bytes are all zero. -/
def Opens (p : Profile) (k : Keys) (fresh : Bytes) (x : Outcome (Plan × Layout)) (r : Outcome (keygen.Keygen × alloc.vec.Vec U8)) : Prop :=
  match x with
  | .Err e => r = .Err e
  | .Ok (plan, l) => if ¬ OnFamily k p ∨ k.origin ≠ .Run ∨ k.«seal».isSome then r = .Err .Order else ∃ K out s, r = .Ok (K, out) ∧
      Waits p k plan l s K out ∧ bytes s.kid.val = standIn p k.terms ∧ (s.setup = k.«name» ↔ fresh ≠ List.replicate 64 0) ∧ s.print = none ∧
      bytes s.bytes.val = digest "seed-engine/salt" (fresh ++ standIn p k.terms ++ bytes k.«name».val ++ le 1 k.me.val)
/-- **Under each row** holder and coordinator start on this plan, where its calls return. started refuses the robust and the sealed form, and
firm starts the robust form of the degree of its keys. -/
def StartsOn : Prop := Words64 →
  (∀ p on k (fresh : Array U8 64#usize) x, EitherBy on k → plannedOn p k.terms = .ok x → keygen.Keygen.started p k fresh ⦃ r =>
    if p.firm ∨ Guarded p then r = .Err .Order else Opens p k (bytes fresh.val) x r ⦄) ∧
  (∀ on k (fresh : Array U8 64#usize), EitherBy on k →
    ((¬ ∃ p, Tabled p ∧ p.firm ∧ p.f = k.terms.f) → keygen.Keygen.firm k fresh = .ok (.Err .Order)) ∧
    ∀ p x, Tabled p → p.firm → p.f = k.terms.f → plannedOn p k.terms = .ok x → keygen.Keygen.firm k fresh ⦃ Opens p k (bytes fresh.val) x ⦄) ∧
  (∀ p t setup x, plannedOn p t = .ok x → Host.new p t setup ⦃ r => match x with
    | .Err e => r = .Err e
    | .Ok (plan, l) => r = .Ok ⟨p, t, setup, l, some plan, none⟩ ∧ Tabled p ∧ Frazil.Serves t p ⦄) ∧
  ∀ H : Host, Tabled H.profile → Frazil.Serves H.terms H.profile → Relays H
/-- **A sealed start** takes a sealed profile that names no signers, and keys from a run on the list of ML-KEM keys. The digest that stands for kid is also σ, and the
keys count the salt. The call for the salt is taken as it returns. -/
def StartsSealed : Prop := Words64 → ∀ p on k kems (fresh kid : Array U8 64#usize) x y k', Capped kems → EitherBy on k → plannedOn p k.terms = .ok x →
  bytes kid.val = standIn p k.terms → seed_engine.name.Salt.sealed k kid kid fresh = .ok (y, k') →
  keygen.Keygen.sealed p k kems fresh ⦃ r k'' =>
    if ¬ Among k (owned kems.val) ∨ ¬ Guarded p ∨ namedSet p ≠ 0 ∨ ¬ OnFamily k p ∨ k.origin ≠ .Run then r = .Err .Order ∧ k'' = k else match x, y with
    | .Err e, _ => r = .Err e ∧ k'' = k
    | .Ok _, .Err e => r = .Err e ∧ k'' = k'
    | .Ok (plan, l), .Ok s => k'' = k' ∧ ∃ K out, r = .Ok (K, out) ∧ Waits p k' plan l s K out ⦄
/-- **The later calls** are the same under each row on which any T holders sign, on keys on all sets or on a family, and on sealed keys. The coordinator
gives the group under each row. -/
def LaterOn : Prop := ∀ aes, Real X aes →
  (∀ K on k b, FitsOn Loose K → EitherBy on k → (Seeded k → Stepping aes K k b) ∧ ∀ fresh, Finishing Loose K k b fresh) ∧
  ∀ H : Host, Tabled H.profile → Grouping Tabled H

omit X in
/-- **The trees decide the key test.** Let candidate i hold the bits of a number c under 460, and mask n those of x under 2^40. Then R is
2^40 c + x, which lies under P, and the two results of six levels on 49 bits give the bit of the model's masked test. -/
def Decides : Prop := ∀ (bits : List Fp) (i n c x : ℕ) (Y y : Fp), c < 460 → x < 2 ^ 40 → (bits.drop (9 * i)).take 9 = bitsOf 9 c →
  (bits.drop (54 + 40 * n)).take 40 = bitsOf 40 x → let R := numberOf (maskBits bits i n); let D := (Y + R).val
  let result z := (settle 6 (leaves 49 (maskBits bits i n) z))[0]!.1
  R.val = 2 ^ 40 * c + x ∧ verdictBit (result (D + 1)) (result (Y + R - y).val) D y.val = (MoulinTables.testBit Y y R : ℤ)

end Refine.Frazil.Keygen
