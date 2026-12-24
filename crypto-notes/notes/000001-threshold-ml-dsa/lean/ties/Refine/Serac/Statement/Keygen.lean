import Refine.Serac.Statement.Programs
import Refine.NunatakCores.Statement.KeyProgram
import Refine.SeedEngine.Statement.Name
import Refine.SeedEngine.Statement.Roots
import MoulinCores.Statement.KeyValues
import Rust.Serac.Funs.Keygen
/-! # Key generation

Section 8 of specs/serac.md. The start and the end of the sealed form are in Statement/Maker. -/
noncomputable section
namespace Refine.Serac.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open seed_engine (Abort keys.Terms keys.Keys name.Salt name.Request run.Run relay.Relay store.Data)
open seed_engine.program (Plan Program Wire Public Form Family)
open Refine.SeedEngine.Batch (Ring)
open Refine.SeedEngine.Batch.Build (word vec)
open Refine.NunatakCores (Script word32 deg Serves scaledF)
open Refine.NunatakCores.Keygen (polys image)
open serac.keygen (program.Layout compare.Tree)
open Common (Bytes)
open Fips204 (Rq ntt ml65 real expandA)
open Refine.Mldsa (vq AllRed used)
open _root_.MoulinCores (unwrapped tritOf)
open Turn

/-! ## The program -/
/-- A program, and the count of its places so far. -/
abbrev Calls := Script (Program × ℕ)
def call {α : Type} (g : Program → Result (α × Program)) : Calls α := fun c => do let (a, x) ← g c.1; .ok (a, x, c.2)
def source (y : Family) (ring : Ring) (count : ℕ) : Calls Wire := call (Program.source · y ring (word count))
def given (ring : Ring) (count ready : ℕ) : Calls Wire := call (Program.given · ring (word count) (word ready) 0#u32)
def product (a b : Wire) (linear : Option Wire := none) : Form := ⟨vec [(a, b)], linear, none⟩
section
variable (p : profile.Profile)
/-- Place i has the panel i, i + 1, ... modulo N, of 2f + 1 holders for a product or a star and else of f + 1. -/
def panel (x : Form) : Calls U32 := fun c =>
  let size := (if x.products.val = [] ∧ x.star = none then 1 else 2) * f p + 1
  .ok (word32 (∑ i ∈ Finset.range size, 2 ^ ((c.2 + i) % N p)), c.1, c.2 + 1)
def keep (x : Form) (after : ℕ := 0) : Calls Wire := do let U ← panel p x; call (Program.keep · x U (word after))
def «open» (x : Form) (after : ℕ := 0) : Calls Public := do let U ← panel p x; call (Program.open · x U (word after))
/-- The lanes of the N runs of a vector. -/
def runs (count : ℕ) : List ℕ := (List.range (N p)).map fun k => (k + 1) * count / N p - k * count / N p
/-- In runs a source and its kept squares, and then the opened cubes, with eight spares. -/
def trits (ring : Ring) (count : ℕ) : Calls (List (Wire × Wire × Public)) := do
  let kept ← (runs p (count + 8)).mapM fun n => do let a ← source .All ring n; pure (a, ← keep p (product a a))
  kept.mapM fun x => do pure (x.1, x.2, ← «open» p (product x.1 x.2))
/-- A given wire that opens. -/
def shows (ring : Ring) (count ready : ℕ) : Calls (Wire × Public) := do
  let w ← given ring count ready
  pure (w, ← «open» p ⟨vec [], some w, none⟩)
def star (x zero : Wire) : Calls Wire := keep p ⟨vec [], some zero, some (x, x)⟩
/-- The widths of the levels that a tree on numbers of n bits joins. -/
def widths (n : ℕ) : List ℕ := ((List.range 8).map fun i => (n + 2 ^ i - 1) / 2 ^ i).filter (1 < ·)
def tree (count bits first : ℕ) : Calls compare.Tree := do
  let levels ← (widths bits).zipIdx.mapM fun x => do
    let one := given .P (2 * count * (x.1 / 2)) (first + x.2)
    let (left, right, rest) := (← one, ← one, ← one)
    pure (Array.make 3#usize [left, right, rest], ← keep p (product left right (some rest)))
  pure ⟨word first, vec levels⟩
/-- **Algorithm 9.** -/
def calls : Calls program.Layout := do
  let tritsP ← trits p .P 2560
  let tritsQ ← trits p .Residue 3072
  let a ← source .All .P 196
  let squares ← «open» p (product a a)
  let tags ← (List.range (tagged p)).mapM fun v => do
    pure (← source (.Known (word v) 0#u32) .F 256, ← source (.Known (word v) 0#u32) .K 24)
  let r ← call (Program.source_small · 1280#usize)
  let moves ← (runs p 1280).mapM (shows p .P · 2)
  let zeros := (← given .P 128 0, ← given .P 1 0)
  let (s₁, rest) := (← given .P 1280 2, ← given .P 256 3)
  let Γ ← star p s₁ zeros.1
  let Y₂ ← star p rest zeros.2
  let candidates ← tree p 12 9 1
  let under ← shows p .P 12 5
  let sums ← shows p .P 2 6
  let masks ← tree p 4 49 7
  let b := (← given .P 1 13, ← given .P 1 13)
  let passes ← «open» p (product b.1 b.2)
  let ρ ← «open» p ⟨vec [], some (← source .All .Bit 256), none⟩ 14
  let factor ← (if tags = [] then pure none else some <$> given .F 256 2)
  let σ ← factor.toList.mapM fun x => tags.mapM fun v => keep p (product v.1 x) 14
  let t ← (runs p 1536).mapM (shows p .Residue · 15)
  pure ⟨vec tritsP, vec tritsQ, (a, squares), vec tags, r, vec moves, s₁, .make 2#usize [zeros.1, zeros.2], Γ, (rest, Y₂),
    .make 2#usize [candidates, masks], under, sums, .make 2#usize [b.1, b.2], passes, ρ, factor, vec σ.flatten, vec t⟩
/-- All holders prepare and form the wide panel. In the plain form holders 0 to f form the narrow one. In the sealed form all holders are guards and form it. -/
def program (t : keys.Terms) : Result (Answer (program.Layout × Plan)) :=
  if Row p ∧ Serves t p.cores then do
    let start ← blank p t (word32 (everyone p)) (word32 (2 ^ (f p + 1) - 1)) (word32 (everyone p))
    let (L, c) ← calls p (start, 0)
    let a ← Program.finish c.1
    match a with
    | .Ok P => .ok (.Ok (L, P))
    | .Err e => .ok (.Err e)
  else .ok (.Err .Order)
/-- What stands for kid in salts and request. -/
def standIn (t : keys.Terms) : Bytes := digest "serac/profile" (profileBytes p ++ termBytes t)
end

/-! ## Trees -/
deriving instance Inhabited for compare.Tree
/-- For each number its nodes (lt, eq), from the low end. -/
abbrev Nodes := List (List (Fp × Fp))
/-- The leaves for the bits of some numbers, end to end, and one bound for each. -/
def leaves (bits : List Fp) (bounds : List ℕ) : Nodes :=
  let n := bits.length / bounds.length
  bounds.mapIdx fun i y => ((bits.drop (n * i)).take n).mapIdx fun j x => if y.testBit j then (1 - x, x) else (0, 1 - x)
/-- The pairs (low, high) that a level joins. -/
def couples (x : Nodes) : List ((Fp × Fp) × Fp × Fp) := x.flatMap fun l => (List.range (l.length / 2)).map fun i => (l[2 * i]!, l[2 * i + 1]!)
/-- The next level from the kept values, all lt and then all eq. A last node with no partner moves up. -/
def joinUp (x : Nodes) (kept : List Fp) : Nodes := x.mapIdx fun c l =>
  let h := l.length / 2
  (List.range h).map (fun i => (kept[c * h + i]!, kept[kept.length / 2 + c * h + i]!)) ++ l.drop (2 * h)
/-- All numbers have this many nodes. -/
def Wide (x : Nodes) (count width : ℕ) : Prop := x.length = count ∧ ∀ l ∈ x, l.length = width
/-- One level of a tree on count numbers of this many bits. It gives the nodes, and the roots once they stand. -/
def climb (t : compare.Tree) (count bits : ℕ) (x : Nodes) : Turn (Nodes × Option (List Fp)) := do
  let r ← done
  if r < t.from.val ∨ t.from.val + t.levels.val.length < r then pure (x, none) else
  let level := r - t.from.val
  let x ← (if level = 0 then pure x else do
    let kept ← primes (← point t.levels.val[level - 1]!.2)
    need (Wide x count (widths bits)[level - 1]! ∧ kept.length = 2 * (couples x).length)
    pure (joinUp x kept))
  if level = t.levels.val.length then pure (x, some (x.flatMap (·.map (·.1)))) else
  need (Wide x count (widths bits)[level]!)
  let (all, w) := (couples x, t.levels.val[level]!.1.val)
  givePrimes w[0]! (all.map (·.2.2) ++ all.map (·.2.2))
  givePrimes w[1]! (all.map (·.1.1) ++ all.map (·.1.2))
  givePrimes w[2]! (all.map (·.2.1) ++ all.map fun _ => 0)
  pure (x, none)

/-! ## The turns -/
/-- The points of the bits in work and of the nodes, and the transforms of the points of s₁ and s₂. -/
structure State where
  bits : List Fp
  nodes : Nodes
  s₁ : Vector Rq 5
  s₂ : Vector Rq 6
/-- Coefficient i is trit i plus three times trit n + i. -/
def paired {R : Type} [CommRing R] [Inhabited R] (n : ℕ) (y : List R) : List R := (List.range n).map fun i => y[i]! + 3 * y[n + i]!
/-- The vectors of all runs, end to end. -/
def joined {α β : Type} (l : List α) (read : α → Turn (List β)) (count : ℕ) : Turn (List β) := do
  let all ← List.flatten <$> l.mapM read
  need (all.length = count)
  pure all
/-- Gives a vector in runs. -/
def inRuns {β : Type} (l : List (Wire × Public)) (all : List β) (give : Wire → List β → Turn Unit) : Turn Unit := do
  let _ ← l.foldlM (init := all) fun rest x => do
    let n := (← point x.1).2
    need (n ≤ rest.length)
    give x.1 (rest.take n)
    pure (rest.drop n)
/-- y₁ and y₂. -/
def cap (i : ℕ) : ℕ := [9125, 10212485][i]!
/-- The 32 bytes of 256 opened bits. -/
def seed (L : program.Layout) : Turn Bytes := do
  let ρ ← clear (← told L.rho)
  need (ρ.length = 256)
  pure (pack 1 (ρ.map (·.toNat)))

section
variable (L : program.Layout) (y : State)
/-- Steps 3 and 7: the bits, and the leaves for the candidates. -/
def candidates : Turn State := do
  let (a, squares) := (← primes (← point L.bits.1), ← primes (← told L.bits.2))
  need (a.length = 196 ∧ squares.length = 196)
  let bits ← refuses (bitsP (a.map ZMod.val) (squares.map ZMod.val) 188)
  pure { y with bits, nodes := leaves (bits.take 108) (List.replicate 12 329) }
/-- Steps 1, 5 and 2: s₁ modulo P, s₁ + r, s₂, and the factor of all σ_v. -/
def keyParts : Turn State := do
  let read (g : Wire × Wire × Public → Turn (store.Data × ℕ)) := joined L.trits_p.val (fun x => do (·.map ZMod.val) <$> primes (← g x)) 2568
  let s₁ := paired 1280 (← refuses (tritsP (← read (point ·.1)) (← read (point ·.2.1)) (← read (told ·.2.2)) 2560))
  givePrimes L.s1 s₁
  let r ← primes (← point L.mask.1)
  need (r.length = 1280 ∧ L.mask.1 ∉ L.s1 :: L.moves.val.map (·.1) ∧ L.s1 ∉ L.moves.val.map (·.1))
  inRuns L.moves.val (List.zipWith (· + ·) s₁ r) givePrimes
  let read (g : Wire × Wire × Public → Turn (store.Data × ℕ)) := joined L.trits_q.val (fun x => do (·.map ZMod.val) <$> residues (← g x)) 3080
  let s₂ := paired 1536 (← refuses (SeedEngine.trits (← read (point ·.1)) (← read (point ·.2.1)) (← read (told ·.2.2)) 3072))
  let s₂ := (polys 6 s₂).map ntt
  L.factor.forM fun w => giveF w ((List.range 256).map (scaledF (polys 5 []) s₂))
  pure { y with s₂ }
/-- ē, in [-4, P - 4). -/
def moved : Turn (List ℤ) := (·.map unwrapped) <$> joined L.moves.val (fun x => do primes (← told x.2)) 1280
def gamma : Turn (List Fp) := do let Γ ← primes (← point L.gamma); need (Γ.length = 128); pure Γ
/-- Steps 5 and 6: s₁ modulo q, and Γ without its first value. -/
def otherForms : Turn State := do
  let (e, r) := (← moved L, ← residues (← point L.mask.2.1))
  need (r.length = 1280)
  givePrimes L.squares.1 ((← gamma L).tail ++ List.replicate 129 0)
  pure { y with s₁ := (polys 5 (List.zipWith (fun (a : ℤ) b => (a : Fq) - b) e r)).map ntt }
/-- Step 7: both masks and Y_i + R_i. The digits of each mask are kept twice, once for each comparison. -/
def masks : Turn State := do
  let under ← primes (← told L.under.2)
  need (under.length = 12)
  let tops := (List.range 12).filter (under[·]! = 1)
  if tops.length < 2 then throw .Test
  let (Y₁, Y₂) := (← gamma L, ← primes (← point L.squares.2))
  need (y.bits.length = 188)
  let R (i : ℕ) := (y.bits.drop (108 + 40 * i)).take 40 ++ (y.bits.drop (9 * tops[i]!)).take 9
  let value (i : ℕ) := ((R i).mapIdx fun j b => b * 2 ^ j).sum
  givePrimes L.sums.1 [Y₁[0]! + value 0, Y₂[0]! + value 1]
  pure { y with bits := R 0 ++ R 0 ++ R 1 ++ R 1 }
def sums : Turn (List Fp) := do let D ← primes (← told L.sums.2); need (D.length = 2); pure D
/-- Step 8: the leaves for the masks, on D_i + 1 and (D_i - y_i) mod P. -/
def compareMasks : Turn State := do
  let D ← sums L
  need (y.bits.length = 196)
  pure { y with bits := [], nodes := leaves y.bits ((List.range 2).flatMap fun i => [D[i]!.val + 1, (D[i]! - cap i).val]) }
/-- b_i is the first root less the second, plus 1 if D_i < y_i. -/
def inside (roots : List Fp) : Turn Unit := do
  let D ← sums L
  need (roots.length = 4)
  (List.range 2).forM fun i => givePrimes L.inside.val[i]! [roots[2 * i]! - roots[2 * i + 1]! + if D[i]!.val < cap i then 1 else 0]
/-- Steps 9 and 10: the points of A s₁ + s₂. -/
def publicKey : Turn Unit := do
  let A ← refuses (orElse .Test (expandA ml65 real used (← seed L)))
  inRuns L.t.val (image A y.s₁ y.s₂) giveResidues
/-- What the next round needs, after the reply to round r. -/
def work : Turn State := do
  let r ← done
  let y ← (match r with
    | 0 => do givePrimes L.zeros.val[0]! (List.replicate 128 0); givePrimes L.zeros.val[1]! [0]; pure y
    | 1 => candidates L y
    | 2 => keyParts L y
    | 3 => otherForms L y
    | 6 => masks L y
    | 7 => compareMasks L y
    | 14 => do if (← primes (← told L.passes))[0]! = 1 then pure y else throw .Test
    | 15 => do publicKey L y; pure y
    | _ => pure y)
  let a ← (if r < 7 then climb L.trees.val[0]! 12 9 y.nodes else climb L.trees.val[1]! 4 49 y.nodes)
  a.2.forM fun roots => if r < 7 then givePrimes L.under.1 roots else inside L roots
  pure { y with nodes := a.1 }
end
/-- take, the turn, and send. -/
def round [seed_engine.Ext] (L : program.Layout) (y : State) (r : run.Run) (k : keys.Keys) (reply : Slice U8) :
    Result (Option (Except Abort (alloc.vec.Vec U8 × run.Run × State))) := do
  let a ← run.Run.take r k reply
  match a with
  | (.Err e, _) => pure (some (.error e))
  | (.Ok _, r) => match work L y r with
    | none => pure none
    | some (.error e, _) => pure (some (.error e))
    | some (.ok y, r) => do
      let a ← run.Run.send r k
      match a with
      | (.Err e, _) => pure (some (.error e))
      | (.Ok out, r) => pure (some (.ok (out, r, y)))

/-! ## Pass -/
/-- The holders, ρ and t; the points of s₁ modulo 2^17 slot by slot and of Γ; the own tag keys; and the points of all K_v, K'_v and σ_v. -/
structure Made where
  holders : Array U8 64#usize
  ρ : Bytes
  t : List Fq
  ring : List (List ℕ)
  gamma : List Fp
  (tag tags : List F × List K)
  sigmas : List F
def made (p : profile.Profile) (j : ℕ) (L : program.Layout) : Turn Made := do
  let (ρ, t) := (← seed L, ← joined L.t.val (fun x => do residues (← told x.2)) 1536)
  let _ ← refuses (orElse .Test (expandA ml65 real used ρ))
  let n := tagged p
  let tags := (← joined L.tags.val (fun x => do overF (← point x.1)) (n * 256), ← joined L.tags.val (fun x => do overK (← point x.2)) (n * 24))
  let σ ← joined L.sigmas.val (fun w => do overF (← point w)) (n * 256)
  let (m, e) := (deg p.cores, ← moved L)
  let ring ← L.mask.2.2.val.mapM fun w => do
    let r ← ring m 17 (← point w)
    need (r.length = 1280)
    pure ((List.range m).flatMap fun c => List.zipWith (fun (a : ℤ) b => (coordsG m 17 (a - b))[c]!) e r)
  need (ring.length = slots p)
  let own := L.tags.val[j]?.toList
  let tag := (← joined own (fun x => do overF (← value x.1)) (min 1 n * 256), ← joined own (fun x => do overK (← value x.2)) (min 1 n * 24))
  pure ⟨(← plan).terms.holders, ρ, t, ring, ← gamma L, tag, tags, σ⟩

/-! ## Readings -/
/-- The layout has the shape that the script gives. -/
structure Shaped (p : profile.Profile) (L : program.Layout) : Prop where
  runs : L.trits_p.val.length = N p ∧ L.trits_q.val.length = N p ∧ L.moves.val.length = N p ∧ L.t.val.length = N p
  tags : L.tags.val.length = tagged p ∧ L.sigmas.val.length = tagged p
  trees : (L.trees.val.map fun t => (t.from.val, t.levels.val.length)) = [(1, 4), (7, 6)]
def HoldsP (v : List U64) (l : List Fp) : Prop := RedP v ∧ v.map resP = l
/-- The state of the code holds y. -/
structure Holds (g : keygen.Keygen) (y : State) : Prop where
  fixed : Row g.profile ∧ g.me.val < N g.profile ∧ Shaped g.profile g.layout ∧ g.without.val = 0
  bits : HoldsP g.bits.val.val y.bits
  nodes : g.nodes.count.val = y.nodes.length ∧ HoldsP g.nodes.below.val.val (y.nodes.flatten.map (·.1)) ∧
    HoldsP g.nodes.equal.val.val (y.nodes.flatten.map (·.2))
  s₁ : g.s1.val.length = 5 ∧ AllRed g.s1.val 5 ∧ vq g.s1.val 5 = y.s₁
  s₂ : g.s2.val.length = 6 ∧ AllRed g.s2.val 6 ∧ vq g.s2.val 6 = y.s₂
/-- g' differs from g in what it computes alone. -/
def Same (g g' : keygen.Keygen) : Prop :=
  g'.profile = g.profile ∧ g'.me = g.me ∧ g'.setup = g.setup ∧ g'.keys = g.keys ∧ g'.layout = g.layout ∧ g'.fresh = g.fresh ∧
    g'.shut = g.shut
/-- The share that a holder stores after the last digest d. -/
structure IsShare (g : keygen.Keygen) (d : Bytes) (x : Made) (sh : key.Share) : Prop where
  group : FitShare sh ∧ sh.group.profile = g.profile ∧ sh.group.holders = x.holders ∧ sh.group.setup = g.setup ∧
    bytes sh.group.kid.val = digest "seed-engine/keyname" d ∧ rho sh.group = x.ρ ∧ tOf sh.group = polys 6 x.t
  own : sh.me = g.me ∧ bytes sh.own.val = ownKey (bytes g.fresh.val) sh ∧ sh.origin = .Run ∧
    bytes sh.keys.val = boundOf sh (bytes g.keys.val)
  key : sh.s1 = g.s1 ∧ sh.s2 = g.s2 ∧ sh.ring.val.map (nats ·.val) = x.ring ∧ HoldsP sh.gamma.val x.gamma
  tags : (elsF sh.tag.1.val, elsK sh.tag.2.val) = x.tag ∧
    (elsF sh.tags.1.val, elsK sh.tags.2.val) = x.tags ∧ elsF sh.sigmas.val = x.sigmas

/-! ## Claims -/
variable [X : serac.Ext]
/-- **The program.** new refuses a profile that is no row or differs from the terms, and else runs the script. -/
def LaysOut : Prop := Words64 → ∀ p t r, Valid t → program p t = .ok r →
  program.Layout.new p t ⦃ x => x = r ∧ ∀ a, x = .Ok a → Shaped p a.1 ⦄

/-- **A holder starts** with its salt and the plan. On a list with FewKeys it refuses keys whose origin is not the dealer with the public key o (a run if there is none) or that do not serve
the holders of the ML-KEM keys h, sealed keys and a sealed profile. -/
def Starts : Prop := Words64 → ∀ p k o h (salt : Array U8 64#usize) own, Either k → NunatakCores.FewKeys h →
  (¬ NunatakCores.OnRecord k o h ∨ k.«seal».isSome → keygen.Keygen.new p (k, o, h) salt own ⦃ r => r = .Err .Order ⦄) ∧
  ∀ l, NunatakCores.OnRecord k o h → k.«seal» = none → program p k.terms = .ok l →
  keygen.Keygen.new p (k, o, h) salt own ⦃ r => match l, r with
    | .Ok l, .Ok a => p.sealed = false ∧ a.1.shut = false ∧ Holds a.1 ⟨[], [], polys 5 [], polys 6 []⟩ ∧ a.1.profile = p ∧ a.1.me = k.me ∧ a.1.setup = k.«name» ∧
        bytes a.1.keys.val = sealOf k ∧ a.1.layout = l.1 ∧ a.1.fresh = own ∧ a.1.run = none ∧ ∃ s kid, a.1.waiting = some (s, l.2) ∧ bytes kid.val = standIn p k.terms ∧
          name.Salt.draw k kid salt = .ok s ∧ a.2.val = s.bytes.val
    | .Ok _, .Err e => p.sealed ∧ e = .Order
    | .Err e, .Err e' => e = e'
    | _, _ => False ⦄

/-- **Steps and Pass.** A holder refuses other keys. It joins on a request with no body, and then reads all bytes as the machine does.
finish refuses a run of the sealed form. -/
def Steps : Prop := Words64 → ∀ g y (b : Slice U8), Holds g y →
  keygen.Keygen.waits_for_verdict g ⦃ r => (r = true ↔ ∃ x ∈ g.run, x.stage = .Verdict) ⦄ ∧
  (∀ k, Either k → let call := keygen.Keygen.step g k b
    (Seal.delta k ≠ bytes g.keys.val ∨ g.waiting = none ∧ g.run = none → call ⦃ r => r = .Err .Order ⦄) ∧ (Seal.delta k = bytes g.keys.val →
      (∀ s P q, g.waiting = some (s, P) → name.Request.decode b = .ok q → match q with
        | .Err e => call ⦃ r => r = .Err e ⦄
        | .Ok q => if q.body.val ≠ [] then call ⦃ r => r = .Err .Order ⦄ else ∀ a, run.Run.start k s q nothing P = .ok a →
          call ⦃ r => match a with
            | .Ok a => r = .Ok ({ g with waiting := none, run := some a.1 }, a.2)
            | .Err e => r = .Err e ⦄) ∧
      ∀ x a, g.waiting = none → g.run = some x → round g.layout y x k b = .ok (some a) → call ⦃ r => Matches
        (fun u v => u.2 = v.1 ∧ u.1.run = some v.2.1 ∧ u.1.waiting = none ∧ Same g u.1 ∧ Holds u.1 v.2.2) r a ⦄)) ∧
  (g.shut ∨ g.run = none → keygen.Keygen.finish g b ⦃ r => r = .Err .Order ⦄) ∧
  ∀ x a, g.shut = false → g.run = some x → pass (made g.profile g.me.val g.layout) x b = .ok (some a) →
    keygen.Keygen.finish g b ⦃ r => Matches (fun sh v => IsShare g (bytes v.1.val) v.2 sh) r a ⦄

/-- **The coordinator's part.** It takes N salts of 64 bytes once, gives each holder the request, and then relays. -/
def Hosts : Prop := Words64 →
  (∀ p t setup l, Valid t → program p t = .ok l → keygen.Host.new p t setup ⦃ r => match l with
    | .Ok l => r = .Ok ⟨p, t, setup, some l.2, none⟩
    | .Err e => r = .Err e ⦄) ∧
  ∀ (h : keygen.Host) (m : Slice (alloc.vec.Vec U8)), Row h.profile → Valid h.terms → let call := keygen.Host.round h m
    (∀ x a, h.relay = some x → relay.Relay.round x m = .ok a → call ⦃ r h' => r = a.1 ∧ h' = { h with relay := some a.2 } ⦄) ∧
    (h.relay = none → match h.plan with
      | none => call ⦃ r h' => r = .Err .Order ∧ h' = h ⦄
      | some P =>
        if m.val.length ≠ h.terms.n.val then call ⦃ r h' => r = .Err .Order ∧ h' = { h with plan := none } ⦄
        else if ∃ s ∈ m.val, s.val.length ≠ 64 then call ⦃ r h' => r = .Err .Malformed ∧ h' = { h with plan := none } ⦄
        else ∀ (q : name.Request) id x, bytes q.kid.val = standIn h.profile h.terms → q.setup = h.setup → q.preparers.val = 2 ^ h.terms.n.val - 1 →
          q.outsiders.val = 0 → q.body.val = [] → q.salts.val.map (·.val) = m.val.map (·.val) → bytes id.val = rid q [] →
          relay.Relay.new P id = .ok x → call ⦃ r h' => h' = { h with plan := none, relay := some x } ∧
            ∃ out, r = .Ok out ∧ out.val.map (bytes ·.val) = List.replicate h.terms.n.val (requestBytes q) ⦄)

/-- **On true values the tree compares, and trits modulo P and b_i are those of the model.** With bits x and kept values that are the true products,
the root of number i is 1 if it lies under its bound, and else 0. The trit modulo P is tritOf, and b_i is testBit. -/
def TrueValues : Prop :=
  (∀ (n : ℕ) (x bounds : List ℕ), 1 ≤ n → n ≤ 128 → x.length = bounds.length → (∀ a ∈ x ++ bounds, a < 2 ^ n) →
    let level (y : Nodes) := joinUp y ((couples y).map (fun c => c.2.2 * c.1.1 + c.2.1) ++ (couples y).map fun c => c.2.2 * c.1.2)
    (level^[(widths n).length] (leaves (x.flatMap fun a => (List.range n).map fun j => (a.testBit j).toNat) bounds)).map (·.map (·.1)) =
      List.zipWith (fun a b => [if a < b then 1 else 0]) x bounds) ∧
  (∀ a : Fp, tritPointP a (a ^ 2) (a ^ 3) = tritOf (a ^ 3) a) ∧
  ∀ Y R : Fp, ∀ i < 2, let D := Y + R
    ((if R.val < D.val + 1 then 1 else 0) - (if R.val < (D - cap i).val then 1 else 0) + if D.val < cap i then 1 else 0 : ℤ) =
      MoulinCores.testBit Y (cap i) R

end Refine.Serac.Keygen
