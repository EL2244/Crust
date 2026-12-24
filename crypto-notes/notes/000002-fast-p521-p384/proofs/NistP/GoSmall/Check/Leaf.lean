import Isa.Sym.Exec
import NistP.Word.Norm
import NistP.GoSmall.Check.Blocks
/-!
# Units without a loop over elements: what is checked

Nothing here is trusted: GoSmall/Asm/Look.lean proves what the checks give.
-/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

def jobOf (c : Contract) (steps : Nat) (uses : List Use := []) : Job :=
  { entry := c.entry, regions := c.regions, aligns := c.aligns, pre := c.pre, nArg := match c.exit with | .inp n => n | _ => 0, pub := c.pub,
    outs := c.post.filterMap fun | (pl, .out _) => some pl | _ => none, steps, uses }

def byPlace : List (Place × Val) → Trie (Place × Val)
  | [] => .nil
  | e :: r => (byPlace r).set e.1.key e

/-- `Contract.coarser`, with tables. -/
def weaker (post d : List (Place × Val)) (tPost tD : Trie (Place × Val)) : Bool :=
  post.all (fun e => e.2 == .any || tD.get e.1.key == some e) && d.all fun e => (tPost.get e.1.key).any (·.1 == e.1)

def noAssert (f : Fn) : Bool := f.body.all fun | .assert _ => false | _ => true

/-- The function that the code computes under the contract, if it keeps to it and reaches its exit in so many steps. -/
def underWith (p : Program) (uses : List Use) (c : Contract) (steps : Nat) : Option Fn :=
  match check p (jobOf c steps uses) with
  | some (d, f) => if { d with post := c.post } == c && weaker c.post d.post (byPlace c.post) (byPlace d.post) && noAssert f then some f else none
  | none => none

def under (p : Program) (c : Contract) (steps : Nat) : Option Fn := (underWith p [] c steps).filter noAsserts

/-! Units that are given planes w and offsets into them begin by adding these.  That part is run on unknown numbers, and the rest once for all
offsets, on planes that begin at the offset (Asm/Offset.lean). -/

structure Split where
  mid : Nat                      -- where the rest begins
  w : Nat                        -- the word of the stack that holds w
  offs : List (Nat × Nat)        -- those of the offsets, each with its value in the contract for offset 0
  regs : List Loc                -- where the sums are
  keep : List (Loc × Nat)        -- registers that are inputs of the contract
  head : Nat
  tail : Nat

/-- x0 + 8·x1, and x0 + 8·x2. -/
def offsets : Nat → Fn
  | 1 => ⟨2, [.op .shl (.n 1) (.c 3) (.c 0), .op .add (.n 0) (.n 2) (.c 0)], [.n 3]⟩
  | _ => ⟨3, [.op .shl (.n 1) (.c 3) (.c 0), .op .shl (.n 2) (.c 3) (.c 0), .op .add (.n 0) (.n 3) (.c 0), .op .add (.n 0) (.n 4) (.c 0)], [.n 5, .n 6]⟩

/-- The value names no address in the planes. -/
def apart (b : Nat) : Val → Bool
  | .ptr a _ => a != b
  | _ => true

def onStack (nD : Nat) : Place → Bool
  | .reg _ => true
  | .cell b _ => b == nD

def args (nD w : Nat) (offs : List (Nat × Nat)) : List Place := .cell nD w :: offs.map fun e => .cell nD e.1

namespace Split
variable (S : Split) (nD : Nat) (c : Contract)

def job (steps : Nat) : Job :=
  { entry := c.entry, regions := c.regions.filter (·.base == nD), aligns := []
    pre := (args nD S.w S.offs ++ S.keep.map (Place.reg ·.1)).zipIdx.map (fun e => (e.1, .inp e.2)) ++
      c.pre.filter fun e => closed e.2 && onStack nD e.1 && !(args nD S.w S.offs).contains e.1
    nArg := 1 + S.offs.length, pub := List.range (1 + S.offs.length), outs := S.regs.map .reg, steps, uses := [] }

/-- What is known after the first part, in the terms of the contract. -/
def after : Val → Option Val
  | .out j => S.offs[j]?.map fun e => .ptr (nD + 1) (.ofNat 64 (8 * e.2))
  | .inp i => if 1 + S.offs.length ≤ i then S.keep[i - (1 + S.offs.length)]?.map (.inp ·.2) else none
  | v => if closed v && apart (nD + 1) v then some v else none

def rest (post : List (Place × Val)) : Contract :=
  { c with
    entry := S.mid
    pre := post.filterMap (fun e => (S.after nD e.2).map (e.1, ·)) ++
      c.pre.filter fun e => !(args nD S.w S.offs).contains e.1 && post.all (·.1 != e.1) }
end Split

def split (p : Program) (S : Split) (c : Contract) : Option Fn :=
  let nD := p.data.length
  match check p (S.job nD c S.head) with
  | some (h, g) =>
    if h.entry == c.entry && h.regions == (S.job nD c S.head).regions && h.aligns == [] && h.pre == (S.job nD c S.head).pre &&
      h.pub == List.range (1 + S.offs.length) && h.exit == .code S.mid && noAsserts g && (S.offs.length == 1 || S.offs.length == 2) &&
      sameFn .nil 0 g (offsets S.offs.length) && h.post.all (fun e => onStack nD e.1 && c.post.any (·.1 == e.1)) &&
      c.aligns == [] && c.regions.all (fun r => r.lo < r.hi && nD ≤ r.base) && apart (nD + 1) c.exit && c.post.all (apart (nD + 1) ·.2) &&
      c.pre.all (fun e => (args nD S.w S.offs).contains e.1 || apart (nD + 1) e.2) && S.keep.all (fun e => c.pre.contains (.reg e.1, .inp e.2))
    then under p (S.rest nD c h.post) S.tail else none
  | none => none

/-! Lookups: the function is run once for each digit and each of its values, on what is then known of the nodes. -/

inductive K where
  | c (v : W)
  | inp (i : Nat)
  | diff (a b : Nat)      -- input a less input b
  | or (a b : Nat)
  | high (i k : Nat)      -- input i without its low k bytes
  | byte (i k : Nat)
  | top
  deriving DecidableEq, Inhabited

/-- Bits lo to lo + len − 1 of input i are v. -/
structure Window where
  i : Nat
  lo : Nat
  len : Nat
  v : Nat

def atomK (nIn : Nat) (t : Trie K) : Atom → K
  | .c v => .c v
  | .n i => match t.get i with
    | some k => k
    | none => if i < nIn then .inp i else .top

def catK (w : Window) (σ : Atom → K) : List Slice → Option Nat
  | [] => some 0
  | s :: r => match σ s.src with
    | .c v => (catK w σ r).map (v.toNat >>> s.lo % 2 ^ s.len + 2 ^ s.len * ·)
    | .inp i => if i = w.i ∧ w.lo ≤ s.lo ∧ s.lo + s.len ≤ w.lo + w.len then (catK w σ r).map (w.v >>> (s.lo - w.lo) % 2 ^ s.len + 2 ^ s.len * ·) else none
    | _ => none

/-- The slices are the bytes of input i from byte k on. -/
def bytesK (σ : Atom → K) (i : Nat) : List Slice → Nat → Bool
  | [], k => k == 8
  | s :: r, k => s.lo == 0 && s.len == 8 && σ s.src == .byte i k && bytesK σ i r (k + 1)

def opK : Op → K → K → K → K
  | .mux, .c a, b, c => if a = 0 then c else b
  | o, .c a, .c b, .c c => .c (o.eval a b c)
  | .or, .inp a, .inp b, _ => .or a b
  | .or, a, .c b, _ => if b = 0 then a else .top
  | .sub, .inp a, .inp b, _ => .diff a b
  | .shr, .inp a, .c b, _ => if b.toNat % 8 = 0 ∧ b.toNat < 64 then .high a (b.toNat / 8) else .top
  | _, _, _, _ => .top

def sliceK (σ : Atom → K) : List Slice → K
  | [] => .top
  | s :: r => match σ s.src, r with
    | .high i k, [] => if s.lo = 0 ∧ s.len = 8 then .byte i k else .top
    | .byte i _, _ => if bytesK σ i (s :: r) 0 then .inp i else .top
    | _, _ => .top

/-- What function 0 gives at some of its results if two of its arguments are the constants of an entry. -/
structure Memo where
  a : Nat
  b : Nat
  outs : List Nat
  table : Trie (W × W × List K)
  deriving Inhabited

def Memo.key (x y : W) : Nat := x.toNat % 256 * 4 + y.toNat / 8 % 4

def K.put (args : List K) : K → K
  | .c v => .c v
  | .inp i => args.getD i .top
  | .or a b => if args.getD a .top = .c 0 then args.getD b .top else .top
  | _ => .top

def Memo.call (M : Memo) (args : List K) : List K :=
  match args.getD M.a .top, args.getD M.b .top with
  | .c x, .c y => match M.table.get (Memo.key x y) with
    | some e => if e.1 = x ∧ e.2.1 = y then e.2.2.map (K.put args) else []
    | none => []
  | _, _ => []

def setAll (i : Nat) : List Nat → List K → Trie K → Trie K
  | o :: l, k :: r, t => setAll i l r (t.set (i + o) k)
  | _, _, t => t

def runK (nIn : Nat) (w : Window) (M : Memo) : List (Nat × Stmt) → Trie K → Trie K
  | [], t => t
  | (i, .op o a b c) :: r, t => runK nIn w M r (t.set i (opK o (atomK nIn t a) (atomK nIn t b) (atomK nIn t c)))
  | (i, .cat l) :: r, t => runK nIn w M r (t.set i (match catK w (atomK nIn t) l with | some n => .c (.ofNat 64 n) | none => sliceK (atomK nIn t) l))
  | (i, .sel x l) :: r, t => runK nIn w M r (t.set i (match atomK nIn t x with | .c v => atomK nIn t (l.getD v.toNat (.c 0)) | _ => .top))
  | (i, .app f l n) :: r, t => runK nIn w M r (if f = 0 ∧ M.outs.all (· < n) then setAll i M.outs (M.call (l.map (atomK nIn t))) t else t)
  | (_, .assert _) :: r, t => runK nIn w M r t

/-- The statements that are not marked, with their numbers. -/
def live : List Stmt → List Bool → Nat → List (Nat × Stmt)
  | [], _, _ => []
  | s :: r, true :: d, i => live r d (i + s.width)
  | s :: r, d, i => (i, s) :: live r d.tail (i + s.width)

def needed (f : Fn) (outs : List Nat) : List (Nat × Stmt) := live f.body (deadOf (f.pick outs)) f.nIn

def Memo.holds (M : Memo) (nIn : Nat) (body : List (Nat × Stmt)) (outs : List Atom) : Bool :=
  allBelow (fun n => (M.table.get n).all fun e =>
    outs.map (atomK nIn (runK nIn ⟨0, 0, 0, 0⟩ default body ((Trie.nil.set M.a (.c e.1)).set M.b (.c e.2.1)))) == e.2.2) 1024

def Memo.ok (g : Fn) (M : Memo) : Bool := M.a < g.nIn && M.b < g.nIn && M.holds g.nIn (needed g M.outs) (g.pick M.outs).outs

/-- 1 if the lowest bit of a digit does not matter. -/
def Look.skip (L : Look) : Nat := if L.negate.isSome then 0 else 1

def Look.want (L : Look) (v k : Nat) : K :=
  match L.negate, v % 2 with
  | some b, 1 => .diff (b + k) (L.entry k (v / 2))
  | _, _ => .inp (L.entry k (v / 2))

def Look.lane (L : Look) (M : Memo) (nIn j : Nat) (body : List (Nat × Stmt)) (outs : List Atom) : Bool :=
  allBelow (fun u => outs.map (atomK nIn (runK nIn ⟨L.digits + j / 4, 16 * (j % 4) + L.skip, L.width - L.skip, u⟩ M body .nil)) ==
    (List.range L.limbs).map (L.want (u * 2 ^ L.skip))) (2 * L.size / 2 ^ L.skip)

def Look.ok (L : Look) (ms : List Memo) (f : Fn) : Bool :=
  wfBody f.nIn f.body && 1 ≤ L.width && allBelow (fun j => let outs := (List.range L.limbs).map (L.out j)
    L.lane (ms.getD j default) f.nIn j (needed f outs) (f.pick outs).outs) L.n

/-- scanThree: the body of its loop is checked once, as function 0, and applied for each group. -/
structure Three where
  body : Fn
  memos : List Memo
  whole : List Fn                        -- for each number of groups
  jobs : List (Job × List Nat)           -- for each number of limbs: the job of the body, and the steps for each number of groups

def threeRuns (p : Program) (entry : Nat) (groups : List Nat) (T : Three) (limbs : Nat) (j : Job × List Nat) : Bool :=
  match check p j.1 with
  | some (c, g) => j.1.uses == [] && g == T.body &&
      allWith (fun x k => underWith p [⟨0, c, g.nIn, g.outs.length⟩] (threeCall p.data.length entry x.1 limbs) k == some x.2) (groups.zip T.whole) j.2
  | none => false

def threeOk (p : Program) (entry : Nat) (groups limbs : List Nat) (T : Three) : Bool :=
  noAsserts T.body && wfBody T.body.nIn T.body.body && T.memos.all (Memo.ok T.body) && allWith (fun g f => (threeLook g).ok T.memos f) groups T.whole &&
    allWith (threeRuns p entry groups T) limbs T.jobs

end NistP.GoSmall.Asm
