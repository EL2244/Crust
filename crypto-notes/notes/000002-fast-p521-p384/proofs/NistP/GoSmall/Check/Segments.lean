import NistP.GoSmall.Check.Blocks
/-!
# Pieces of units on planes: what is checked of their code (not trusted: Asm/Walk.lean)

Base nD is the stack, nD + 1 the space, and nD + 2 + b a place in plane 0, which moves.
-/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- Words lo to hi − 1 from base b, in each plane. -/
structure Win where
  (b lo hi : Nat)
  w : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An element: at j from base b, in words first + step·k of the space, or in lane j of the vector registers from r on. -/
inductive El where
  | plane (b j : Nat) | flat (first step : Nat) | lane (r j : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `out` becomes function number fn of the elements `ins`. -/
structure Piece where
  fn : Nat
  ins : List El
  out : El
  deriving Repr, Inhabited

structure Seg where
  (entry limbs stride : Nat)
  exit : Val
  wins : List Win := []
  flats : List (Nat × Nat × Bool) := []      -- words of the space
  below : Nat := 0                           -- words of the frame, from base nD on
  saves : Bool := false                      -- they are written
  stack : Nat := 0                           -- words that are read above them
  given : List (Place × Val) := []           -- constants and pointers, with bases counted from the stack's
  nums : List Place := []                    -- public inputs
  more : List Place := []                    -- other inputs
  left : List (Place × Val) := []            -- constants, pointers and inputs at the end
  outs : List Place := []                    -- results that follow from nums
  control : Fn := ⟨0, [], []⟩                -- these, and the conditions of the path
  kept : List Loc := []
  pieces : List Piece := []
  ends : List Place := []                    -- further results: those of this function of all inputs
  program : Fn := ⟨0, [], []⟩
  path : List Bool := []
  steps : Nat := 0
  deriving Inhabited

def moved (nD : Nat) : Place → Place
  | .cell b k => .cell (nD + b) k | x => x
def movedVal (nD : Nat) : Val → Val
  | .ptr b o => .ptr (nD + b) o | x => x

def plain : Val → Bool
  | .out _ | .low .. => false | _ => true

namespace Seg
variable (S : Seg) (nD : Nat)

def places : El → List Place
  | .plane b j => (List.range S.limbs).map fun k => .cell (2 + b) (S.stride * k + j)
  | .flat a d => (List.range S.limbs).map fun k => .cell 1 (a + d * k)
  | .lane r j => (List.range S.limbs).map fun k => .reg (Loc.v (r + k) j)
def regions : List Region :=
  (if S.below = 0 then [] else [⟨nD, 0, 8 * S.below, S.saves⟩]) ++ ⟨nD, 8 * S.below, 8 * (S.below + S.stack), false⟩ :: S.flats.map (fun r => ⟨nD + 1, 8 * r.1, 8 * r.2.1, r.2.2⟩) ++
    S.wins.flatMap fun v => (List.range S.limbs).map fun k => ⟨nD + 2 + v.b, 8 * (S.stride * k + v.lo), 8 * (S.stride * k + v.hi), v.w⟩
def els : List El := (S.wins.flatMap fun v => (List.range' v.lo (v.hi - v.lo)).map (.plane v.b)).eraseDups ++
  ((S.pieces.flatMap (·.ins)).filter fun | .plane .. => false | _ => true).eraseDups
def ins : List Place := S.nums ++ S.more ++ S.els.flatMap S.places
def results : List Place := S.outs ++ (S.pieces.flatMap (S.places ·.out) ++ S.ends)
def job (steps : Nat) : Job :=
  { entry := S.entry, regions := S.regions nD, aligns := [(nD, 16, 0)], nArg := S.ins.length, pub := List.range S.nums.length, outs := S.results.map (moved nD), steps, uses := [], path := S.path
    pre := S.given.map (fun e => (moved nD e.1, movedVal nD e.2)) ++ S.ins.zipIdx.map fun e => (moved nD e.1, .inp e.2) }
/-- The number of the first input of an element. -/
def first (e : El) : Nat := S.nums.length + S.more.length + S.limbs * S.els.idxOf e
def calling (n fn : Nat) (args : List Nat) (k : Nat) : Fn := ⟨n, [.app fn (args.map .n) k], (List.range k).map fun j => .n (n + j)⟩
def call (x : Piece) : Fn := calling S.ins.length x.fn (x.ins.flatMap fun e => (List.range S.limbs).map (S.first e + ·)) S.limbs

def asserts (f : Fn) : List Atom := f.body.filterMap fun | .assert a => some a | _ => none
/-- Without its assertions, which become results. -/
def noCall : Stmt → Bool
  | .app .. => false | _ => true
def makes : Stmt → Bool
  | .assert _ => false | _ => true
def opened (f : Fn) (outs : List Atom) : Fn := ⟨f.nIn, f.body.filter makes, outs⟩
def inside (p : Place) : Bool := match p with
  | .reg _ => true
  | .cell b k => (S.regions 0).any fun r => r.base == b && r.lo ≤ 8 * k && 8 * k + 8 ≤ r.hi

def ok (p : Program) (table : Trie Fn) : Bool :=
  let nD := p.data.length
  ((S.exit matches .code _ | .inp _) && (S.left.all (plain ·.2) && S.given.all (closed ·.2))) && runs p (S.job nD) S.steps S.exit fun c f =>
    (S.results.zipIdx.all fun e => c.post.contains (moved nD e.1, .out e.2) && S.inside e.1) &&
    (S.left.all fun e => c.post.contains (moved nD e.1, movedVal nD e.2) && S.inside e.1) && S.kept.all (free c) &&
    f.body.all noCall && wfBody f.nIn f.body && f.nIn == S.ins.length && f.outs.length == S.results.length &&
    (noAsserts S.control && sameFn (Trie.nil.set 0 S.control) 8 (opened f (f.outs.take S.outs.length ++ asserts f)) (calling f.nIn 0 (List.range S.nums.length) S.control.outs.length)) &&
    (S.ends.isEmpty || sameFn table 8 (opened f (f.outs.drop (S.outs.length + S.limbs * S.pieces.length))) S.program) &&
    S.pieces.zipIdx.all fun x => x.1.ins.all S.els.contains &&
      sameFn table 8 (opened f ((f.outs.drop (S.outs.length + S.limbs * x.2)).take S.limbs)) (S.call x.1)
end Seg

end NistP.GoSmall.Asm.Arm
