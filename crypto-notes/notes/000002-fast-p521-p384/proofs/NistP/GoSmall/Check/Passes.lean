import NistP.GoSmall.Check.Leaf
import NistP.Cert.Inv.NeonDefs
import NistP.Word.Covers
import NistP.Word.Table
/-! # Units that repeat a pass, with or without an exit by a test: what is checked (not trusted: Asm/Passes.lean) -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
open NistP.Cert.Inv.Neon (nodes)

/-- Numbers of functions: start takes all inputs to the state of w words; pass and finish take the state and the inputs `more`; test is not zero at an exit.
`last`: the last pass is tested too. -/
structure Passes where
  (nIn w nOut start pass test finish : Nat)
  more : List Nat
  last : Bool
  flip : Bool := false      -- test is zero at an exit

namespace Passes
variable (L : Passes)

/-- The passes from the state at s on, with the next node i.  A test fails (0), holds (1) or is not made (2). -/
def rounds : List Nat → Nat → Nat → List Stmt × Nat × Nat
  | [], s, i => ([], s, i)
  | k :: r, s, i =>
    let z := rounds r i (i + L.w + 2)
    ([.app L.pass (nodes s L.w ++ L.more.map .n) L.w, .app L.test (nodes i L.w) 1, .op .eqz (.n (i + L.w)) (.c 0) (.c 0),
      .assert (if k = 0 then .n (i + L.w + (!L.flip).toNat) else if k = 1 then .n (i + L.w + L.flip.toNat) else .c 1)] ++ z.1, z.2)
def fn (tests : List Nat) : Fn :=
  let r := L.rounds tests L.nIn (L.nIn + L.w)
  ⟨L.nIn, .app L.start (nodes 0 L.nIn) L.w :: r.1 ++ [.app L.finish (nodes r.2.1 L.w ++ L.more.map .n) L.nOut], nodes r.2.2 L.nOut⟩

/-- The exits after 1, 2, … passes, and all N passes. -/
def paths (N : Nat) : List (List Nat) :=
  (List.range (if L.last then N else N - 1)).map (fun t => .replicate t 0 ++ [1]) ++ [.replicate (N - 1) 0 ++ [if L.last then 0 else 2]]
end Passes

/-- Along the path the code keeps to c, and f covers what it computes. -/
def along (p : Program) (t : Trie Fn) (c : Contract) (us : List Use) (path : List Bool) (f : Fn) (steps : Nat) : Bool :=
  (check p { jobOf c steps us with path }).any fun r =>
    { r.1 with post := c.post } == c && weaker c.post r.1.post (byPlace c.post) (byPlace r.1.post) && covers t 8 f r.2

/-- The jumps at the tests; taken: the direction of an exit. -/
def jumps (taken : Bool) (tests : List Nat) : List Bool := (tests.filter (· < 2)).map fun k => (k == 1) == taken

def Passes.whole (L : Passes) (p : Program) (t : Trie Fn) (c : Contract) (us : List Use) (N steps : Nat) : Bool :=
  L.more.all (· < L.nIn) && along p t c us [] (L.fn (.replicate N 2)) steps
def Passes.early (L : Passes) (p : Program) (t : Trie Fn) (c : Contract) (us : List Use) (N : Nat) (taken : Bool) (steps : List Nat) : Bool :=
  L.more.all (· < L.nIn) && c.pub == List.range L.nIn && 0 < N && allWith (fun x k => along p t c us (jumps taken x) (L.fn x) k) (L.paths N) steps

def called (nIn n : Nat) : Fn := ⟨nIn, [.app 0 (nodes 0 nIn) n], nodes nIn n⟩
/-- For each value of the flags of MXCSR, the call goes on as r. -/
def headOk (p : Program) (c : Nat → Contract) (r : Contract) (nIn n : Nat) (steps : List Nat) : Bool :=
  allWith (fun m k => along p .nil (c (0x1f80 + m)) [⟨0, r, nIn, n⟩] [] (called nIn n) k) (List.range 64) steps

end NistP.GoSmall.Asm
