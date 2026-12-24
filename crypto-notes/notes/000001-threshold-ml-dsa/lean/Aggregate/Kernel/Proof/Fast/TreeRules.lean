import Aggregate.Kernel.Proof.Fast.Gadgets
import Aggregate.Kernel.Proof.Fast.Outer
import Aggregate.Trees.Statement.Gadgets
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Rules

export Aggregate.Tree.Rec (Size height spot shiftBy Wrapped Child)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) {α β : Type}

def cut (l : List α) : List (List α) := lit (Nat.succ (Nat.div (len l) 64)) fun n => blocks 64 n l

def look (b : List (List (Lc R))) (k : Nat) : Lc R := lit k fun k => (b.getD (Nat.div k 64) []).getD (Nat.mod k 64) []

def or (a b : Lc R) : M R (Lc R) := do
  let n ← Fast.and O a b
  pure (add O (add O a b) n)

def union : List (Lc R) → Lc R → M R (Lc R)
  | [], v => pure v
  | x :: l, v => do
    let w ← Rules.or O v x
    union l w

def side (d : Lc R) (b : Bool) : Lc R := if b then d else add O d (const O 1)

def own (u : Nat) : List (Lc R) → Nat → Lc R → M R (Lc R)
  | [], _, p => pure p
  | d :: ds, l, p => do
    let q ← mulKK O p (side O d (u.testBit l))
    own u ds (l + 1) q

def placed (ds bits : List (Lc R)) (u : Nat) : M R (List (Lc R)) :=
  match ds with
  | [] => pure bits
  | d :: r => do
    let s ← own O u r 1 (side O d (u.testBit 0))
    seq (fun x => mulKK O s x) bits

def andWires (a b : Lc R) : M R (Lc R × Lc R × Lc R) := do
  let n ← andSlot
  eqK O (var O (andCol n 0)) a
  eqK O (var O (andCol n 1)) b
  pure (var O (andCol n 0), var O (andCol n 1), var O (andCol n 2))

def assertMasked (a : Lc R) (mask want : Nat) : M R Unit := do
  let x ← Fast.and O a (const O mask)
  eqK O x (const O want)

def mine (i : Nat) : Lc R := var O (stmt i)

def claim (i : Nat) (v : Lc R) : M R Unit := eqK O (mine O i) v

def ripple : List (Lc R × Lc R) → Lc R → M R (List (Lc R))
  | [], carry => pure [carry]
  | x :: l, carry => do
    let w ← andWires O (add O x.1 carry) (add O x.2 carry)
    let r ← ripple l (add O (add O w.2.2 w.1) x.1)
    pure (add O w.1 x.2 :: r)

def weighted (low : List (Lc R)) (top : Lc R) (weight : Nat) : M R (List (Lc R)) :=
  ripple O (low.zipIdx.map fun x => (x.1, if weight.testBit x.2 then top else [])) []

def plus (x y : Lc R) : M R (Lc R) := do
  let out ← hintK O
  let into := scale O out (O.ck 2)
  assertMasked O out (2 ^ 63) 0
  let both ← Fast.and O (add O x into) (add O y into)
  eqK O both (add O out into)
  pure (add O (add O x y) into)

def atMost (low high : Lc R) : M R Unit := do
  let gap ← hintK O
  let s ← plus O low gap
  eqK O s high

def below (a b : Lc R) : M R Unit := do
  let d ← hintK O
  let out ← hintK O
  let into := add O (scale O out (O.ck 2)) (one O)
  assertMasked O a (2 ^ 64 - 2 ^ 16 + 1) 1
  assertMasked O b (2 ^ 64 - 2 ^ 16 + 1) 1
  assertMasked O d (2 ^ 64 - 2 ^ 16) 0
  assertMasked O out (2 ^ 64 - 2 ^ 16) 0
  let maj ← Fast.and O (add O a into) (add O d into)
  eqK O maj (add O out into)
  eqK O (add O (add O a d) into) b

def middleLevel (a : Lc R) : M R Unit := assertMasked O a (2 ^ 64 - 1 - 0x3e) 65

def plane (clear : List (List (Lc R))) (start column e : Nat) : M R (Lc R) := do
  let parts ← seq (fun q => do
    let kept ← Fast.and O (look clear (start + 16 * (e / 4) + 4 * column + q)) (const O (0x1111111111111111 * 2 ^ (e % 4)))
    pure (scale O kept (O.ck (shiftBy q (e % 4))))) (List.range 4)
  pure (sum O parts)

def columns (clear : List (List (Lc R))) : M R (List (Nat × List (Lc R))) := do
  let a ← each O (List.range 64) fun j => do
    let x ← seq (plane O clear (128 * (j / 4)) (j % 4)) (List.range 32)
    let y₁ ← weighted O (x.take 11) (x.getD 11 []) 2046
    let y₂ ← weighted O ((x.drop 12).take 19) (x.getD 31 []) 523895
    pure [(j, y₁), (64 + j, y₂)]
  let b ← each O (List.range 44) fun j => do
    let x ← seq (plane O clear (2048 + 80 * (j / 4)) (j % 4)) (List.range 20)
    let y ← weighted O (x.take 19) (x.getD 19 []) 523895
    pure (128 + j, y)
  pure (a.flatten ++ b)

def wrapRules (c : Size) (digits bits clear : List (Lc R)) (count : Lc R) : M R Unit := do
  let _ ← each O (List.range (2 ^ c.height)) fun u => do
    let v ← placed O digits bits u
    seq (fun x => claim O (c.bitmap false + u * bits.length + x.2) x.1) v.zipIdx
  let cols ← columns O (cut clear)
  let _ ← each O cols fun x =>
    seq (fun e => claim O (c.sum false + spot x.1 e) (x.2.getD e [])) (List.range (height x.1))
  claim O (c.proofs false) (one O)
  let all ← plus O (mine O (c.signers false)) (const O 16)
  eqK O all count
  atMost O (one O) (mine O (c.signers false))
  let _ ← each O (chunks 4 (c.words + 3962) (List.range' (c.bitmap true) (c.words + 3962))) fun l =>
    seq (fun i => claim O i []) l

def wrapCircuit (c : Size) (pre : List Nat) (coms : Nat) (verify : (lanes com bits : List (Lc R)) → M R (Left R β))
    (clear : Left R β → List (Lc R)) (count : Left R β → Lc R) (fold : Lc R → List (Lc R) → List (Claim R) → M R α) :
    M R (Wrapped R β × α) := do
  claim O 1 (const O 65)
  let h ← hashIn O (salt O) 0x1d (pre.map (fun x => some (const O x)) ++ List.replicate coms none)
  let ds ← seq (fun _ => hintK O) (List.range c.height)
  assertBits O ds
  let t ← climb O (salt O) ds h.2
  let _ ← seq (fun i => claim O (9 + i) (t.2 i)) (List.range 7)
  let bits ← seq (fun _ => hintK O) (List.range (c.words / 2 ^ c.height))
  let o ← verify ((List.range 27).map fun i => mine O (c.message + i)) (h.1.drop pre.length) bits
  wrapRules O c ds bits (clear o) (count o)
  let a ← fold (const O 65) ((List.range 7).map fun i => mine O (2 + i)) o.claims
  flush O
  pure (⟨h.1, ds, bits, t.1, o⟩, a)

def claims (x : Child R β) : List (Claim R) :=
  let el (i : Nat) := joinAt O O.y (((x.stmt.drop (32 + 4 * i)).take 4).map some) 0 []
  [((List.range 45).reverse.map el, el 45), x.fresh]

def copied (src dst n : Nat) (first : List (Lc R)) (others : List (List (Lc R))) : M R Unit := do
  let _ ← each O (List.range n) fun j => do
    claim O (dst + j) (first.getD (src + j) [])
    seq (fun y => eqK O (first.getD (src + j) []) (y.getD (src + j) [])) others

def sameSalt (xs : List (List (Lc R))) : M R Unit := do
  let _ ← each O xs fun x => seq (fun i => eqK O (x.getD (16 + i) []) (mine O (16 + i))) (List.range 7)

def ordered (sw y₀ y₁ : Lc R) : M R (Bool → Lc R) := do
  let moved ← mulKK O sw (add O y₀ y₁)
  pure fun r => add O (if r then y₁ else y₀) moved

def counts (sw : Lc R) (x y : List (Lc R)) (place : Bool → Nat) (most : Nat) : M R Unit := do
  let z ← ordered O sw (y.getD (place false) []) (y.getD (place true) [])
  let _ ← seq (fun r => do
    let s ← plus O (x.getD (place r) []) (z r)
    atMost O s (const O most)
    claim O (place r) s) [false, true]

def exact (n : Nat) (l : List (Lc R × Lc R)) : M R (List (Lc R)) := do
  let t ← ripple O l []
  eqK O (t.getD n []) []
  pure t

def column (c : Size) (sw : Lc R) (x y : List (List (Lc R))) (j : Nat) : M R (Nat × List (Bool × List (Lc R))) := do
  let z ← seq (fun e => ordered O sw (look y (c.sum false + spot j e)) (look y (c.sum true + spot j e)))
    (List.range (height j))
  let sum (r : Bool) := exact O (height j) (z.zipIdx.map fun w => (look x (c.sum r + spot j w.2), w.1 r))
  let s₀ ← sum false
  let s₁ ← sum true
  pure (j, [(false, s₀), (true, s₁)])

def joinRules (c : Size) (x' y' : List (List (Lc R))) (x y : List (Lc R)) : M R (Lc R) := do
  middleLevel O (mine O 1)
  let _ ← seq (fun k => do middleLevel O (k.getD 1 []); below O (k.getD 1 []) (mine O 1)) [x, y]
  copied O 2 2 14 x [y]
  sameSalt O [x, y]
  copied O c.message c.message 27 x [y]
  let sw ← hintK O
  assertBits O [sw]
  let _ ← each O (List.range c.words) fun j => do
    let z ← ordered O sw (look y' (c.bitmap false + j)) (look y' (c.bitmap true + j))
    seq (fun r => do
      let both ← Fast.and O (look x' (c.bitmap r + j)) (z r)
      eqK O both []
      claim O (c.bitmap r + j) (add O (look x' (c.bitmap r + j)) (z r))) [false, true]
  counts O sw x y c.proofs 64
  counts O sw x y c.signers 6048
  let sums ← each O (List.range 172) (column O c sw x' y')
  let _ ← each O sums fun s => seq (fun t =>
    seq (fun e => claim O (c.sum t.1 + spot s.1 e) (t.2.getD e [])) (List.range (height s.1))) s.2
  pure sw

def joinCircuit (c : Size) (core : Nat → M R (Child R β)) (fold : Lc R → List (Lc R) → List (Claim R) → M R α) :
    M R (List (Child R β) × Lc R × α) := do
  let kids ← each O [0, 1] core
  let x := (kids.map (·.stmt)).getD 0 []
  let y := (kids.map (·.stmt)).getD 1 []
  let sw ← joinRules O c (cut x) (cut y) x y
  let a ← fold (mine O 1) ((x.drop 2).take 7) (kids.flatMap (claims O))
  flush O
  pure (kids, sw, a)

def outerRules (c : Size) (x' : List (List (Lc R))) (ys' : List (List (List (Lc R)))) (x : List (Lc R))
    (ys : List (List (Lc R))) : M R Unit := do
  let _ ← each O (x :: ys) fun k => do
    middleLevel O (k.getD 1 [])
    below O (k.getD 1 []) (add O (mine O c.bound) (one O))
  copied O 2 c.lowerKey 7 x ys
  copied O 9 9 7 x ys
  sameSalt O (x :: ys)
  copied O c.message c.message 27 x ys
  let _ ← each O (List.range c.words) fun j => do
    let v ← union O (look x' (c.bitmap true + j) ::
      ys'.flatMap fun y => [look y (c.bitmap false + j), look y (c.bitmap true + j)]) (look x' (c.bitmap false + j))
    claim O (216 + j) v

def outerCircuit (c : Size) (k : Nat) (core : Nat → M R (Child R β)) (fold : Lc R → List (Lc R) → List (Claim R) → M R α) :
    M R (List (Child R β) × α) := do
  claim O 1 (const O 65535)
  let kids ← each O (List.range k) core
  let x := (kids.map (·.stmt)).headD []
  let ys := (kids.map (·.stmt)).tail
  outerRules O c (cut x) (ys.map cut) x ys
  let a ← fold (const O 65535) ((List.range 7).map (fun i => mine O (2 + i)) ++ (x.drop 2).take 7)
    (kids.flatMap (claims O))
  flush O
  pure (kids, a)

end Aggregate.Iop.Fidelity.Fast.Rules
