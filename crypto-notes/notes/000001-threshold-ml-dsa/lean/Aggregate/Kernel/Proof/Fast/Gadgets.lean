import Aggregate.Circuit.Statement.Fidelity.Gadgets
import Aggregate.Kernel.Proof.Fast.Recorder
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (lb : R → Nat → R)

def one : Lc R := const O 1

def compl (a : Lc R) : Lc R := add O a (one O)

def eq1 (a b : Lc R) : Lc R := add O (add O a b) (one O)

def pairUp : List (Lc R) → List (Lc R)
  | a :: b :: l => add O a b :: pairUp l
  | l => l

def sumFuel : Nat → List (Lc R) → Lc R
  | _, [] => []
  | _, [a] => a
  | 0, l => l.foldl (add O) []
  | n + 1, l => sumFuel n (pairUp O l)

def sum (xs : List (Lc R)) : Lc R := sumFuel O xs.length xs

def lincombK (xs : List (Lc R)) (ks : List Nat) : Lc R :=
  sum O (List.zipWith (fun x k => scale O x (O.ck k)) xs ks)

def need (ok : Bool) : M R Unit := fun s => cond ok ((), s) ((), dead)

def needK (l : List (Lc R)) : M R Unit := need (l.all (kv O))

def joinAny (w : List (Lc R)) : M R (Lc R) := do
  need (fits O (w.map some))
  pure (joinAt O O.y (w.map some) 0 [])

def join3Any (a b c : Lc R) : M R (Lc R) := fun s =>
  (add O (add O (scale O a (O.y 0)) (scale O b (O.y 1))) (scale O c (O.y 2)),
    cond (kv O a) (cond (kv O b) (cond (kv O c) s dead) dead) dead)

def join4Any (a b c d : Lc R) : M R (Lc R) := fun s =>
  (add O (add O (add O (scale O a (O.y 0)) (scale O b (O.y 1))) (scale O c (O.y 2))) (scale O d (O.y 3)),
    cond (kv O a) (cond (kv O b) (cond (kv O c) (cond (kv O d) s dead) dead) dead) dead)

def join3 (a b c : Lc R) : M R (Lc R) :=
  match a, b, c with
  | [(v0, e0)], [(v1, e1)], [(v2, e2)] =>
    cond (Nat.ble (Nat.succ v0) v1) (cond (Nat.ble (Nat.succ v1) v2) (cond (fine4 O e0 e1 e2 e2)
      (fun s => ([(v0, Mul.mul e0 (O.y 0)), (v1, Mul.mul e1 (O.y 1)), (v2, Mul.mul e2 (O.y 2))], s))
      (join3Any O a b c)) (join3Any O a b c)) (join3Any O a b c)
  | _, _, _ => join3Any O a b c

def join4 (a b c d : Lc R) : M R (Lc R) :=
  match a, b, c, d with
  | [(v0, e0)], [(v1, e1)], [(v2, e2)], [(v3, e3)] =>
    cond (Nat.ble (Nat.succ v0) v1) (cond (Nat.ble (Nat.succ v1) v2) (cond (Nat.ble (Nat.succ v2) v3)
      (cond (fine4 O e0 e1 e2 e3) (fun s => ([(v0, Mul.mul e0 (O.y 0)), (v1, Mul.mul e1 (O.y 1)),
        (v2, Mul.mul e2 (O.y 2)), (v3, Mul.mul e3 (O.y 3))], s))
      (join4Any O a b c d)) (join4Any O a b c d)) (join4Any O a b c d)) (join4Any O a b c d)
  | _, _, _, _ => join4Any O a b c d

def join : List (Lc R) → M R (Lc R)
  | [a, b, c] => join3 O a b c
  | [a, b, c, d] => join4 O a b c d
  | w => joinAny O w

def combK (xs : List (Lc R)) (ks : List Nat) : M R (Lc R) := do
  needK O xs
  pure (lincombK O xs ks)

def eachFold {ι α : Type} (l : List ι) (a : α) (f : α → ι → M R α) : M R α := do
  let r ← turns (fun a i => do flush O; f a i) l a
  flush O
  pure r

def scope {α : Type} (p : M R α) : M R α := do
  flush O
  let r ← p
  flush O
  pure r

def hintE : M R (Lc R) := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    lit (Nat.add w 1) fun a => lit (Nat.add w 2) fun b => lit (Nat.add w 3) fun c =>
      lit (Nat.add w 4) fun k => ([(w, O.y 0), (a, O.y 1), (b, O.y 2), (c, O.y 3)], st pe nP nG nL k u n bad)

def assertZero (a : Lc R) : M R Unit := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    cond (Ck.lin nL a) (lit (Nat.succ nL) fun k => ((), st pe nP nG k w u n bad)) ((), dead)

def assertEq (a b : Lc R) : M R Unit := assertZero (add O a b)

def assertMulKE (a b c : Lc R) : M R Unit := do
  needK O [a]
  assertMul a b c

def mul (a b : Lc R) : M R (Lc R) := do
  let c ← hintE O
  assertMul a b c
  pure c

def sq (a : Lc R) : M R (Lc R) := mul O a a

def mulAdd (a b d : Lc R) : M R (Lc R) := do
  let w ← hintE O
  assertMul a b (add O w d)
  pure w

def chainFrom (c : Lc R) : Nat → List (Lc R × Lc R) → Lc R → M R Unit
  | 0, ab, prev => group ab (add O c prev)
  | f + 1, ab, prev => if ab.length ≤ 16 then group ab (add O c prev) else do
    let p ← hintE O
    group (ab.take 16) (add O p prev)
    chainFrom c f (ab.drop 16) p

def assertDot (a b : List (Lc R)) (c : Lc R) : M R Unit := do
  need (a.length == b.length)
  chainFrom O c a.length (a.zip b) []

def assertGroup (a b : List (Lc R)) (c : Lc R) : M R Unit := do
  need (a.length ≤ 16)
  assertDot O a b c

def dot (a b : List (Lc R)) : M R (Lc R) := do
  let c ← hintE O
  assertDot O a b c
  pure c

def fix (a : Lc R) : M R (Lc R) := do
  let w ← hintE O
  assertEq O w a
  pure w

def split (a : Lc R) : M R (List (Lc R)) := do
  let w ← fix O a
  pure (limbsOf O lb w)

def inv (a : Lc R) : M R (Lc R) := do
  let i ← hintE O
  assertMul a i (one O)
  pure i

def sqrtHint (v : Lc R) : M R (Lc R) := do
  let r ← hintE O
  assertMul r r v
  pure r

def allBits (b : List (Lc R)) : M R Unit := do
  let _ ← seq (assertBits O) (chunks 4 b.length b)

def bits (a : Lc R) : M R (List (Lc R)) := do
  let out ← seq (fun _ => hintK O) (List.range 64)
  let s ← combK O out ((List.range 64).map (2 ^ ·))
  allBits O out
  zeroK O (add O a s)
  pure out

def prod : List (Lc R) → M R (Lc R)
  | [] => pure (one O)
  | f :: r => turns (mul O) r f

def eqEval (a b : List (Lc R)) : M R (Lc R) := do
  need (a.length == b.length)
  prod O (List.zipWith (eq1 O) a b)

def lerp (a b r : Lc R) : M R (Lc R) := do
  let p ← mul O r (add O a b)
  pure (add O a p)

def nextClaim (t c0 c2 r : Lc R) : M R (Lc R) := do
  let x ← mul O r c2
  mulAdd O r (add O (add O x c2) t) c0

def halves (m : Lc R → Lc R → M R (Lc R)) (cut : Nat → Nat) : Nat → List (Lc R) → M R (List (Lc R))
  | _, [] => pure [one O]
  | _, [x] => pure [add O x (one O), x]
  | _, [x, z] => do
    let p ← m x z
    pure [sum O [one O, x, z, p], add O x p, add O z p, p]
  | 0, _ => do need false; pure []
  | f + 1, r => do
    let k := cut r.length
    let lo ← halves m cut f (r.take k)
    let hi ← halves m cut f (r.drop k)
    each O (List.range (2 ^ r.length)) fun i => m (lo.getD (i % 2 ^ k) []) (hi.getD (i / 2 ^ k) [])

def eqWires (r : List (Lc R)) : M R (List (Lc R)) :=
  halves O (mul O) (fun n => if n ≤ 4 then 2 else 4) r.length r

def onehot (b : List (Lc R)) : M R (List (Lc R)) := halves O (mulKK O) (· / 2) b.length b

def grow (t : List (Lc R)) (x : Lc R) : M R (List (Lc R)) := do
  let hi ← seq (fun a => mul O a x) t
  pure (List.zipWith (add O) t hi ++ hi)

def eqTabScaled : Option (Lc R) → List (Lc R) → M R (List (Lc R))
  | some s, r => turns (grow O) r [s]
  | none, [] => pure [one O]
  | none, x :: r => turns (grow O) r [add O (one O) x, x]

def eqTab (r : List (Lc R)) : M R (List (Lc R)) := eqTabScaled O none r

def eqFirst (r : List (Lc R)) (len : Nat) : M R (List (Lc R)) := do
  need (len ≤ 2 ^ r.length)
  if r.length ≤ 2 then do
    let t ← eqTab O r
    pure (t.take len)
  else do
    let h := r.length / 2
    let a ← eqTab O (r.take h)
    let b ← eqTab O (r.drop h)
    each O (List.range len) fun i => mul O (a.getD (i % 2 ^ h) []) (b.getD (i / 2 ^ h) [])

def eqAt (p : List (Lc R)) (x : Nat) : M R (Lc R) :=
  prod O (p.zipIdx.map fun r => if x.testBit r.2 then r.1 else compl O r.1)

def eqTabs (p : List (Lc R)) : M R (List (List (Lc R))) := seq (eqWires O) (chunks 4 p.length p)

def tensor : List (Lc R × Lc R) → M R (List (Lc R))
  | [] => do need false; pure []
  | f :: r => turns (fun t g => each O (List.range (2 * t.length)) fun i =>
      mul O (t.getD (i % t.length) []) (if i < t.length then g.1 else g.2)) r [f.1, f.2]

def fold16 (v : List (Lc R)) (tabs : List (List (Lc R))) : M R (Lc R) := do
  let w ← turns (fun v t => each O (chunks t.length (Kernel.len v) v) fun x => dot O (t.take x.length) x) tabs v
  need (w.length == 1)
  pure (w.getD 0 [])

def monomials (m : List (Lc R)) (b : Lc R) : M R (List (Lc R)) := do
  let x ← seq (fun a => mulKK O a b) m.tail
  pure (m ++ b :: x)

def selectors (b : List (Lc R)) : M R (List (Lc R)) :=
  if 3 < b.length then onehot O b else do
    let m ← turns (monomials O) b [one O]
    pure m.tail

def corners (v : Nat → Lc R) : Nat → Nat → Lc R
  | 0, s => v s
  | k + 1, s => if s.testBit k then add O (corners v k s) (corners v k (s ^^^ 2 ^ k)) else corners v k s

def joinOf (o : Nat) : List (Lc R) → M R (Lc R)
  | a :: b :: c :: d :: e :: f :: g :: r => cond (Nat.beq o 0) (join4 O a b c d) (cond (Nat.beq o 4) (join3 O e f g)
      (join O ((((a :: b :: c :: d :: e :: f :: g :: r).take 7).drop o).take 4)))
  | w => join O (((w.take 7).drop o).take 4)

def selectedAny (e : Nat) (sel : List (Lc R)) (ent : List (List (Lc R))) (cur : List (Lc R))
    (o : Nat) : M R Unit := do
  let v ← seq (joinOf O o) ent
  let x ← joinOf O o cur
  if 3 < e then assertDot O sel v x else
    let w := corners O (fun s => v.getD s []) e
    if e = 1 then assertMulKE O (sel.getD 0 []) (w 1) (add O x (w 0))
    else assertGroup O sel ((List.range (2 ^ e - 1)).map fun s => w (s + 1)) (add O x (w 0))

def selectedTwo (b : Lc R) (l r cur : List (Lc R)) (o : Nat) : M R Unit := fun s =>
  match joinOf O o l s with
  | (v0, s) => match joinOf O o r s with
    | (v1, s) => match joinOf O o cur s with
      | (x, s) => assertMul b (add O v1 v0) (add O x v0) (cond (kv O b) s dead)

def selectedAt (e : Nat) (sel : List (Lc R)) (ent : List (List (Lc R))) (cur : List (Lc R))
    (o : Nat) : M R Unit :=
  match e, sel, ent with
  | 1, [b], [l, r] => selectedTwo O b l r cur o
  | e, sel, ent => selectedAny O e sel ent cur o

def selected (e : Nat) (sel : List (Lc R)) (ent : List (List (Lc R))) (cur : List (Lc R)) :
    M R Unit := do
  if e = 0 then
    let _ ← seq (fun i => eqK O (cur.getD i []) ((ent.getD 0 []).getD i [])) (List.range 7)
  else
    let _ ← seq (selectedAt O e sel ent cur) [0, 4]

def twoBits (a b : Lc R) : M R (Lc R) := do
  let p ← hintK O
  assertMul (add O a (scale O b (O.y 1))) (add O a (scale O b (O.y 2)))
    (add O (add O a (scale O p (O.y 1 + O.y 2))) (scale O b (O.y 1 * O.y 2)))
  pure p

def newSel (e : Nat) (b : List (Lc R)) : M R (List (Lc R)) :=
  if e = 2 then do
    let p ← twoBits O (b.getD 0 []) (b.getD 1 [])
    pure [b.getD 0 [], b.getD 1 [], p]
  else do
    allBits O b
    selectors O b

def selectAny (e : Nat) (ent : List (List (Lc R))) (cur : List (Lc R)) :
    M R (List (Lc R) × List (Lc R)) := do
  need (ent.length == 2 ^ e)
  let b ← seq (fun _ => hintK O) (List.range e)
  let sel ← newSel O e b
  selected O e sel ent cur
  pure (b, sel)

def selectOne (l r cur : List (Lc R)) : M R (List (Lc R) × List (Lc R)) := fun s =>
  match hintK O s with
  | (b, s) => andThen (assertBits O [b]) (andThen (selectedTwo O b l r cur 0) (andThen (selectedTwo O b l r cur 4)
      fun s => (([b], [b]), s))) s

def selectNew (e : Nat) (ent : List (List (Lc R))) (cur : List (Lc R)) :
    M R (List (Lc R) × List (Lc R)) :=
  match e, ent with
  | 1, [l, r] => selectOne O l r cur
  | e, ent => selectAny O e ent cur

def correlate (a s : List (Lc R)) : M R (List (Lc R)) := do
  let t ← eachFold O [5, 4, 3, 2, 1, 0] s fun prev k => each O (List.range 64) fun e =>
    mulAdd O (a.getD k []) (add O (prev.getD e []) (prev.getD ((e + 2 ^ k) % 64) [])) (prev.getD e [])
  pure ((List.range 64).map fun d => t.getD ((64 - d) % 64) [])

def hornerStep (g s : Lc R) : Hx R → M R (Lc R)
  | .lin v => mulAdd O g s v
  | .prod a b => do
    let o ← hintE O
    assertGroup O [g, a] [s, b] o
    pure o

def hornerTop : Hx R → M R (Lc R)
  | .lin v => pure v
  | .prod a b => mul O a b

def horner (step : Nat) (ch : List (Lc R)) (x : Nat → Hx R) : M R (Lc R) := do
  let top ← hornerTop O (x 63)
  eachFold O (List.range 63).reverse top fun acc i => do
    let s ← sq O acc
    hornerStep O (ch.getD (i / step) []) s (x i)

def rsTarget (step : Nat) (tab : Nat → List Nat) (ch s : List (Lc R)) : M R (Lc R) := do
  let u ← each O (List.range 64) fun i => fix O (lincombK O s (tab i))
  horner O step ch fun i => .lin (u.getD i [])

end Aggregate.Iop.Fidelity.Fast
