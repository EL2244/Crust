import Lean
/-!
Tests of the evaluator against Lean's kernel.  "agree n f xs" writes out xs and the values of f on them, has the kernel check the
equation, and states it once more as the axiom n._native.yes.ax_1, in the form that native_decide leaves.  The axiom n._native.no.ax_1
has two of the values exchanged and is false.  again.py controls runs both programs on this module.
-/
open Lean Elab Command Term Meta

unsafe def quoteImpl (t : Term) : TermElabM Expr := do
  let e ← elabTermEnsuringType (← `(toExpr $t)) (mkConst ``Expr)
  synthesizeSyntheticMVarsNoPostponing
  evalExpr Expr (mkConst ``Expr) (← instantiateMVars e)
@[implemented_by quoteImpl] opaque quoted (t : Term) : TermElabM Expr

elab "agree " n:ident f:term:max xs:term:max : command => liftTermElabM do
  let name := n.getId
  let define (s : String) (v : Expr) : TermElabM Expr := do
    addAndCompile <| .defnDecl { name := .str name s, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
    return mkConst (.str name s)
  let ys ← quoted (← `(List.map $f $xs))
  let some (α, y :: l) := ys.listLit? | throwError "no values"
  let some i := l.findIdx? (· != y) | throwError "all values are equal"
  let xs ← define "xs" (← quoted xs)
  let .app _ β ← inferType xs | throwError "not a list"
  let f ← elabTermEnsuringType f (← mkArrow β α); synthesizeSyntheticMVarsNoPostponing
  let f ← define "f" (← instantiateMVars f)
  for (kind, zs) in [("yes", ys), ("no", ← mkListLit α (l[i]! :: l.set i y))] do
    let type ← mkEq (← mkDecide (← mkEq (← mkAppM ``List.map #[f, xs]) (← define kind zs))) (mkConst ``true)
    if kind == "yes" && name.getRoot != `unchecked then addDecl <| .thmDecl { name := .str name "checked", levelParams := [], type, value := ← mkEqRefl (mkConst ``true) }
    addDecl <| .axiomDecl { name := name ++ `_native ++ .mkSimple kind ++ `ax_1, levelParams := [], type, isUnsafe := false }

set_option maxRecDepth 100000

def limbs : List Nat := [0, 1, 2^62 - 1, 2^62, 2^63 - 1, 2^63, 2^64 - 1, 0x9e3779b97f4a7c15, 0x123456789abcdef]
def number (seed len : Nat) : Nat := (List.range len).foldl (fun a i => a * 2^64 + limbs[(seed * 2654435761 + i * 40503) / 7 % limbs.length]!) 0
def nats : List Nat := [0, 1, 2, 3, 63, 64, 65, 2^31, 2^32 + 1] ++ limbs ++ [2^64, 2^64 + 1, 2^126, 2^127, 2^128 - 1, 2^128] ++ (List.range 24).map fun i => number i (2 + i % 5)
def ints : List Int := nats.flatMap fun n => [Int.ofNat n, -Int.ofNat n]
def pairs {α} (l : List α) (step := 1) : List (α × α) := (l.flatMap fun a => l.map (a, ·)).zipIdx.filterMap fun (x, i) => if i % step = 0 then some x else none
def shifts : List (Nat × Nat) := nats.flatMap fun a => [0, 1, 2, 61, 62, 63, 64, 65, 127, 128, 200].map (a, ·)

agree add (fun (a, b) => a + b) (pairs nats)
agree sub (fun (a, b) => a - b) (pairs nats)
agree mul (fun (a, b) => a * b) (pairs nats)
agree div (fun (a, b) => a / b) (pairs nats)
agree mod (fun (a, b) => a % b) (pairs nats)
agree divmul (fun (a, b) => (a * b + (b - 1)) / b + (a * a * b - 1) % (b + a)) (pairs nats)
agree gcd (fun (a, b) => Nat.gcd (a * 6) (b * 10)) (pairs nats 3)
agree order (fun (a, b) => [(a.beq b).toNat, (a.ble b).toNat, (decide (a < b)).toNat, if a = b then 0 else if a ≤ b then 1 else 2, if a < b then 1 else 0]) (pairs nats)
agree bits (fun (a, b) => [a &&& b, a ||| b, a ^^^ b]) (pairs nats)
agree shift (fun (a, k) => [a <<< k, a >>> k, a % 2^k, a / 2^k, a * 2^k]) shifts
agree fixed (fun (a : Nat) => [a % 2^64, a % 2^61, a % 2^62, a % 2^63, a % 2^130, a / 2^64, a / 2, a * 2^63, a * 8, a % 1, a + 0, a - 0, a + 1, a.succ, a.pred]) nats
agree pow (fun (a, k) => [a ^ (k % 9), 2 ^ k, k ^ 3]) shifts
agree log Nat.log2 nats
agree iadd (fun (a, b) => [a + b, a - b, -a]) (pairs ints 5)
agree imul (fun (a, b) => a * b) (pairs ints 5)
agree idiv (fun (a, b) => [a / b, a % b]) (pairs ints 3)
agree iother (fun (a, b) => [a.tdiv b, a.tmod b, a.fdiv b, a.fmod b, a.natAbs, a.toNat, a.sign, a >>> 3]) (pairs ints 11)
agree iorder (fun (a, b) => [(decide (a = b)).toNat, (decide (a ≤ b)).toNat, (decide (a < b)).toNat, if a < b then 1 else 0, if a ≤ b then 1 else 0, match a with | .ofNat n => n | .negSucc n => n + 7]) (pairs ints 5)
agree words (fun (a, b) => let x := BitVec.ofNat 64 a; let y := BitVec.ofNat 64 b
  [(x + y).toNat, (x - y).toNat, (x * y).toNat, (x.sshiftRight 5).toNat, (x.rotateLeft 9).toNat, (x.slt y).toNat, (UInt64.ofNat a * UInt64.ofNat b >>> 7).toNat]) (pairs nats 7)

agree modular (fun (a, b) => [(a + b) % 2^64, (a * b) % 2^64, (2^64 - b + a) % 2^64, (a + b) % 2^7, (a * b) % 2^62, (2^63 - b + a) % 2^63, (2^1 - b + a) % 2^1, (a + b) % 1]) (pairs nats 5)

def floats : List Nat := [0, 1, 2^52 - 1, 2^52, 0x3ff0000000000000, 0x3ff0000000000001, 0x3fe0000000000000, 0x4008000000000000, 0x41d0000000000000, 0x43e0000000000000,
  0x43efffffffffffff, 0x43f0000000000000, 0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000, 0x3fb999999999999a, 0x400921fb54442d18].flatMap fun n => [n, n + 2^63]
agree float (fun (a, b) => let x := Float.ofBits (.ofNat a); let y := Float.ofBits (.ofNat b)
  [x + y, x - y, x * y, x / y, x.abs, -x, (UInt64.ofNat a).toFloat, (UInt64.ofNat a).toInt64.toFloat].map (fun (z : Float) => z.toBits.toNat) ++ [x.toUInt64.toNat, (decide (x < y)).toNat, (decide (x ≤ y)).toNat]) (pairs floats 3)

-- two opaque functions, which the kernel cannot run: the values are those of Lean's run time
agree unchecked (fun (a, k) => [(Float.ofBits (.ofNat a)).round.toBits.toNat, ((Float.ofBits (.ofNat a)).scaleB k).toBits.toNat])
  ((floats ++ [0x3fe0000000000000, 0xbfd3333333333333, 0x4004000000000000, 0xc004000000000000]).flatMap fun a => [(a, (0 : Int)), (a, 1), (a, -60), (a, -1080), (a, 1030), (a, -3000)])

/-- Old and new versions of arrays, read in turns. -/
def versions (n : Nat) : List (List Nat) :=
  let a := Array.mk (List.range n)
  let b := a.setIfInBounds 3 100
  let c := (b.push 7).push 8
  let d := c.pop.pop.pop.push 9
  let e := (List.range 12).foldl (fun (x : Array Nat) i => x.modify i (· + 1000)) d
  let f := (a.setIfInBounds 0 5).swapIfInBounds 1 2
  [[a.size, b.size, c.size, d.size, a.getD 3 0, b.getD 3 0, c[n]!, d.getD (n - 1) 0, b.getD (n - 1) 0, e.getD 3 0, d.getD 3 0, a.getD (n + 5) 0], e.toList, d.toList, c.toList, f.toList, b.toList, a.toList,
   (Array.replicate n a.size).toList, (a ++ e).toList, (a.extract 1 4).toList, a.reverse.toList, (a.map (· * 2)).toList]
agree arrays versions [0, 1, 2, 4, 8, 9, 10, 20, 33]

def texts : List String := ["", "a", "abc", "é", "a€b", "𝔸x€é", "x𝔸", "vmov (%rax)"]
def places : List (String × Nat × Nat) := texts.flatMap fun s => (List.range 12).flatMap fun i => [0, 2, 5, 7, 30].map fun j => (s, i, i + j - 1)
agree chars (fun (s, i, _) => [(String.Pos.Raw.get s ⟨i⟩).toNat, (String.Pos.Raw.next s ⟨i⟩).byteIdx, (String.Pos.Raw.atEnd s ⟨i⟩).toNat]) places
agree cuts (fun (s, i, j) => (String.Pos.Raw.extract s ⟨i⟩ ⟨j⟩).toList) places
agree strings (fun (s, t) => [(decide (s = t)).toNat, (decide (s < t)).toNat, (s.push 'ß').utf8ByteSize, s.length, (String.ofList t.toList == t).toNat] ++ (s ++ t).toList.map Char.toNat) (pairs texts)

-- hash tables, over two more opaque functions: what they hold does not depend on the values of the hash
agree unchecked.tables (fun (s, i, j) => let m := places.foldl (fun (m : Std.HashMap (String × Nat) Nat) (t, k, l) => m.insert (t, k) (l + t.length)) {}
  [m.size, m.getD (s, i + j) 99, (m.erase (s, i)).size, (m.contains (s ++ s, j)).toNat]) places

inductive Tree | leaf | node (l : List Tree) (v : Nat)
mutual
def Tree.sum : Tree → Nat | .leaf => 0 | .node l v => v + sums l
def sums : List Tree → Nat | [] => 0 | t :: l => t.sum + 2 * sums l
end
def grow : Nat → Tree | 0 => .leaf | n + 1 => .node [grow n, .node [] n, grow n] n
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
def shared : List Nat → List Nat | [] => [1] | x :: l => (x + (shared l).length) :: shared l
def ack : Nat → Nat → Nat := Nat.rec (· + 1) fun _ ih => Nat.rec (ih 1) fun _ r => ih r
def halve (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halve (n / 2)
def count (n : Nat) : StateT Nat (ExceptT String Id) Nat := do
  let mut s := 0
  for i in List.range n do
    modify (· + i)
    if (← get) > 40 then throw "large"
    s := s + 2 * i
  return s
def parity : Quot (fun a b : Nat => a % 2 = b % 2) → Nat := Quot.lift (· % 2) fun _ _ h => h
def cast' (n : Nat) (h : n + 0 = n) (x : Fin (n + 0)) : Fin n := h ▸ x
agree recursion (fun n => [(grow n).sum, fib (2 * n), (shared (List.range (5 * n))).sum, ack (n % 3) n, halve (n * 1000), parity (Quot.mk _ n), (cast' (n + 1) rfl ⟨n, by omega⟩).val,
  match (count (2 * n)).run 0 with | .ok (a, s) => a + 1000 * s | .error e => e.length, (decide (∀ i : Fin n, i.val * i.val < 20)).toNat]) (List.range 8)

abbrev F := Nat → Nat
def several (n : Nat) : List (F → F → F → Nat) := (List.range n).map fun i f g g' => f i + g i + (if i > 100 then g' i else 0)
def branches (ks : List (F → F → F → Nat)) (a b c : Nat) : Ordering → Nat :=
  let h := fun x => x + a + b + c + [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].length
  fun | .lt => h (h 1) + h 2
      | .eq => match ks with
        | [] => 0
        | k :: _ => let g := fun x => x + a * b * c + [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].length; k h g g
      | .gt => 0
def Motive : Nat → Type | 0 => List Nat | _ + 1 => PProd Nat Nat
def step (k : Nat) (ih : Motive k) : Nat :=
  Nat.casesOn (motive := fun k => Motive k → Nat) k (fun l => List.casesOn (motive := fun _ => Nat) l 100 fun a _ => a) (fun _ p => p.1 + 1) ih
def dependent (l : List Nat) (n : Nat) : Nat := (Nat.rec (motive := Motive) l (fun k ih => ⟨step k ih, step k ih + 1⟩) (n + 1)).1
def twice (e : Ordering) : Nat := match e.ctorIdx with | 0 => 10 | n + 1 => n + match e with | .lt => 100 | .eq => 200 | .gt => 300
def halves : List Nat → List (Nat × Nat) × List Nat | a :: b :: l => ((a, b) :: (halves l).1, (halves l).2) | l => ([], l)
agree found (fun n => [(halves (List.range (20 * n + 1))).1.length, match (n == 3).toNat with | 0 => 10 | k + 1 => k + 20, twice (compare n 3), branches (several 3) n 3 3 (compare n 3), dependent [7] n]) (List.range 6)
