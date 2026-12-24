import Aggregate.Kernel.Proof.Checks
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast

def unitCol (id c : Nat) : Nat := Nat.add (Nat.add 1152921504606846976 (Nat.mul 64 id)) c

def andCol (s k : Nat) : Nat := Nat.add (Nat.add 2305843009213693952 (Nat.mul 4 s)) k

def stmt (i : Nat) : Nat := Nat.add 3458764513820540928 i

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

def addIn (v : Nat) (c : R) (a : Lc R) (rest : Lc R → Lc R) : Lc R → Lc R
  | [] => (v, c) :: a
  | (w, d) :: b => cond (Nat.ble w v) (cond (Nat.ble v w)
      (cond (O.isZero (Add.add c d)) (rest b) ((v, Add.add c d) :: rest b)) ((w, d) :: addIn v c a rest b))
      ((v, c) :: rest ((w, d) :: b))

def addS : Lc R → Lc R → Lc R
  | [] => fun b => b
  | (v, c) :: a => addIn O v c a (addS a)

noncomputable def add (x : Lc R) : Lc R → Lc R :=
  List.rec (fun b => b) (fun t a rest => Prod.rec (fun v c b => List.rec ((v, c) :: a) (fun z b ih =>
    Prod.rec (fun w d => Bool.rec ((v, c) :: rest ((w, d) :: b)) (Bool.rec ((w, d) :: ih)
      (Bool.rec ((v, Add.add c d) :: rest b) (rest b) (O.isZero (Add.add c d))) (Nat.ble v w)) (Nat.ble w v)) z) b) t) x

@[csimp] theorem add_eq : @add = @addS := by
  funext R _ O a
  induction a with
  | nil => rfl
  | cons t a ih =>
    obtain ⟨v, c⟩ := t
    funext b
    show List.rec _ (fun z b ih => Prod.rec (fun w d => Bool.rec ((v, c) :: add O a ((w, d) :: b)) (Bool.rec ((w, d) :: ih)
      (Bool.rec ((v, Add.add c d) :: add O a b) (add O a b) (O.isZero (Add.add c d))) (Nat.ble v w)) (Nat.ble w v)) z) b =
      addIn O v c a (addS O a) b
    rw [ih]
    induction b with
    | nil => rfl
    | cons z b ib =>
      obtain ⟨w, d⟩ := z
      rw [addIn, ← ib]
      dsimp only
      cases Nat.ble w v <;> cases Nat.ble v w <;> cases O.isZero (Add.add c d) <;> rfl

def scaleS (a : Lc R) (e : R) : Lc R :=
  match a with
  | [] => []
  | (v, c) :: r => cond (O.isZero (Mul.mul c e)) (scaleS r e) ((v, Mul.mul c e) :: scaleS r e)

noncomputable def scale (a : Lc R) (e : R) : Lc R :=
  List.rec [] (fun t _ ih => Prod.rec (fun v c => Bool.rec ((v, Mul.mul c e) :: ih) ih (O.isZero (Mul.mul c e))) t) a

@[csimp] theorem scale_eq : @scale = @scaleS := by
  funext R _ O a e
  induction a with
  | nil => rfl
  | cons t a ih =>
    obtain ⟨v, c⟩ := t
    rw [scaleS, ← ih]
    show (Bool.rec ((v, Mul.mul c e) :: scale O a e) (scale O a e) (O.isZero (Mul.mul c e)) : Lc R) = _
    cases O.isZero (Mul.mul c e) <;> rfl

def var (v : Nat) : Lc R := lit v fun k => [(k, O.ck 1)]

def kvS : Lc R → Bool
  | [] => true
  | (_, c) :: r => cond (O.isK c) (kvS r) false

noncomputable def kv (a : Lc R) : Bool :=
  List.rec true (fun t _ ih => Prod.rec (fun _ c => Bool.rec false ih (O.isK c)) t) a

@[csimp] theorem kv_eq : @kv = @kvS := by
  funext R O a
  induction a with
  | nil => rfl
  | cons t a ih =>
    obtain ⟨v, c⟩ := t
    rw [kvS, ← ih]
    show (Bool.rec false (kv O a) (O.isK c) : Bool) = _
    cases O.isK c <;> rfl

def joinAt (w : Nat → R) : List (Option (Lc R)) → Nat → Lc R → Lc R
  | [], _, s => s
  | none :: l, p, s => joinAt w l (Nat.succ p) s
  | some x :: l, p, s => joinAt w l (Nat.succ p) (add O s (scale O x (w p)))

def kvo : Option (Lc R) → Bool
  | none => true
  | some x => kv O x

def fits : List (Option (Lc R)) → Bool
  | [] => true
  | [a] => kvo O a
  | [a, b] => cond (kvo O a) (kvo O b) false
  | [a, b, c] => cond (kvo O a) (cond (kvo O b) (kvo O c) false) false
  | [a, b, c, d] => cond (kvo O a) (cond (kvo O b) (cond (kvo O c) (kvo O d) false) false) false
  | _ => false

def joinOne (x : Option (Lc R)) (e : R) (s : Lc R) : Lc R :=
  match x with
  | none => s
  | some x => add O s (scale O x e)

def putLin (ok : Bool) (a : Lc R) : M R Unit := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    cond ok (cond (Ck.lin nL a) (lit (Nat.succ nL) fun k => ((), st pe nP nG k w u n bad)) ((), dead)) ((), dead)

def lin4 (a b c d : Option (Lc R)) : M R Unit := fun s =>
  cond (cond a.isSome true (cond b.isSome true (cond c.isSome true d.isSome)))
    (putLin (cond (kvo O a) (cond (kvo O b) (cond (kvo O c) (kvo O d) false) false) false)
      (joinOne O d (O.y 3) (joinOne O c (O.y 2) (joinOne O b (O.y 1) (joinOne O a (O.y 0) [])))) s) ((), s)

def linAny (l : List (Option (Lc R))) : M R Unit := fun s =>
  cond (l.all Option.isNone) ((), s) (putLin (fits O l) (joinAt O O.y l 0 []) s)

def linRow : List (Option (Lc R)) → M R Unit
  | [a, b, c, d] => lin4 O a b c d
  | l => linAny O l

def flush : M R Unit := fun s =>
  match s with
  | ⟨_, _, _, [], _, _, nP, nG, nL, w, u, n, bad⟩ => ((), st [] nP nG nL w u n bad)
  | ⟨_, _, _, x :: pe, _, _, nP, nG, nL, w, u, n, bad⟩ => linRow O ((x :: pe).map some) (st [] nP nG nL w u n bad)

def zeroK (a : Lc R) : M R Unit := fun s =>
  match s with
  | ⟨_, _, _, [x, y, z], _, _, nP, nG, nL, w, u, n, bad⟩ =>
    linRow O [some x, some y, some z, some a] (st [] nP nG nL w u n bad)
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ => ((), st (pe ++ [a]) nP nG nL w u n bad)

def eqK (a b : Lc R) : M R Unit := zeroK O (add O a b)

def hintK : M R (Lc R) := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    lit (Nat.succ w) fun k => ([(w, O.ck 1)], st pe nP nG nL k u n bad)

def assertMul (a b c : Lc R) : M R Unit := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    cond (Ck.plain nP a b c) (lit (Nat.succ nP) fun k => ((), st pe k nG nL w u n bad)) ((), dead)

def group (ab : List (Lc R × Lc R)) (c : Lc R) : M R Unit := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    cond (Nat.ble ab.length 16 && Ck.grp nG ab c)
      (lit (Nat.succ nG) fun k => ((), st pe nP k nL w u n bad)) ((), dead)

def mulKK (a b : Lc R) : M R (Lc R) := do
  let c ← hintK O
  assertMul a b c
  pure c

def bitsAny (b : List (Lc R)) : M R Unit := fun s =>
  cond b.isEmpty ((), s) (cond (fits O (b.map some))
    (assertMul (joinAt O O.y (b.map some) 0 []) (joinAt O O.y (b.map some) 0 [])
      (joinAt O (fun p => O.y p * O.y p) (b.map some) 0 []) s) ((), dead))

def assertBits : List (Lc R) → M R Unit
  | [b] => cond (kv O b) (assertMul (scale O b (O.y 0)) (scale O b (O.y 0)) (scale O b (O.y 0 * O.y 0))) fun _ => ((), dead)
  | b => bitsAny O b

def andSlot : M R Nat := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    cond (Ck.and R n) (lit (Nat.succ n) fun k => (n, st pe nP nG nL w u k bad)) (n, dead)

def and (a b : Lc R) : M R (Lc R) := do
  let n ← andSlot
  eqK O (var O (andCol n 0)) a
  eqK O (var O (andCol n 1)) b
  pure (var O (andCol n 2))

def each {ι α : Type} (l : List ι) (f : ι → M R α) : M R (List α) := do
  let r ← seq (fun i => do flush O; f i) l
  flush O
  pure r

def openUnit : M R Nat := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ =>
    cond (Ck.unit R u) (lit (Nat.succ u) fun k => (u, st pe nP nG nL w k n bad)) (u, dead)

def absorbedFrom : List (Option (Lc R)) → Nat → List (Lc R)
  | [], _ => []
  | none :: m, c => [(c, O.ck 1)] :: lit (Nat.succ c) (absorbedFrom m)
  | some x :: m, c => x :: lit (Nat.succ c) (absorbedFrom m)

def absorbed (id : Nat) (m : List (Option (Lc R))) : List (Lc R) := lit (unitCol id 0) (absorbedFrom O m)

def lane (c : Nat) : Option (Option (Lc R)) → Option (Lc R)
  | none => some (var O c)
  | some none => none
  | some (some v) => some (add O (var O c) v)

def rateAny (c : Nat) (m : List (Option (Lc R))) : M R Unit :=
  lin4 O (lane O c m.head?) (lane O (Nat.add c 1) m.tail.head?) (lane O (Nat.add c 2) m.tail.tail.head?)
    (lane O (Nat.add c 3) m.tail.tail.tail.head?)

def plainOnes : Bool :=
  O.isK (O.ck 1) && !O.isZero (Mul.mul (O.ck 1) (O.y 0)) && !O.isZero (Mul.mul (O.ck 1) (O.y 1)) &&
    !O.isZero (Mul.mul (O.ck 1) (O.y 2)) && !O.isZero (Mul.mul (O.ck 1) (O.y 3))

def tail4 {α : Type} (m : List α) : List α := m.tail.tail.tail.tail

def andThen {α : Type} (p : M R Unit) (q : M R α) : M R α := fun s =>
  Prod.casesOn (motive := fun _ => α × Sh R) (p s) fun _ t => q t

def rate4 (c : Nat) (m : List (Option (Lc R))) (k : List (Option (Lc R)) → M R Unit) : M R Unit :=
  match m with
  | none :: none :: none :: none :: r => k r
  | [none, none] => andThen (cond (plainOnes O) (lit (Nat.add c 2) fun c2 => lit (Nat.add c 3) fun c3 =>
      putLin true [(c2, Mul.mul (O.ck 1) (O.y 2)), (c3, Mul.mul (O.ck 1) (O.y 3))]) (rateAny O c [none, none])) (k [])
  | m => andThen (rateAny O c m) (k (tail4 m))

def capAny (c : Nat) (x0 x1 x2 x3 : Lc R) : M R Unit :=
  lin4 O (some (add O (var O c) x0)) (some (add O (var O (Nat.add c 1)) x1))
    (some (add O (var O (Nat.add c 2)) x2)) (some (add O (var O (Nat.add c 3)) x3))

def firstVar : Lc R → Nat
  | [] => 4611686018427387904
  | (v, _) :: _ => v

def floor4 (x0 x1 x2 x3 : Lc R) : Nat :=
  min (min (min (firstVar x0) (firstVar x1)) (min (firstVar x2) (firstVar x3)))
    (min (firstVar (scale O x0 (O.y 0))) (min (firstVar (add O (scale O x0 (O.y 0)) (scale O x1 (O.y 1))))
      (firstVar (add O (add O (scale O x0 (O.y 0)) (scale O x1 (O.y 1))) (scale O x2 (O.y 2))))))

def capHigh (c : Nat) (x0 x1 x2 x3 : Lc R) : M R Unit :=
  lit (Nat.add c 1) fun c1 => lit (Nat.add c 2) fun c2 => lit (Nat.add c 3) fun c3 =>
    cond (Nat.ble (Nat.succ c3) (floor4 O x0 x1 x2 x3))
      (putLin (kv O x0 && kv O x1 && kv O x2 && kv O x3)
        ((c, Mul.mul (O.ck 1) (O.y 0)) :: (c1, Mul.mul (O.ck 1) (O.y 1)) :: (c2, Mul.mul (O.ck 1) (O.y 2)) ::
          (c3, Mul.mul (O.ck 1) (O.y 3)) ::
          add O (add O (add O (scale O x0 (O.y 0)) (scale O x1 (O.y 1))) (scale O x2 (O.y 2))) (scale O x3 (O.y 3))))
      (capAny O c x0 x1 x2 x3)

def fine4 (a b c d : R) : Bool :=
  O.isK a && O.isK b && O.isK c && O.isK d && !O.isZero (Mul.mul a (O.y 0)) && !O.isZero (Mul.mul b (O.y 1)) &&
    !O.isZero (Mul.mul c (O.y 2)) && !O.isZero (Mul.mul d (O.y 3))

def capLow (c v0 v1 v2 v3 : Nat) (e0 e1 e2 e3 : R) : M R Unit :=
  lit (Nat.add c 1) fun c1 => lit (Nat.add c 2) fun c2 => lit (Nat.add c 3) fun c3 =>
    putLin true [(v0, Mul.mul e0 (O.y 0)), (v1, Mul.mul e1 (O.y 1)), (v2, Mul.mul e2 (O.y 2)), (v3, Mul.mul e3 (O.y 3)),
      (c, Mul.mul (O.ck 1) (O.y 0)), (c1, Mul.mul (O.ck 1) (O.y 1)), (c2, Mul.mul (O.ck 1) (O.y 2)),
      (c3, Mul.mul (O.ck 1) (O.y 3))]

def capRow (c : Nat) (x0 x1 x2 x3 : Lc R) : M R Unit :=
  cond (plainOnes O) (match x0, x1, x2, x3 with
    | [(v0, e0)], [(v1, e1)], [(v2, e2)], [(v3, e3)] =>
      cond (Nat.ble (Nat.succ v3) c) (cond (Nat.ble (Nat.succ v0) v1) (cond (Nat.ble (Nat.succ v1) v2)
        (cond (Nat.ble (Nat.succ v2) v3) (cond (fine4 O e0 e1 e2 e3) (capLow O c v0 v1 v2 v3 e0 e1 e2 e3)
          (capAny O c x0 x1 x2 x3)) (capAny O c x0 x1 x2 x3)) (capAny O c x0 x1 x2 x3)) (capAny O c x0 x1 x2 x3))
        (capHigh O c x0 x1 x2 x3)
    | _, _, _, _ => capHigh O c x0 x1 x2 x3) (capAny O c x0 x1 x2 x3)

def unitRows (c : Nat) (m : List (Option (Lc R))) (x0 x1 x2 x3 x4 x5 x6 x7 : Lc R) : M R Unit :=
  andThen (lit (Nat.add c 16) fun d => capRow O d x0 x1 x2 x3) <|
  andThen (lit (Nat.add c 20) fun d => capRow O d x4 x5 x6 x7) <|
  rate4 O c m fun m => rate4 O (Nat.add c 4) m fun m => rate4 O (Nat.add c 8) m fun m =>
    rate4 O (Nat.add c 12) m fun _ s => ((), s)

def unitA (m : List (Option (Lc R))) (cap : Nat → Lc R) : M R Nat := fun s =>
  match openUnit s with
  | (id, t) => lit (unitCol id 0) fun c =>
    andThen (unitRows O c m (cap 0) (cap 1) (cap 2) (cap 3) (cap 4) (cap 5) (cap 6) (cap 7)) (fun s => (id, s)) t

def flushIf (b : Bool) : M R Unit := if b then flush O else pure ()

def calls (loop : Bool) : Nat → List (Option (Lc R)) → (Nat → Lc R) → M R (List (Lc R) × Nat)
  | 0, m, cap => do
    flushIf O loop
    let id ← unitA O m cap
    flushIf O loop
    pure (absorbed O id m, id)
  | n + 1, m, cap => do
    flush O
    let id ← unitA O (m.take 16) cap
    let r ← calls loop n (m.drop 16) fun l => var O (unitCol id (56 + l))
    pure (absorbed O id (m.take 16) ++ r.1, r.2)

def firstCap (salt : Nat → Lc R) (dom len : Nat) (l : Nat) : Lc R :=
  if l < 6 then salt l else if l = 6 then const O (dom * 2 ^ 16 + len * 2 ^ 40) else salt 6

def hashIn (salt : Nat → Lc R) (dom : Nat) (m : List (Option (Lc R))) :
    M R (List (Lc R) × (Nat → Lc R)) := do
  let n := (m.length - 1) / 16
  let r ← calls O (n != 0) n m (firstCap O salt dom m.length)
  pure (r.1, fun i => var O (unitCol r.2 (49 + i)))

def climb (salt : Nat → Lc R) : List (Lc R) → (Nat → Lc R) → M R (List (List (Lc R)) × (Nat → Lc R))
  | [], cur => pure ([], cur)
  | d :: ds, cur => do
    let h ← hashIn O salt 0x1e (List.replicate 14 none)
    let _ ← seq (fun i => group [(add O d (const O 1), h.1.getD i []), (d, h.1.getD (7 + i) [])] (cur i))
      (List.range 7)
    let r ← climb salt ds h.2
    pure (h.1 :: r.1, r.2)

def salt (l : Nat) : Lc R := var O (stmt (16 + l))

end Aggregate.Iop.Fidelity.Fast
