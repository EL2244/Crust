import Selection.Spec.HiddenToy
import Selection.Spec.Seeds.Ideal
/-! # Tests of the games on trees -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat}

def constant : Keyed O lam s m := fun _ _ _ => pure (.replicate m 0)
def keyItself : Keyed O lam s 1 := fun k _ _ => pure #v[k]
def saltItself : Keyed O lam lam 1 := fun _ salt _ => pure #v[salt]
def keyTwice : Keyed O lam s 2 := fun k _ _ => pure #v[k, k]

/-- Name one challenge and test the answer. -/
def testing {Q A : Type} (q : Q) (test : A → Prog O Bool) : Adv O Q A :=
  .pure ([q], fun | [a] => test a | _ => pure false)

/-- A constant function and the salt are not pseudorandom. The key is, for any lists. -/
def PrfPinned : Prop := ∀ O f lam s m,
  advPrf f (constant : Keyed O lam s m) (testing [0] fun a => pure (a.2 == [.replicate m 0])) = 1 - 1 / 2 ^ (lam * m) ∧
  advPrf f (saltItself : Keyed O lam lam 1) (testing [0] fun a => pure (a.2 == [#v[a.1]])) = 1 - 1 / 2 ^ lam ∧
  ∀ B, advPrf f (keyItself : Keyed O lam s 1) B = 0

/-- The tree shows a fault of `T` at depth 0 or 1, and a fault of `Λ`. With uniform strings it shows nothing. -/
def TreePinned : Prop := ∀ O f lam s m (T : Keyed O lam s 2) (Λ : Keyed O lam s m),
  let one := Paths.node 1 (.opened 2) (.opened 3)
  let two := Paths.node 1 (.node 2 (.opened 4) (.opened 5)) (.opened 3)
  (testing one fun a => pure (a.2.z == [(2, 0), (3, 0)])).adv f (treeReal constant Λ) treeIdeal = 1 - 1 / 2 ^ (lam * 2) ∧
  (testing two fun a => pure (a.2.z.lookup 4 == a.2.z.lookup 3)).adv f (treeReal keyTwice Λ) treeIdeal = 1 - 1 / 2 ^ lam ∧
  (testing (.node 1 (.leaf 2) (.opened 3)) fun a => pure (a.2.outs == [(2, .replicate m 0)])).adv f
    (treeReal (m := m) T constant) treeIdeal = 1 - 1 / 2 ^ (lam * m) ∧
  ∀ (B : TreeAdv O lam s m) q D, B.Names q (·.depth ≤ D) → B.adv f (treeReal .uniform .uniform) treeIdeal = 0

/-- One call in each stage, and `q` challenges that depend on a coin. -/
def twoCalls (n q : Nat) : PrfAdv (HiddenToy.O n) n n 1 :=
  .query (.enc 0 0) fun _ => .unif 1 fun i =>
    .pure (.replicate q (.replicate i 0), fun _ => do pure ((← HiddenToy.enc 0 0) == 0))

def BudgetsPinned : Prop := ∀ n q, let B := twoCalls n (q + 1)
  B.Names (q + 1) (·.length ≤ 1) ∧ ¬B.Names q (·.length ≤ 1) ∧ ¬B.Names (q + 1) (·.length ≤ 0) ∧
  B.Calls (fun _ => true) PrfFits 2 ∧ ¬B.Calls (fun _ => true) PrfFits 1

/-- The answers of all worlds have the format for which calls are counted. -/
def FormatsPinned : Prop := ∀ O lam s m (T : Keyed O lam s 2) (Λ : Keyed O lam s m),
  (∀ t, Always (TreeFits t) (treeReal T Λ t) ∧ Always (TreeFits t) (treeIdeal (O := O) (lam := lam) (s := s) (m := m) t)) ∧
  ∀ nodes, Always (PrfFits nodes) (prfWorld Λ nodes)

/-- The suppositions of `PrfIdeal` hold if each key encrypts the salt, and one call that guesses the key has about the
advantage `2 ^ -n`. -/
def GuessingOneKey : Prop := ∀ n,
  let F : Keyed (HiddenToy.O n) n n 1 := fun k salt _ => do pure #v[← HiddenToy.enc k salt]
  let lab : Labels n n 1 := fun salt _ => #v[salt]
  let B : PrfAdv (HiddenToy.O n) n n 1 := testing [0] fun a => do pure (a.2 == [#v[← HiddenToy.enc 0 a.1]])
  let C := HiddenToy.cipher n
  Encrypts C F lab ∧ Spread lab n ∧
  B.Names 1 (fun nodes => nodes.length ≤ 1 ∧ ∀ salt, Apart (labelsOf lab salt nodes) 1) ∧
  meanCalls C (B.play (prfWorld .uniform)) = 1 ∧
  icm (fun E => advPrf (C.fns E) F B) = (1 - 1 / 2 ^ n) / 2 ^ n

def WithinMeans : Prop := ∀ x b : Rat, Within x b ↔ -b ≤ x ∧ x ≤ b

/-- Decryption counts. A repeated call counts once, and so does an encryption with its decryption. -/
def DistinctCalls : Prop := ∀ n, 0 < n →
  let dec (k y : BitVec n) : Prog (HiddenToy.O n) (BitVec n) := ask (S := HiddenToy.O n) (.dec k y)
  let calls (p : Prog (HiddenToy.O n) (BitVec n)) := meanCalls (HiddenToy.cipher n) p
  calls (dec 0 0) = 1 ∧ calls (do let _ ← HiddenToy.enc 0 0; HiddenToy.enc 0 0) = 1 ∧
  calls (do dec 0 (← HiddenToy.enc 0 1)) = 1 ∧ calls (do let _ ← HiddenToy.enc 0 0; HiddenToy.enc 0 1) = 2 ∧
  calls (do let _ ← HiddenToy.enc 0 0; HiddenToy.enc 1 0) = 2

/-- The suppositions of `TreeIdeal` hold for a small tree. Siblings are never equal, and a guess of the key of a leaf
succeeds as in `GuessingOneKey`. -/
def GuessingInTree : Prop := ∀ n, 0 < n →
  let T : Keyed (HiddenToy.O n) n n 2 := fun k salt _ => do pure #v[← HiddenToy.enc k salt, ← HiddenToy.enc k (salt ^^^ 1)]
  let Λ : Keyed (HiddenToy.O n) n n 1 := fun k salt _ => do pure #v[← HiddenToy.enc k salt]
  let labT : Labels n n 2 := fun salt _ => #v[salt, salt ^^^ 1]
  let labΛ : Labels n n 1 := fun salt _ => #v[salt]
  let siblings : TreeAdv (HiddenToy.O n) n n 1 :=
    testing (.node 1 (.opened 2) (.opened 3)) fun a => pure (a.2.z.lookup 2 == a.2.z.lookup 3)
  let guess : TreeAdv (HiddenToy.O n) n n 1 :=
    testing (.leaf 1) fun a => do pure (a.2.outs == [(1, #v[← HiddenToy.enc 0 a.1])])
  let ok (t : Paths) := t.inner.length ≤ 1 * 1 ∧ t.leaves.length ≤ 1 ∧
    ∀ salt, Apart (labelsOf labT salt t.inner ++ labelsOf labΛ salt t.leaves) 1
  let C := HiddenToy.cipher n
  Encrypts C T labT ∧ Encrypts C Λ labΛ ∧ Spread labT n ∧ Spread labΛ n ∧ siblings.Names 1 ok ∧ guess.Names 1 ok ∧
  idealAdv C siblings (treeReal T Λ) treeIdeal = -(1 / 2 ^ n) ∧
  idealAdv C guess (treeReal T Λ) treeIdeal = (1 - 1 / 2 ^ n) / 2 ^ n

/-- Nodes are expanded under their own names. -/
def NamesAreRead : Prop := ∀ O f n,
  let F : Keyed O n n 1 := fun k _ v => pure #v[if v = 0 then k else 0]
  let T : Keyed O n n 2 := fun k _ v => pure #v[if v = 0 then k else 0, k]
  advPrf f F (testing [1] fun a => pure (a.2 == [#v[0]])) = 1 - 1 / 2 ^ n ∧
  (testing (.node 1 (.opened 2) (.opened 3)) fun a => pure (a.2.z.lookup 2 == some 0)).adv f
    (treeReal T F) treeIdeal = 1 - 1 / 2 ^ n

end Selection.Seeds
