import Selection.Spec.Counting
import Selection.Spec.Seeds.Prf
/-! # The bound for an ideal cipher (`simulators:icm` (a) of the paper) -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {Q A : Type}

/-- The blocks that a node encrypts, from the salt and its name. -/
abbrev Labels (lam s m : Nat) := BitVec s → Nat → Blocks lam m

/-- `F k salt v` lists the values of `E_k` at the labels of `v`. -/
def Encrypts (C : CipherIn O lam lam) (F : Keyed O lam s m) (lab : Labels lam s m) : Prop :=
  ∀ E k salt v, withFns (C.fns E) (F k salt v) = pure ((lab salt v).map (E.enc k))

/-- Each label takes each value with probability at most `2 ^ -lam'` over the salt. -/
def Spread (lab : Labels lam s m) (lam' : Nat) : Prop :=
  ∀ v (b : Fin m) x, (do pure ((lab (← bits s) v)[b] == x) : Prog Sig.empty Bool).prob ≤ 1 / 2 ^ lam'

/-- The labels of each listed node are distinct, and no block is a label of more than `ν₀` of them. -/
def Apart (labels : List (List (BitVec lam))) (ν₀ : Nat) : Prop :=
  (∀ l ∈ labels, l.Nodup) ∧ ∀ x, labels.countP (x ∈ ·) ≤ ν₀

def labelsOf (lab : Labels lam s m) (salt : BitVec s) (nodes : List Nat) : List (List (BitVec lam)) :=
  nodes.map fun v => (lab salt v).toList

/-- The mean number of distinct calls of the cipher. -/
def meanCalls {α : Type} (C : CipherIn O lam lam) (p : Prog O α) : Rat :=
  icm fun E => (withFns (C.fns E) (C.logged p)).expect fun r => r.2.eraseDups.length

def idealAdv (C : CipherIn O lam lam) (B : Adv O Q A) (real ideal : Q → Prog O A) : Rat :=
  icm fun E => B.adv (C.fns E) real ideal

/-- The right side of the theorem, where a leaf has `m = n_b + 2` labels. -/
def bound (lam lam' τ D m ν₀ ν qp : Nat) (qE : Rat) : Rat :=
  let M : Rat := qp * τ * (2 * D + m)
  ((((ν₀ + 1) * ν : Nat) + M / 2 ^ lam) * qE + qp * τ * (D + (m * (m - 1) / 2 : Nat)) + M * (ν₀ - 1) / 2) / 2 ^ lam
    + M ^ 2 / 2 ^ (lam + lam') + 2 * M ^ (ν + 1) / (factorial (ν + 1) * 2 ^ (lam' * ν))

def Within (x b : Rat) : Prop := x ≤ b ∧ -x ≤ b

/-! ## Statements -/

def TreeIdeal : Prop := ∀ O lam s m (C : CipherIn O lam lam) (T : Keyed O lam s 2) (Λ : Keyed O lam s m) labT labΛ
    (lam' τ D ν₀ ν qp : Nat) (B : TreeAdv O lam s m),
  Encrypts C T labT → Encrypts C Λ labΛ → Spread labT lam' → Spread labΛ lam' → 1 ≤ ν₀ → 1 ≤ ν →
  B.Names qp (fun t => t.inner.length ≤ τ * D ∧ t.leaves.length ≤ τ ∧
    ∀ salt, Apart (labelsOf labT salt t.inner ++ labelsOf labΛ salt t.leaves) ν₀) →
  Within (idealAdv C B (treeReal T Λ) treeIdeal) (bound lam lam' τ D m ν₀ ν qp (meanCalls C (B.play treeIdeal)))

/-- Part (a). The number `q_E` counts the calls of `Gen`, of `sel` and of the signer with given values on the hidden paths in each session, and
of the distinguisher, in the ideal world. -/
def ZkIdeal : Prop := ∀ S lam s m (X : OneTree S lam s m) (C : CipherIn S.O lam lam) sim labT labΛ
    (lam' τ D ν₀ ν qp : Nat) Dist,
  (∀ E, E.Valid → X.Fits (C.fns E) sim) → X.Shape τ D →
  Encrypts C X.T labT → Encrypts C X.Λ labΛ → Spread labT lam' → Spread labΛ lam' → 1 ≤ ν₀ → 1 ≤ ν →
  (∀ i salt, Apart (labelsOf labT salt (X.paths i).inner ++ labelsOf labΛ salt (X.paths i).leaves) ν₀) →
  Within (icm fun E => S.advZk (C.fns E) sim qp Dist)
    (bound lam lam' τ D m ν₀ ν qp (meanCalls C ((X.treeAdv qp Dist).play treeIdeal)))

/-- The same bound holds in the game with many keys, which has depth 0. -/
def PrfIdeal : Prop := ∀ O lam s m (C : CipherIn O lam lam) (F : Keyed O lam s m) lab (lam' τ ν₀ ν qp : Nat)
    (B : PrfAdv O lam s m),
  Encrypts C F lab → Spread lab lam' → lam' ≤ lam → 1 ≤ ν₀ → 1 ≤ ν →
  B.Names qp (fun nodes => nodes.length ≤ τ ∧ ∀ salt, Apart (labelsOf lab salt nodes) ν₀) →
  Within (icm fun E => advPrf (C.fns E) F B) (bound lam lam' τ 0 m ν₀ ν qp (meanCalls C (B.play (prfWorld .uniform))))

end Selection.Seeds
