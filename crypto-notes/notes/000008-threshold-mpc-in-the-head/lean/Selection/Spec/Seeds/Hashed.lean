import Selection.Spec.Seeds.Meaning
/-! # Hashed commitments: a random oracle beside the ideal cipher (`simulators:icm` (b) of the paper) -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s b w nb n : Nat} {α : Type}

/-- The salt, the seed and the name of a leaf. -/
abbrev Input (lam s b : Nat) := BitVec s × BitVec lam × BitVec b

abbrev Table (lam s b w : Nat) := Input lam s b → Blocks lam w

/-- Independent uniform values at all inputs. -/
def randomTable (lam s b w : Nat) : Prog Sig.empty (Table lam s b w) := do
  let T ← vec (vec (bits lam) w) (2 ^ (s + lam + b))
  pure fun (salt, k, v) => T.getD (salt ++ k ++ v).toNat (.replicate w 0)

/-- Some queries of `O` are calls of a cipher, and some are calls of the oracle. -/
structure OracleIn (O : Sig) (lam s b w : Nat) where
  asks : O.Q → Option (CipherQ lam lam)
  block : (q : O.Q) → O.R q → BitVec lam
  hashes : O.Q → Option (Input lam s b)
  fns : Table lam s b w → Cipher lam lam → (q : O.Q) → O.R q
  block_fns : ∀ H E q c, asks q = some c → block q (fns H E q) = E.answer c
  cipher_congr : ∀ H E E' q, (asks q).map E.answer = (asks q).map E'.answer → fns H E q = fns H E' q
  oracle_congr : ∀ H H' E q, (hashes q).map H = (hashes q).map H' → fns H E q = fns H' E q

namespace OracleIn
variable (R : OracleIn O lam s b w)

def cipher (H : Table lam s b w) : CipherIn O lam lam := ⟨R.asks, R.block, R.fns H, R.block_fns H, R.cipher_congr H⟩

/-- The mean over the oracle and the cipher. -/
def mean (x : ((q : O.Q) → O.R q) → Rat) : Rat := (randomTable lam s b w).expect fun H => icm fun E => x (R.fns H E)

/-- The mean number of distinct calls of the cipher. -/
def cipherCalls (p : Prog O α) : Rat := (randomTable lam s b w).expect fun H => meanCalls (R.cipher H) p

/-- Record the inputs of the oracle. -/
def seen (p : Prog O α) : Prog O (α × List (Input lam s b)) :=
  p.simulate (fun q log => .query q fun a => pure (a, (R.hashes q).toList ++ log)) []

/-- The mean number of distinct calls of the oracle. -/
def oracleCalls (p : Prog O α) : Rat := R.mean fun f => (withFns f (R.seen p)).expect fun r => r.2.eraseDups.length

/-- A call of the oracle at an input that `P` selects. -/
def calls (P : Input lam s b → Bool) (q : O.Q) : Bool := (R.hashes q).any P

/-- A leaf has a commitment from the oracle and a stream from the cipher. -/
def Commits (Λ : Keyed O lam s (w + nb)) (lab : Labels lam s nb) : Prop := ∀ H E k salt v,
  withFns (R.fns H E) (Λ k salt v) = pure (H (salt, k, .ofNat b v) ++ (lab salt v).map (E.enc k))

end OracleIn

def names (b : Nat) (nodes : List Nat) : List (BitVec b) := nodes.map (.ofNat b)

/-- The input has this salt and does not name a hidden leaf. -/
def isOpen (b : Nat) (salt : BitVec s) (t : Paths) (x : Input lam s b) : Bool :=
  x.1 == salt && !(names b t.leaves).contains x.2.2

/-- The terms that part (b) adds. -/
def added (lam s qp : Nat) (q'' : Rat) : Rat := q'' / 2 ^ lam + qp ^ 2 / 2 ^ s

/-! ## Statements -/

/-- Here `q''` counts all calls of the oracle. -/
def TreeHashed : Prop := ∀ O lam s b w nb (R : OracleIn O lam s b w) (T : Keyed O lam s 2) (Λ : Keyed O lam s (w + nb))
    labT labΛ (lam' τ D ν₀ ν qp : Nat) (B : TreeAdv O lam s (w + nb)),
  (∀ H, Encrypts (R.cipher H) T labT) → R.Commits Λ labΛ → Spread labT lam' → Spread labΛ lam' → 1 ≤ ν₀ → 1 ≤ ν →
  B.Names qp (fun t => t.inner.length ≤ τ * D ∧ t.leaves.length ≤ τ ∧ (names b t.leaves).Nodup ∧
    ∀ salt, Apart (labelsOf labT salt t.inner ++ labelsOf labΛ salt t.leaves) ν₀) →
  Within (R.mean fun f => B.adv f (treeReal T Λ) treeIdeal)
    (bound lam lam' τ D nb ν₀ ν qp (R.cipherCalls (B.play treeIdeal)) + added lam s qp (R.oracleCalls (B.play treeIdeal)))

/-- Part (b). The scheme calls the oracle only for the commitments of leaves: with given values on the hidden paths, the
signer calls it at its salt and at open leaves. The number `q''` counts the calls of the distinguisher. -/
def ZkHashed : Prop := ∀ S lam s b w nb (X : OneTree S lam s (w + nb)) (R : OracleIn S.O lam s b w) sim labT labΛ
    (lam' τ D ν₀ ν qp q'' : Nat) (Dist : S.Distinguisher),
  (∀ H E, E.Valid → X.Fits (R.fns H E) sim) → X.Shape τ D → (∀ i, (names b (X.paths i).leaves).Nodup) →
  (∀ H, Encrypts (R.cipher H) X.T labT) → R.Commits X.Λ labΛ → Spread labT lam' → Spread labΛ lam' → 1 ≤ ν₀ → 1 ≤ ν →
  (∀ i salt, Apart (labelsOf labT salt (X.paths i).inner ++ labelsOf labΛ salt (X.paths i).leaves) ν₀) →
  S.gen.AtMost (R.calls fun _ => true) 0 → (∀ row, (S.sel row).AtMost (R.calls fun _ => true) 0) →
  (∀ pk key ch i a, TreeFits (X.paths i) a → (X.signer pk key ch a).AtMost (R.calls (!isOpen b a.1 (X.paths i) ·)) 0) →
  (∀ pk l, l.length = qp → (Dist pk l).AtMost (R.calls fun _ => true) q'') →
  Within (R.mean fun f => S.advZk f sim qp Dist)
    (bound lam lam' τ D nb ν₀ ν qp (R.cipherCalls ((X.treeAdv qp Dist).play treeIdeal)) + added lam s qp q'')

/-- The same bound holds in the game with many keys. -/
def PrfHashed : Prop := ∀ O lam s b w nb (R : OracleIn O lam s b w) (F : Keyed O lam s (w + nb)) lab
    (lam' τ ν₀ ν qp : Nat) (B : PrfAdv O lam s (w + nb)),
  R.Commits F lab → Spread lab lam' → lam' ≤ lam → 1 ≤ ν₀ → 1 ≤ ν →
  B.Names qp (fun nodes => nodes.length ≤ τ ∧ (names b nodes).Nodup ∧ ∀ salt, Apart (labelsOf lab salt nodes) ν₀) →
  Within (R.mean fun f => advPrf f F B)
    (bound lam lam' τ 0 nb ν₀ ν qp (R.cipherCalls (B.play (prfWorld .uniform))) +
      added lam s qp (R.oracleCalls (B.play (prfWorld .uniform))))

/-- The bound with `n_b` labels is at most the printed one, which counts `n_b + 2`. -/
def BoundGrows : Prop := ∀ (lam lam' τ D m m' ν₀ ν qp : Nat) (qE : Rat), m ≤ m' → 1 ≤ ν₀ → 0 ≤ qE →
  bound lam lam' τ D m ν₀ ν qp qE ≤ bound lam lam' τ D m' ν₀ ν qp qE

/-- The bound at the parameters of the fast sets of Mirath and RYDE, for `c` calls of the cipher and `h` of the oracle.
The two schemes are not defined here. -/
def HashedFastLevel : Prop := ∀ (qp : Nat) (c h : Rat), qp ≤ 2 ^ 64 → 0 ≤ c → 0 ≤ h →
  bound 128 128 17 13 (5 + 2) (17 + 2) 3 qp (c + 39166 * qp) + added 128 256 qp h ≤ 61 * (c + h) / 2 ^ 128 + qp / 2 ^ 106

/-! ## Tests -/

def NamesApart : Prop := ∀ b (nodes : List Nat), nodes.Nodup → (∀ v ∈ nodes, v < 2 ^ b) → (names b nodes).Nodup

/-- Every list of values at distinct inputs is equally likely. -/
def TableUniform : Prop := ∀ lam s b w (xs : List (Input lam s b)) (ys : List (Blocks lam w)), xs.Nodup →
  ys.length = xs.length → pr (randomTable lam s b w) (xs.map · = ys) = 1 / 2 ^ (lam * w * xs.length)

abbrev toySig (n : Nat) : Sig := ⟨CipherQ n n ⊕ Input n n 1, fun _ => BitVec n⟩

def toyOracle (n : Nat) : OracleIn (toySig n) n n 1 1 where
  asks := Sum.getLeft?
  block _ a := a
  hashes := Sum.getRight?
  fns H E | .inl c => E.answer c | .inr x => (H x)[0]
  block_fns _ _ q _ h := by cases q <;> cases h <;> rfl
  cipher_congr _ _ _ q h := by cases q <;> first | exact Option.some.inj h | rfl
  oracle_congr _ _ _ q h := by cases q <;> first | exact congrArg (·[0]) (Option.some.inj h) | rfl

def toyLeaf (n : Nat) : Keyed (toySig n) n n (1 + 1) := fun k salt v => do
  pure #v[← ask (S := toySig n) (.inr (salt, k, .ofNat 1 v)), ← ask (S := toySig n) (.inl (.enc k salt))]

/-- The suppositions of `PrfHashed` hold for a leaf with one hashed block and one encrypted block, and one call of the
oracle that guesses the seed has about the advantage `2 ^ -n`. -/
def GuessingBySeed : Prop := ∀ n,
  let lab : Labels n n 1 := fun salt _ => #v[salt]
  let B : PrfAdv (toySig n) n n (1 + 1) := testing [0] fun a => do
    pure (a.2.map (·[0]) == [← ask (S := toySig n) (.inr (a.1, 0, 0))])
  let R := toyOracle n
  R.Commits (toyLeaf n) lab ∧ Spread lab n ∧
  B.Names 1 (fun nodes => nodes.length ≤ 1 ∧ (names 1 nodes).Nodup ∧ ∀ salt, Apart (labelsOf lab salt nodes) 1) ∧
  R.cipherCalls (B.play (prfWorld .uniform)) = 0 ∧ R.oracleCalls (B.play (prfWorld .uniform)) = 1 ∧
  R.mean (fun f => advPrf f (toyLeaf n) B) = (1 - 1 / 2 ^ n) / 2 ^ n

def toyNode (n : Nat) : Keyed (toySig n) n n 2 := fun k salt _ => do
  pure #v[← ask (S := toySig n) (.inl (.enc k salt)), ← ask (S := toySig n) (.inl (.enc k (~~~salt)))]

abbrev ToyPub (n : Nat) := BitVec n × BitVec n × Blocks n (1 + 1) × Blocks n (1 + 1)

/-- A root with two leaves. The public part shows the salt, the seed of leaf 3, and what both leaves give. -/
def toyPub (n : Nat) : Prog (toySig n) (ToyPub n) := do
  let salt ← bits n
  let c ← toyNode n (← bits n) salt 1
  pure (salt, c[1], ← toyLeaf n c[0] salt 2, ← toyLeaf n c[1] salt 3)

abbrev toyScheme (n : Nat) : Scheme :=
  { HiddenToy.scheme n (pure []) with
    O := toySig n
    Pub := ToyPub n
    gen := pure ((), #v[])
    pre _ _ := do pure (← toyPub n, #v[], #v[])
    preOwner _ _ := do pure (← toyPub n, #v[], #v[])
    link _ _ _ v := v
    place_link _ _ _ _ _ _ := rfl
    sel _ := pure none
    sel_det _ := trivial
    enc _ _ _ _ _ := pure ()
    verify _ _ _ := pure false }

def toyShown (salt z : BitVec n) (o : Blocks n (1 + 1)) : Prog (toySig n) (toyScheme n).Triple := do
  pure ((salt, z, o, ← toyLeaf n z salt 3), #v[], [])

def toyTree (n : Nat) : OneTree (toyScheme n) n n (1 + 1) where
  Idx := Unit
  index _ := pure ()
  paths _ := .node 1 (.leaf 2) (.opened 3)
  T := toyNode n
  Λ := toyLeaf n
  signer _ _ _ a := toyShown a.1 ((a.2.z.lookup 3).getD 0) ((a.2.outs.lookup 2).getD (.replicate _ 0))

/-- The suppositions of `ZkHashed` on the tree, the labels and the signer hold for a signer that calls the oracle at an
open leaf; its `gen` and `sel` make no calls. -/
def ZkHashedFits : Prop := ∀ n, 0 < n →
  let X := toyTree n
  let R := toyOracle n
  let sim : (toyScheme n).Simulator := fun _ _ => do toyShown (← bits n) (← bits n) (← vec (bits n) _)
  let labT : Labels n n 2 := fun salt _ => #v[salt, ~~~salt]
  let labΛ : Labels n n 1 := fun salt _ => #v[salt]
  (∀ f, X.Fits f sim) ∧ X.Shape 1 1 ∧ (∀ i, (names 1 (X.paths i).leaves).Nodup) ∧
  (∀ H, Encrypts (R.cipher H) X.T labT) ∧ R.Commits X.Λ labΛ ∧ Spread labT n ∧ Spread labΛ n ∧
  (∀ i salt, Apart (labelsOf labT salt (X.paths i).inner ++ labelsOf labΛ salt (X.paths i).leaves) 2) ∧
  (∀ pk key ch i a, (X.signer pk key ch a).AtMost (R.calls (!isOpen 1 a.1 (X.paths i) ·)) 0 ∧
    ¬(X.signer pk key ch a).AtMost (R.calls fun _ => true) 0)

end Selection.Seeds
