import Selection.Spec.Mqom.Scheme
/-! # What is proved of MQOM with correlated trees, for every choice of the cipher and the hash functions -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind
variable {P : Params} {α : Type}

def run (f : (scheme P).Others) (p : Prog (O P) α) : Prog Sig.empty α := p.lift fun q => .pure (f q)

/-- With the functions `f`, the program draws no coins and outputs `a`. -/
def Yields (f : (scheme P).Others) (p : Prog (O P) α) (a : α) : Prop := run f p = .pure a

def SameLaw (f : (scheme P).Others) (p q : Prog (O P) α) : Prop := ∀ g, (run f p).expect g = (run f q).expect g

abbrev Forest (P : Params) := Vector (Tree K P.ell) P.tau

def Forest.HasRoot (trees : Forest P) (δ : K) : Prop := ∀ e : Fin P.tau, trees[e].sum = δ

def Forest.paths (trees : Forest P) (i : Indices P) : Paths P :=
  .ofFn fun e => .ofFn fun h => trees[e].sibling i[e].toNat h

def Forest.release (trees : Forest P) (δ : K) (ch : (scheme P).Ch) : List K :=
  (scheme P).phi (some ch) (table δ trees)

/-! ## The compact table (`sec:tables`) -/

/-- The released values do not depend on the hidden leaves, nor therefore on the hidden nodes and the key. -/
def ReleasedIgnoresHidden : Prop := ∀ P (δ δ' : K) (trees trees' : Forest P) (ch : (scheme P).Ch),
  trees.HasRoot δ → trees'.HasRoot δ' →
  (∀ (e : Fin P.tau) (j : Nat), j < 2 ^ P.ell → j ≠ ch.2[e].toNat → trees[e].get j = trees'[e].get j) →
  trees.release δ ch = trees'.release δ' ch

/-- For the trees of the signer, the released values and the opened nodes are computed from each other. -/
def ReleasedOfSigner : Prop := ∀ P f (δ salt : K) (roots : Vector K P.tau) (trees : Forest P) (ch : (scheme P).Ch),
  (∀ e : Fin P.tau, Yields f (correlated (nodeKey P salt e) P.ell δ roots[e]) trees[e]) →
  Yields f (released salt ch.2 (trees.paths ch.2)) (trees.release δ ch) ∧
  Yields f (openedNodes salt ch.2 (trees.release δ ch)) (trees.paths ch.2)

/-- The two rules are inverse to each other on all inputs. -/
def ReleasedBijective : Prop := ∀ P f (salt : K) (i : Indices P),
  (∀ z, Yields f (released salt i z >>= openedNodes salt i) z) ∧
  (∀ y, y.length = P.tau * P.ell → Yields f (openedNodes salt i y >>= released salt i) y)

/-- Two challenges that differ in one bit of one index release values that add up to the first block of the key. -/
def TwoOpenings : Prop := ∀ P (δ : K) (trees : Forest P) (ch ch' : (scheme P).Ch) (e : Fin P.tau) (j : Nat),
  trees.HasRoot δ → j < P.ell → ch.2[e].getLsbD (P.ell - 1 - j) ≠ ch'.2[e].getLsbD (P.ell - 1 - j) →
  (trees.release δ ch).getD (e * P.ell + j) 0 + (trees.release δ ch').getD (e * P.ell + j) 0 = δ

/-! ## Correctness -/

def Correct : Prop := ∀ P F μ, let S := scheme P
  S.probWith F (do
    let (pk, w) ← S.others S.gen
    let p ← S.others (S.pre pk w)
    let (_, ch) ← S.challenge p.1 p.2.1 μ
    pure (ch.isNone || (← S.check pk μ (← S.fin p μ)))) = 1

/-- A simulated triple gives a valid signature if and only if the last hash has the value of the row. -/
def SimulatedVerifies : Prop := ∀ P F pk μ R, let S := scheme P
  S.probWith F (do
    let ch ← S.others (S.sel R)
    let (pub, a, z) ← S.others (sim pk ch)
    let R' ← S.row (← S.inp pub a) μ
    let ok ← S.check pk μ (← S.others (S.enc pub a μ R z))
    pure (ch.isNone || ok == (R'[0]? == R[0]?))) = 1

/-! ## Min-entropy (`simulators:kappa`) -/

def MinEntropy : Prop := ∀ P f, (scheme P).Unpredictable f sim (1 / 2 ^ 256)

/-- No better bound holds for all functions. -/
def MinEntropyTight : Prop := ∀ P, ∃ f, ∀ p : Rat, p < 1 / 2 ^ 256 → ¬(scheme P).Unpredictable f sim p

/-! ## `Rec` and the bijection (`simulators:bij`, form (T)) -/

def KeyPair (f : (scheme P).Others) (pk : PK P) (w : Vector K 2) : Prop := Yields f (publicKey w pk.seed) pk

/-- `Pre` is `preWith` at the values that the hidden paths have. -/
def PreIsPreWith : Prop := ∀ P f pk w salt roots (i : Indices P) leaves, Yields f (allLeaves w[0] salt roots) leaves →
  let hidden (e : Fin P.tau) := leaves[e].get i[e].toNat
  run f (preFrom pk w salt roots) =
    run f (preWith pk w salt i (Forest.paths (leaves.map (·.map (·.seed))) i)
      (.ofFn fun e => (hidden e).com) (.ofFn fun e => (hidden e).w) (.ofFn fun e => (hidden e).v))

/-- Part (a): `Rec` returns `(pub, a)` of the signer. -/
def RecOfSigner : Prop := ∀ P f pk w salt (i : Indices P) z c θw θv pub a x, KeyPair f pk w →
  Yields f (preWith pk w salt i z c θw θv) (pub, a, x) →
  Yields f (recompute pk salt i z c pub.aux (slopes pub a)) (pub, a)

/-- Part (a): `Rec` computes `pub` without the last two free coefficients, and copies its inputs. -/
def RecCopies : Prop := ∀ P f pk salt (i : Indices P) z c aux α₁ α₁' pub a pub' a',
  Yields f (recompute pk salt i z c aux α₁) (pub, a) → Yields f (recompute pk salt i z c aux α₁') (pub', a') →
  pub.aux = aux ∧ slopes pub a = α₁ ∧ ((∀ e : Fin P.tau, e + 2 < P.tau → α₁[e] = α₁'[e]) → pub = pub')

/-- Part (b): the streams of the hidden leaves are in bijection with the masked values, free coefficients and dropped
bits. An entry of `y` holds a masked value in its first `tail` bits and the dropped bits after them. -/
def StreamsBijective : Prop := ∀ P f pk w salt (i : Indices P) z c (y : Vector K P.tau) α₁,
  let Gives (θ : Vector K P.tau × Vector K P.tau) :=
    ∃ pub a x, Yields f (preWith pk w salt i z c θ.1 θ.2) (pub, a, x) ∧ pub.aux = y.map (cut P) ∧
      slopes pub a = α₁ ∧ θ.2.map (fun v => v + cut P v) = y.map fun v => v + cut P v
  ∃ θ, Gives θ ∧ ∀ θ', Gives θ' → θ' = θ

/-- With uniform values on the hidden paths, the real triple has the law of the simulator's. -/
def UniformIsSimulated : Prop := ∀ P f pk w ch, KeyPair f pk w → SameLaw f (uniformTriple pk w ch) (sim (P := P) pk ch)

end Selection.Mqom
