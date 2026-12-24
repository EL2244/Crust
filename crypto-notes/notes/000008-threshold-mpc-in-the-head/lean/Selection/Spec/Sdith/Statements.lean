import Selection.Spec.Single
import Selection.Spec.Sdith.Scheme
/-! # What is proved of SDitH -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
variable {P : Params} {α : Type}

/-- With the functions `f`, the program draws no coins and outputs `a`. -/
def Yields (f : (scheme P).Others) (p : Prog (O P) α) (a : α) : Prop := withFns f p = .pure a

/-! ## Keys and constraints -/

def KeyPair (f : (scheme P).Others) (pk : PK) (w : Vector K 5) : Prop :=
  ∃ pos, (∀ c, pos c < 185) ∧ Yields f (keyPair pk.seed pos) (pk, w)

def GenGivesKeyPairs : Prop := ∀ P (f : (scheme P).Others) pk w, 0 < mass (withFns f gen) (pk, w) → KeyPair f pk w

/-- Rejection sampling ends within the blocks that `gen` reads. -/
def EnoughWords : Prop := ∀ P (H : Hashes P) E seed, E.Valid →
  ∃ words, Yields ((cipherIn H).fns E) (acceptedWords seed (2 ^ 26) []) words ∧ 56 ≤ words.length

def ConstraintsVanish : Prop := ∀ P (f : (scheme P).Others) pk w hLines F, KeyPair f pk w →
  Yields f (constraints pk hLines) F → F.eval id (fun l => .ofBool ((witness w).bit l)) = 0

/-- The signer computes the coefficients of `F(w + X V)`, which has degree at most 4. -/
def ConstraintsDegree : Prop := ∀ (F : Constraints) (w V : Nat → K) (X : K),
  F.eval id (fun l => w l + X * V l) = total 5 fun k => (F.eval Poly.const fun l => ⟨[w l, V l]⟩).coeff k * X ^ k

def DeltaInvertible : Prop := ∀ P (i : Indices P), delta i * inverse (delta i) = 1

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

def MinEntropy : Prop := ∀ P f, (scheme P).Unpredictable f sim (1 / 2 ^ 384)

/-- No better bound holds for all functions. -/
def MinEntropyTight : Prop := ∀ P, ∃ f, ∀ p : Rat, p < 1 / 2 ^ 384 → ¬(scheme P).Unpredictable f sim p

/-! ## `Rec` and the bijection (`simulators:bij`, form (V)) -/

/-- `Pre` is `preWith` at the values that the hidden paths have, and `φ_ch` gives the opened nodes. -/
def PreIsPreWith : Prop := ∀ P (f : (scheme P).Others) pk w salt root (ch : (scheme P).Ch) o pub a x,
  Yields f (walk children leafValues salt ch.2.paths root) o → Yields f (preFrom pk w salt root) (pub, a, x) →
  Yields f (preWith pk w salt o) (pub, a) ∧ (scheme P).phi (some ch) x = o.z.map (⟨·.2⟩)

/-- Part (a): `Rec` returns `(pub, a)` of the signer. -/
def RecOfSigner : Prop := ∀ P (f : (scheme P).Others) pk w salt (i : Indices P) z c θ pub a, KeyPair f pk w →
  Yields f (preWith pk w salt (openingOf i z c θ)) (pub, a) →
  Yields f (recompute pk salt i z c pub.masked #v[a[1], a[2], a[3]]) (pub, a)

/-- Part (a): `Rec` computes `pub` without the free coefficients, and copies its inputs. -/
def RecCopies : Prop := ∀ P (f : (scheme P).Others) pk salt (i : Indices P) z c y free free' pub a pub' a',
  Yields f (recompute pk salt i z c y free) (pub, a) → Yields f (recompute pk salt i z c y free') (pub', a') →
  pub = pub' ∧ pub.masked = y ∧ #v[a[1], a[2], a[3]] = free ∧
    ∀ e : Fin P.tau, pub.coms[i.get e * P.tau + e]? = some c[e]

/-- Part (b): the streams of the hidden leaves are in bijection with the masked values, the free coefficients and the
dropped bits. -/
def StreamsBijective : Prop := ∀ P (f : (scheme P).Others) pk w salt (i : Indices P) z c y free (dropped : Vector (BitVec 8) P.tau),
  let Gives (θ : Vector (Blocks 128 9) P.tau) := ∃ pub a, Yields f (preWith pk w salt (openingOf i z c θ)) (pub, a) ∧
    pub.masked = y ∧ #v[a[1], a[2], a[3]] = free ∧ θ.map (·[8].extractLsb' 120 8) = dropped
  ∃ θ, Gives θ ∧ ∀ θ', Gives θ' → θ' = θ

/-! ## The bound from pseudorandomness (`simulators:prf`) -/

def Params.depth : Params → Nat | .fast | .fastCipher => 12 | _ => 15

def TreeFits : Prop := ∀ P, (∀ f, (tree P).Fits f sim) ∧ (tree P).Shape P.tau P.depth

def PrfBound : Prop := ∀ P f qp D (a b : Rat), let B := (tree P).treeAdv qp D
  (∀ j < P.depth, advPrf f children (levelAdv children leafValues B j) ≤ a) → advPrf f leafValues (leafAdv B) ≤ b →
  (scheme P).advZk f sim qp D ≤ P.depth * a + b

/-- The calls of the cipher on the nodes of one tree. -/
def Params.treeCalls : Params → Nat | .fast => 29950 | .fastCipher => 28286 | _ => 292862

/-! ## The bound for an ideal cipher (`simulators:icm` (a)) -/

def Params.saltBits (P : Params) : Nat := if P.cipher then 102 else 103

def LabelsFit : Prop := ∀ P (H : Hashes P),
  Encrypts (cipherIn H) children (nodeLabels P) ∧ Encrypts (cipherIn H) leafValues (leafLabels P) ∧
  Spread (nodeLabels P) P.saltBits ∧ Spread (leafLabels P) P.saltBits ∧
  ∀ (i : Indices P) salt,
    Apart (labelsOf (nodeLabels P) salt i.paths.inner ++ labelsOf (leafLabels P) salt i.paths.leaves) 1

/-- The mean number of calls of the cipher by `sel`. -/
def selCalls (H : Hashes P) : Rat := meanCalls (cipherIn H) do sampleChallenge (← bits 256)

/-- The mean over an ideal cipher and over hash functions with the law `hashes`, which may be a point. -/
def mean (hashes : Prog Sig.empty (Hashes P)) (x : (scheme P).Others → Rat) : Rat :=
  hashes.expect fun H => icm fun E => x ((cipherIn H).fns E)

def genCalls (hashes : Prog Sig.empty (Hashes P)) : Rat := hashes.expect fun H => meanCalls (cipherIn H) gen

/-- The distinguisher and `Gen` make `q'` calls. With grinding by the cipher, the mean work of `sel` is a hypothesis,
which `SelCallsRandom` proves for random indices. -/
def Budget (hashes : Prog Sig.empty (Hashes P)) (qp : Nat) (D : (scheme P).Distinguisher) (q' : Rat) : Prop :=
  qp ≤ 2 ^ 64 ∧ (∃ q : Nat, (∀ pk l, l.length = qp → (D pk l).AtMost Call.isCipher q) ∧
    q + genCalls hashes ≤ q') ∧
  (P.cipher → hashes.expect selCalls ≤ 2 ^ 14)

def Params.level : Params → Nat | .fast | .fastCipher => 109 | _ => 106

def IdealBound : Prop := ∀ P hashes qp D q', Budget (P := P) hashes qp D q' →
  Within (mean hashes fun f => (scheme P).advZk f sim qp D) (9 * q' / 2 ^ 128 + qp / 2 ^ P.level)

/-- Each advantage in `PrfBound` obeys the same bound in the mean over an ideal cipher. -/
def PrfOfIdeal : Prop := ∀ P hashes qp D q', Budget (P := P) hashes qp D q' →
  let B := (tree P).treeAdv qp D
  let ε := 9 * q' / 2 ^ 128 + qp / 2 ^ P.level
  (∀ j, Within (mean hashes fun f => advPrf f children (levelAdv children leafValues B j)) ε) ∧
  Within (mean hashes fun f => advPrf f leafValues (leafAdv B)) ε

/-- For every adversary in the two games of `PrfBound`. -/
def PrfGamesIdeal : Prop := ∀ P (H : Hashes P) (qp ν : Nat), 1 ≤ ν →
  (∀ B : PrfAdv (O P) 128 128 2, B.Names qp ((tree P).Hidden (·.inner) P.tau) →
    Within (icm fun E => advPrf ((cipherIn H).fns E) children B)
      (bound 128 P.saltBits P.tau 0 2 1 ν qp (meanCalls (cipherIn H) (B.play (prfWorld .uniform))))) ∧
  ∀ B : PrfAdv (O P) 128 128 11, B.Names qp ((tree P).Hidden (·.leaves) P.tau) →
    Within (icm fun E => advPrf ((cipherIn H).fns E) leafValues B)
      (bound 128 P.saltBits P.tau 0 11 1 ν qp (meanCalls (cipherIn H) (B.play (prfWorld .uniform))))

/-- The calls of the cipher in one verification. -/
def Params.verifyCalls (P : Params) : Nat := 2 + P.treeCalls + 39712

/-- `thm:main` (b) with this bound, for a forger with `q` calls of the last hash and `n` calls of the cipher. -/
def PreIdeal : Prop := ∀ P (hashes : Prog Sig.empty (Hashes P)) (A : (scheme P).PreForger) (q qp n : Nat), let S := scheme P
  S.Bounded A q qp → (∀ pk, (A pk).AtMost (Scheme.PreQ.calls (Scheme.Query.otherIn Call.isCipher)) n) →
  qp ≤ 2 ^ 64 → (P.cipher → hashes.expect selCalls ≤ 2 ^ 14) →
  mean hashes (fun f => S.probROM f (S.preGame A)) ≤
    mean hashes (fun f => S.probROM f (S.nmaGame (S.nmaForger sim A))) +
    9 * (n + P.verifyCalls + genCalls hashes) / 2 ^ 128 + qp / 2 ^ P.level + qp * (q + qp) / 2 ^ 384

/-- The share of admissible vectors among all index vectors. -/
def share (P : Params) : Rat := Prog.prob do pure (admissible (P := P) (← bits _)).isSome

/-- The functions that give the indices are uniform on the strings that `sel` hashes. These have 288 bits with grinding by
hashing, where the function also gives the grinding bits, and 544 bits with grinding by the cipher. -/
def randomIndices (H : Hashes P) : Prog Sig.empty (Hashes P) := do
  let byHash ← vec (bits _) (2 ^ 288)
  let byCipher ← vec (bits _) (2 ^ 544)
  pure fun
    | .indices, x => if x.length = 288 then byHash.getD (ofBits 288 x).toNat 0 else H .indices x
    | .cipherIndices, x => if x.length = 544 then byCipher.getD (ofBits 544 x).toNat 0 else H .cipherIndices x
    | t, x => H t x

/-- With random indices the hypothesis on `sel` follows from a bound on the share. -/
def SelCallsFromShare : Prop := ∀ P (H : Hashes P) (s : Rat), P.cipher → 0 < s → s ≤ share P →
  (randomIndices H).expect selCalls ≤ 2 / (s * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96)) ∧
  (0.229 ≤ s → (randomIndices H).expect selCalls ≤ 2 ^ 14)

end Selection.Sdith
