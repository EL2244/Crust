import Selection.Spec.Sdith.Compact
/-! # Tests of the definitions for SDitH -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
variable {P : Params}

/-- The constants of the paper, and the calls of one verification. The depth is `⌈log₂ τN⌉`, and a tree has two calls for each inner node and 11 for each leaf. -/
def Constants : Prop :=
  [Params.fast, .fastCipher, .short, .shortCipher].map (fun P => [P.level, P.depth, P.saltBits, P.treeCalls, P.verifyCalls]) =
    [[109, 12, 103, 29950, 69664], [109, 12, 102, 28286, 68000], [106, 15, 103, 292862, 332576],
      [106, 15, 102, 292862, 332576]] ∧
  ∀ P : Params, 2 ^ (P.depth - 1) < P.leaves ∧ P.leaves ≤ 2 ^ P.depth ∧ P.treeCalls = 2 * (P.leaves - 1) + 11 * P.leaves

/-- The hypotheses of the form `Yields` and `KeyPair` can be met for all inputs. -/
def AlgorithmsYield : Prop := ∀ P (f : (scheme P).Others) pk w salt root (i : Indices P) o z c y free h,
  (∃ r, Yields f (walk children leafValues salt i.paths root) r) ∧ (∃ r, Yields f (preFrom pk w salt root) r) ∧
  (∃ r, Yields f (preWith pk w salt o) r) ∧ (∃ r, Yields f (recompute pk salt i z c y free) r) ∧
  (∃ r, Yields f (constraints pk h) r) ∧ ∃ y w, KeyPair f ⟨pk.seed, y⟩ w

/-- The words that `gen` reduces modulo 185 are below the last multiple of 185. -/
def WordsBelow : Prop := 2 ^ 32 - 185 < 185 * 23216039 ∧ ∀ P (f : (scheme P).Others) seed n words,
  Yields f (acceptedWords seed n []) words → ∀ x ∈ words, x < 185 * 23216039

/-- The tests on the counter, and the string from which the indices are cut. -/
def Grinds (f : (scheme P).Others) (row : BitVec 256) (ctr : BitVec 32) (x : BitVec (P.tau * P.kappa + P.wPow)) : Prop :=
  if P.cipher then
    let y : BitVec 512 := f (.hash .keys (toBits row))
    let c₀ : Block := f (.enc (y.extractLsb' 257 127 ++ 0#1) (1#1 ++ y.extractLsb' 32 95 ++ ctr))
    let c₁ : Block := f (.enc (y.extractLsb' 385 127 ++ 1#1) (1#1 ++ y.extractLsb' 160 95 ++ ctr))
    (∀ j < P.wPow - 1, c₀.getLsbD j = c₁.getLsbD j) ∧
      x = f (.hash .cipherIndices (toBits row ++ toBits ctr ++ toBits c₀ ++ toBits c₁))
  else x = f (.hash .indices (toBits row ++ toBits ctr)) ∧ ∀ j < P.wPow, x.getLsbD (P.tau * P.kappa + j) = false

/-- What the verifier has tested if it accepts. -/
def AcceptedMeans : Prop := ∀ P (F : (scheme P).Functions) pk μ σ, let f : (scheme P).Others := fun q => F (.other q)
  withFns F ((scheme P).check pk μ σ) = .pure true →
  ∃ s x, ∃ i : Indices P, σ = some s ∧ Grinds f s.row s.ctr x ∧ i.val = x.setWidth _ ∧ i.cover.length ≤ P.tOpen ∧
    (∀ j : Fin P.tOpen, i.cover.length ≤ j → s.path[j] = 0) ∧
    let c := rearrange (leafOrder i) i.leaves s.coms.toList
    ∃ pub a, Yields f (recompute pk s.salt i (rearrange (pathOrder i) i.cover s.path.toList)
        (.ofFn fun e => c.getD e (0, 0)) s.masked s.free) (pub, a) ∧
      F (.last (toBits pk.seed ++ toBits pk.y.val ++ toBits pub.hLines ++ vecBits a) μ 0) = s.row

def decrypting (n : Nat) : (scheme P).Distinguisher := fun _ _ => do
  pure (← each (fun _ => ask (S := O P) (.dec 0 0)) (List.range n)).isEmpty

/-- The budget counts each call of the cipher, and it can be met. -/
def BudgetCounts : Prop := ∀ P hashes (qp n : Nat) q', Budget (P := P) hashes qp (decrypting n) q' ↔
  qp ≤ 2 ^ 64 ∧ n + genCalls hashes ≤ q' ∧ (P.cipher → hashes.expect selCalls ≤ 2 ^ 14)

/-- With an ideal cipher the error is not 0: the two blocks of a commitment differ if they come from the cipher. -/
def EqualBlocks : Prop := ∀ P hashes, 1 / 2 ^ 128 ≤ mean (P := P) hashes fun f =>
  (scheme P).advZk f sim 1 fun _ l => pure (l.all fun s => s.2.1.coms.all fun c => c.1 != c.2)

/-- For all hash functions, the simulator is far from the signer if the cipher is the identity under each key. -/
def KeylessCipher : Prop := ∀ P (H : Hashes P), 1 - 1 / 2 ^ 256 ≤
  (scheme P).advZk ((cipherIn H).fns ⟨fun _ x => x, fun _ x => x⟩) sim 1 fun _ l => pure (l.all fun s =>
    s.2.1.coms == .ofFn fun j => commitment (leafLabels P s.2.1.salt (P.leaves + j)))

/-- For each of the two functions, the values at distinct strings of the length that `sel` hashes are independent and
uniform. All other values are those of `H`. -/
def RandomIndicesUniform : Prop := ∀ P (H : Hashes P),
  (∀ n (xs : Fin n → BitVec 288), (∀ j k, xs j = xs k → j = k) →
    SameLaw (do let H' ← randomIndices H; pure (Vector.ofFn fun j => H' .indices (toBits (xs j)))) (vec (bits _) n)) ∧
  (∀ n (xs : Fin n → BitVec 544), (∀ j k, xs j = xs k → j = k) →
    SameLaw (do let H' ← randomIndices H; pure (Vector.ofFn fun j => H' .cipherIndices (toBits (xs j)))) (vec (bits _) n)) ∧
  Always (fun H' => ∀ t x, t ≠ .indices ∨ x.length ≠ 288 → t ≠ .cipherIndices ∨ x.length ≠ 544 → H' t x = H t x)
    (randomIndices H)

/-- The adversaries of `PrfBound` name lists of the game, and make these calls of the cipher: at
worst, and in the mean over an ideal cipher in the world with uniform strings. -/
def PrfReductions : Prop := ∀ P qp (D : (scheme P).Distinguisher) (q : Nat),
  (∀ pk l, l.length = qp → (D pk l).AtMost Call.isCipher q) →
  let B := (tree P).treeAdv qp D
  let paths := P.tau * P.depth * 2 + P.tau * 11
  let worst := 2 ^ 26 + 39712 + q + qp * ((if P.cipher then 2 ^ 33 else 0) + P.treeCalls + 39712)
  let inMean (H : Hashes P) := q + meanCalls (cipherIn H) gen + qp * (selCalls H + P.treeCalls)
  (∀ j, let B' := levelAdv children leafValues B j
    B'.Names qp ((tree P).Hidden (·.inner) P.tau) ∧ B'.Calls Call.isCipher PrfFits (worst + qp * paths) ∧
    ∀ H, meanCalls (cipherIn H) (B'.play (prfWorld .uniform)) ≤ inMean H + qp * paths) ∧
  (leafAdv B).Names qp ((tree P).Hidden (·.leaves) P.tau) ∧ (leafAdv B).Calls Call.isCipher PrfFits worst ∧
    ∀ H, meanCalls (cipherIn H) ((leafAdv B).play (prfWorld .uniform)) ≤ inMean H

/-- A bound on the calls of the cipher that the adversaries of `ZkFromOneKey` make for one session, besides those of `sel`:
one tree, 2 calls for each hidden inner node, 11 for each hidden leaf, and 2 for each other place of a list. -/
def Params.sessionCalls (P : Params) : Nat := P.treeCalls + P.tau * (2 * P.depth + 13)

/-- The calls of these adversaries, in the mean over an ideal cipher in the world with uniform strings. -/
def OneKeyReductions : Prop := ∀ P qp (D : (scheme P).Distinguisher) (q : Nat),
  (∀ pk l, l.length = qp → (D pk l).AtMost Call.isCipher q) → ∀ (H : Hashes P) i p,
  let B := (tree P).treeAdv qp D
  let inMean := q + meanCalls (cipherIn H) gen + qp * (selCalls H + P.sessionCalls)
  (∀ j, meanCalls (cipherIn H)
    ((placeAdv children (levelAdv children leafValues B j) i p).play (prfWorld .uniform)) ≤ inMean) ∧
  meanCalls (cipherIn H) ((placeAdv leafValues (leafAdv B) i p).play (prfWorld .uniform)) ≤ inMean

/-- `Seeds.bound` for one key and `ν = 1`, rounded up, with the calls for `qp` sessions and `sel` as in `Budget`. -/
def oneKeyError (P : Params) (qp q' : Rat) : Rat :=
  3 * (q' + qp * ((if P.cipher then 2 ^ 14 else 0) + P.sessionCalls : Nat)) / 2 ^ 128 + 1 / 2 ^ 95

/-- The bound of `ZkFromOneKey` with this value for each advantage. -/
def oneKeyBound (P : Params) (qp q' : Rat) : Rat :=
  qp * P.tau * (P.depth * oneKeyError P qp q' + oneKeyError P qp q')

/-- Each advantage in `ZkFromOneKey` and their sum, in the mean over an ideal cipher. -/
def OneKeyOfIdeal : Prop := ∀ P hashes qp D q', Budget (P := P) hashes qp D q' →
  let B := (tree P).treeAdv qp D
  (∀ i p, (∀ j, Within (mean hashes fun f => advPrf f children (placeAdv children (levelAdv children leafValues B j) i p))
      (oneKeyError P qp q')) ∧
    Within (mean hashes fun f => advPrf f leafValues (placeAdv leafValues (leafAdv B) i p)) (oneKeyError P qp q')) ∧
  mean hashes (fun f => (scheme P).advZk f sim qp D) ≤ oneKeyBound P qp q'

/-- The bound is below 1 for `2 ^ 50` sessions and `2 ^ 64` calls of the distinguisher and `Gen`. -/
def OneKeyLevel : Prop := ∀ P, oneKeyBound P (2 ^ 50) (2 ^ 64) < 1

end Selection.Sdith
