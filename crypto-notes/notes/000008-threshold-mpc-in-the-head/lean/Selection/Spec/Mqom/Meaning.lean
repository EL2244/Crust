import Selection.Spec.Search
import Selection.Spec.Single
import Selection.Spec.Mqom.Statements
import Selection.Spec.Mqom.Uniform
import Selection.Spec.Mqom.Seeded
/-! # The games and budgets for correlated trees are the intended ones -/
namespace Selection.Mqom
open Faest Scheme
open Faest.Prog hiding pure bind

/-- Adversaries get the cipher, its inverse and the hash functions `H`. -/
def FunctionsMean : Prop := ∀ P (H : Hashes P) (E : Cipher 128 128) k u t x, E.Valid →
  let f := (cipherIn H).fns E
  Yields f (do ask (S := O P) (.dec k (← enc k u))) u ∧ Yields f (hash t x) (H t x)

/-- Without the instance, `Q` guesses win with probability at most `Q / 2¹²⁸`, also if they depend on the answers. -/
def GuessesAlone : Prop := ∀ P (H : Hashes P) (Q : Nat),
  (∀ A : Prog (GuessSig P) Unit, A.AtMost GuessQ.isGuess Q → advPgow H (fun _ => A) ≤ Q / 2 ^ 128) ∧
  ∀ B : Prog (UniformSig P) Unit, B.AtMost UniformQ.isGuess Q → advPgowUniform H (fun _ _ => B) ≤ Q / 2 ^ 128

/-- Any solution of the system in the public key wins. -/
def SolverWins : Prop := ∀ P (H : Hashes P) (solve : Equations P → Vector (L P) P.m → Vector K 2),
  let values (eqs : Equations P) w := eqs.map fun q => dot (mulVec q.A (solution w) + q.b) (solution w)
  (∀ eqs w, values eqs (solve eqs (values eqs w)) = values eqs w) →
  advMq H (fun pk => do pure (solve (← equations pk.seed) pk.y)) = 1

/-- Expand the equations, try all keys, and list the first blocks of the solutions. -/
def solutionHeads {P : Params} (pk : PK P) : Prog (O P) (List K) := do
  let eqs ← equations pk.seed
  let blocks : List K := (List.range (2 ^ 128)).map fun u => ⟨.ofNat _ u⟩
  pure (blocks.filter fun u => blocks.any fun u' =>
    eqs.map (fun q => dot (mulVec q.A (solution #v[u, u']) + q.b) (solution #v[u, u'])) == pk.y)

/-- Limits on calls and guesses do not make PGOW hard: with the calls of `Gen` and `Q` guesses, a search over all secret
keys loses with probability about `1 / Q` at most, unless two keys for equations agree. -/
def SearchWins : Prop := ∀ P (H : Hashes P) (Q : Nat), 0 < Q →
  (1 - delta P) * (1 - advPgow H (guessFirst Q solutionHeads) - keysAgree H) ≤ 1 / Q ∧
  ∀ pk, (solutionHeads pk).AtMost (S := O P) Call.counts (genCalls P)

/-- `IdealBound` needs its term for PGOW: at the budget of one distinguisher the other terms for `ν = 4` and one session
add up to at most `2⁻¹⁰⁰`, and its advantage is about `1 / 2` or more, less the probability that two keys for equations agree.
For random keys this holds in the mean without that loss. -/
def PgowNeeded : Prop := ∀ P (H : Hashes P) (e : Fin P.tau),
  let D := testFirst e 2 solutionHeads
  let q := genCalls P + (P.tau * 2 ^ P.ell + 5 * 2)
  Budget D 1 q ∧
  (4 * (q + genCalls P + 1 * nodeCalls P : Nat) / 2 ^ 128 + choose 1 (4 + 1) / 2 ^ (112 * 4) +
    1 ^ 2 * (P.tau * (P.ell + 4)) / 2 ^ 240 : Rat) ≤ 1 / 2 ^ 100 ∧
  1 / 2 - 1 / 2 ^ 100 - keysAgree H ≤ advZkIdeal H 1 D ∧
  1 / 2 - 1 / 2 ^ 100 ≤ (randomKeys H).expect (advZkIdeal · 1 D)

/-- With an ideal cipher, a counter passes the test on grinding bits with probability `2 ^ -(w - 1)`. -/
def GrindingShare : Prop := ∀ P (H : Hashes P) id nonce,
  icm (fun E => (scheme P).probOthers ((cipherIn H).fns E) do pure (← deriveChallenge id nonce).isSome) = 1 / 2 ^ (P.w - 1)

/-- The verifier refuses a missing signature and a counter that is not admissible. -/
def Refusals : Prop := ∀ P (F : (scheme P).Functions) pk μ,
  (scheme P).probWith F ((scheme P).check pk μ none) = 0 ∧
  ∀ σ : Signature P, Yields (fun q => F (.other q)) (deriveChallenge σ.id σ.nonce) none →
    (scheme P).probWith F ((scheme P).check pk μ (some σ)) = 0

/-- With an ideal cipher, `sel` tries more than `2ʷ k` counters with probability at most `2⁻ᵏ`. -/
def SelWork : Prop := ∀ P (H : Hashes P) R (k : Nat), 2 ^ P.w * k ≤ 2 ^ 32 →
  icm (fun E => (scheme P).probOthers ((cipherIn H).fns E) do
    pure ((← (scheme P).sel R).all (2 ^ P.w * k ≤ ·.1.toNat))) ≤ 1 / 2 ^ k

/-- For all hash functions and an ideal cipher. -/
def Signs : Prop := ∀ P (H : Hashes P),
  (scheme P).RarelyFails (do pure ((cipherIn H).fns (← idealCipher 128 128))) (1 / 2 ^ 1000)

/-- The calls of the key-only forger in `PreBoundFast`. Each session expands the equations again. -/
def ForgerCalls : Prop := ∀ P seeded (A : (withOwner P seeded).PreForger) (q qc qp : Nat) pk,
  let S := withOwner P seeded
  S.Bounded A q qp → (A pk).AtMost (PreQ.calls (Query.otherIn Call.counts)) qc →
  (S.nmaForger sim A pk).AtMost Query.isHash (q + 2 * qp) ∧
  (S.nmaForger sim A pk).AtMost (Query.otherIn Call.counts) (qc + qp * (genCalls P + 2 * nodeCalls P))

end Selection.Mqom
