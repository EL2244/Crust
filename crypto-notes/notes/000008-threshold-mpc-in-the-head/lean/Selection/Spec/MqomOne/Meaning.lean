import Selection.Spec.Digest
import Selection.Spec.MqomOne.Compact
/-! # The games and budgets for one tree are the intended ones -/
namespace Selection.MqomOne
open Faest Scheme Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Params}

/-- Test guesses `r + g` of the hidden seed of repetition `e` against its commitment, for a uniform block `r`. -/
def seedGuesser (e : Fin P.tau) (gs : List K) : (scheme P).Distinguisher
  | _, [] => pure false
  | _, (R, pub, _) :: _ => do
    let some (_, i) ← sampleChallenge R[0] | pure false
    let r ← block
    let coms ← mapList (fun g => do pure (← dm (tweak pub.salt 0 e) (r + g), ← dm (tweak pub.salt 1 e) (r + g))) gs
    pure (coms.contains (pub.coms[e].get i[e].toNat))

def selProb (f : (scheme P).Others) : Rat := (scheme P).probOthers f do
  pure (← (scheme P).sel (← vec (bits 256) 1)).isSome

/-- `Q` guesses of a seed take `2Q` calls and distinguish with advantage about `Q / 2¹²⁸`, for all functions. -/
def SeedGuessing : Prop := ∀ P f (e : Fin P.tau) (gs : List K), gs.Nodup →
  selProb f * (gs.length / 2 ^ 128 - gs.length / 2 ^ 256) ≤ (scheme P).advZk f sim 1 (seedGuesser e gs) ∧
  Budget (seedGuesser e gs) 1 (2 * gs.length)

/-- The share of admissible vectors among all index vectors. -/
def share (P : Params) : Rat := Prog.prob do pure ((mask (P := P) (← vec (bits P.ell) P.tau)).cover ≤ tOpen P)

/-- The function that gives the indices is uniform on the strings of 544 bits that `sel` hashes. -/
def randomIndices (H : Hashes P) : Prog Sig.empty (Hashes P) := do
  let table ← vec (bits _) (2 ^ 544)
  pure fun
    | .xof6, x => if x.length = 544 then table.getD (ofBits 544 x).toNat 0 else H .xof6 x
    | t, x => H t x

/-- With random indices and an ideal cipher, the probability that `sel` tries more than `n` counters. For `n = 2³²` it fails. -/
def SelWork : Prop := ∀ P (H : Hashes P) R (n : Nat), n ≤ 2 ^ 32 →
  (randomIndices H).expect (fun H => icm fun E => (scheme P).probOthers ((cipherIn H).fns E) do
    pure ((← (scheme P).sel R).all (n ≤ ·.1.toNat))) ≤ (1 - share P / 2 ^ P.w) ^ n

/-- The verifier refuses a missing signature, a counter that fails the test on grinding bits, and indices whose opening
has more than `T_open` nodes. -/
def Refusals : Prop := ∀ P (F : (scheme P).Functions) pk μ,
  (scheme P).probWith F ((scheme P).check pk μ none) = 0 ∧
  ∀ (σ : Signature P) i, Yields (P := P) (fun q => F (.other q)) (Mqom.deriveChallenge σ.id σ.nonce) i →
    i.all (fun i => tOpen P < (mask i).cover) → (scheme P).probWith F ((scheme P).check pk μ (some σ)) = 0

/-- The calls of the key-only forger in `CompactPreBoundFast`. Each session expands the equations again. -/
def ForgerCalls : Prop := ∀ P (A : (compact P).PreForger) (q qc qp : Nat) pk, let S := compact P
  S.Bounded A q qp → (A pk).AtMost (PreQ.calls (Query.otherIn Call.counts)) qc →
  (S.nmaForger compactSim A pk).AtMost Query.isHash (q + 2 * qp) ∧
  (S.nmaForger compactSim A pk).AtMost (Query.otherIn Call.counts) (qc + qp * (genCalls P + nodeCalls P + (leafCount P - 1)))

/-- The hypothesis of `StringsFromMessages` holds for both kinds of tree. -/
def StringIgnored : Prop := ∀ P, (Mqom.scheme P).IgnoresString ∧ (scheme P).IgnoresString ∧ (compact P).IgnoresString

end Selection.MqomOne
