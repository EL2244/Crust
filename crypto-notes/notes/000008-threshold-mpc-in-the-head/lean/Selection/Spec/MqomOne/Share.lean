import Selection.Spec.Search
import Selection.Spec.MqomOne.Meaning
/-! # The share of admissible index vectors, and the failure of `sel` -/
namespace Selection.MqomOne
open Faest Selection.Mqom
open Faest.Prog hiding pure bind

def ShareBound : Prop := 0.3 ≤ share .fast ∧ 0.32 ≤ share .short ∧ 0.0096 ≤ share .shorterOt

/-- The values at distinct strings of 544 bits are independent and uniform, and all other values are those of `H`. -/
def RandomIndicesUniform : Prop := ∀ P (H : Hashes P),
  (∀ n (xs : Fin n → BitVec 544), (∀ j k, xs j = xs k → j = k) →
    Selection.SameLaw (do let H' ← randomIndices H; pure (Vector.ofFn fun j => H' .xof6 (toBits (xs j)))) (vec (bits _) n)) ∧
  Seeds.Always (fun H' => ∀ t x, t ≠ .xof6 ∨ x.length ≠ 544 → H' t x = H t x) (randomIndices H)

/-- The three sets with one tree, with random indices and an ideal cipher. -/
def Signs : Prop := ∀ P ∈ [Params.fast, .short, .shorterOt], ∀ H : Hashes P,
  (scheme P).RarelyFails (do pure ((cipherIn (← randomIndices H)).fns (← idealCipher 128 128))) (1 / 2 ^ 1000)

end Selection.MqomOne
