import Refine.SeedEngine.Statement.HonestWide
/-! # Pads cancel in all rings -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- **Pads cancel,** also modulo 2^n, P and the large prime. Let all targets send round r on the same view, and let each part read back from its bytes.
Then all messages have their lengths, each holds its bundles modulo 2^n after those of bits and residues, and the padded parts of a place
that is neither packed nor cut add up to the sum of the parts. -/
def PadsWide : Prop := ∀ P setup seed k r g (x y : ℕ → Party) (m : ℕ → Bytes), Plain P → Agree P.terms setup seed k → 1 ≤ r → r ≤ rounds P →
  (∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).me = j ∧ (x j).done + 1 = r ∧ (x j).g = g ∧ (x j).round (k j) = .ok (.ok (m j), y j) ∧
    ∀ p ∈ (x j).mine, let s := step P p
      decode s.ring s.count.val (encode (deg P) s.ring ((x j).part p)) = some ((x j).part p)) →
  let M := (allTargets P).map m
  (∀ v ∈ ranks P, M[v]!.length = sentBy P r (holder P v) (places P r)) ∧
  (∀ j ∈ allTargets P, ∃ a b, a.length = bundledFirst P r ∧ m j = a ++ ringBundleBytes (k j) P (x j).mem r g ++ b) ∧
  ∀ i < (places P r).length, let s := step P (places P r)[i]!; s.packed = none → (∀ c, s.kind ≠ .Cut c) →
    sumOf s.ring s.count.val ((sendersOf P s).map (partIn P r M i)) = some (partSum P x (places P r)[i]!)

end Refine.SeedEngine.Batch
