import Refine.Serac.Proof.Honest.Top
import Refine.Serac.Proof.Honest.Tags
/-! # The first four parts of Cancels -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (block deg)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Fips204 (Rq ntt)

/-- The replies to the top and to a stage, D and the private sums. -/
theorem sums_cancel : ∀ g S sh layer, Team g S sh layer → ∀ (d : Bytes), let p := g.profile
  (∀ (a : ℕ → attempts.Attempt) answers, (∀ j ∈ members S, FitAttempt p (a j)) →
    Rising S (fun j => topMessage (sh j) (layer j) S d (a j)) (fun _ => []) answers →
    topReply p S answers = (blocks p S).flatMap fun x => le (topBytes p x) (xorOver S x.2.2 fun j => topBits (sh j) (a j) x)) ∧
  (∀ s (rest : ℕ → List Fq) (b more : ℕ → Bytes) answers, s < stages p → (∀ j ∈ members S, (rest j).length = block p.cores) →
    (∀ j ∈ members S, stageMessage (sh j) (layer j) S d s (rest j) = some (b j)) → Rising S b more answers →
    stageReply p S answers = some (pack 23 ((blocks p S).flatMap fun x => (List.range x.2.1).map fun k =>
      (sumOver x.2.2 fun j => weight pointQ 0 x.2.2 j * (rest j)[x.1 + k]!).val))) ∧
  (∀ (point : ℕ → Fp) (b m more : ℕ → Bytes) answers, (∀ j ∈ members S, (b j).length = stageEnd p S j) →
    (∀ j ∈ members S, maskMessage (sh j) (layer j) S d (point j) = some (m j)) → Rising S (fun j => b j ++ m j) more answers →
    maskReply p S answers = some (pack 49 [(sumOver S fun j => weight pointP 0 S j * point j).val])) ∧
  (∀ (c : Rq) (a : ℕ → attempts.Attempt) (b : ℕ → Bytes) (own : ℕ → F × K) (t : ℕ → Bytes) answers, p.kind = .First →
    (∀ j ∈ members S, FitAttempt p (a j) ∧ (b j).length = stageEnd p S j + 7) →
    (∀ j ∈ members S, tagsMessage (sh j) (layer j) S d c (a j) = some (t j, own j)) → Rising S (fun j => b j ++ t j) (fun _ => []) answers →
    ∃ sums : ℕ → F × K, tagReplies p S answers = some ((listed S).map fun v => fBytes (sums v).1 ++ kBytes (sums v).2) ∧ ∀ v ∈ members S,
      let i := (listed S).idxOf v
      own v + sums v = (sumOver S (fun j => (elF (a j).zeta.val[i]!.1 + dot (elsF (((sh j).sigmas.val.drop (256 * v)).take 256))
          ((ntt c).toList.map inF)) * inF (weight pointQ 0 S j)) + elF (a v).shown.1,
        sumOver S (fun j => elK (a j).zeta.val[i]!.2 * weight (pointE (deg p.cores)) 0 S j) + elK (a v).shown.2)) :=
  fun _ _ _ _ h d => ⟨fun a answers _ ha => top_cancels h d a answers ha,
    fun s rest b more answers _ hr hb ha => stage_cancels h d s rest b more answers hr hb ha,
    fun point b m more answers hb hm ha => mask_cancels h d point b m more answers hb hm ha,
    fun c a b own t answers first fit sent ha => tags_cancel h d c a b own t answers first fit sent ha⟩

end Refine.Serac.Proof.Honest
