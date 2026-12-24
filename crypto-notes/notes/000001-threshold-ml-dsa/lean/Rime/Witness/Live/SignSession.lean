import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignRuns
noncomputable section
namespace Rime.Live.Sign
open Classical Function Common Finset Rime.Ctl
open Shared.Games Shared.GamesRime
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept floorRule sumTest
variable {G : Setting} {T : Signer G} {st : Ctl.Step T} {ρ : Room} {v : Handler T} {g : Group G} {a : Party G → Share G}
theorem Runs.append {L L' L'' l l'} (h : Runs st ρ v g a L l L') (h' : Runs st ρ v g a L' l' L'') : Runs st ρ v g a L (l ++ l') L'' := by
  induction h with
  | nil _ => exact h'
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ (ih h')
theorem Runs.phase (ms : List (Party G)) (n : ms.Nodup) (L k : Party G → T.Link) (x : Party G → T.Req) (r : ∀ i, Option (T.Rep (x i)))
    (o : Party G → List (Note G)) (h : ∀ i ∈ ms, (r i, k i, o i) ∈ (fixed v (st g (a i) ρ (x i) (L i))).support ∧ (o i).length ≤ 2) :
    ∃ L', Runs st ρ v g a L (ms.map fun i => ⟨i, x i, r i, o i⟩) L' ∧ (∀ i ∈ ms, L' i = k i) ∧ ∀ i ∉ ms, L' i = L i := by
  induction ms generalizing L with
  | nil => exact ⟨L, .nil L, by simp, fun _ _ => rfl⟩
  | cons i ms ih =>
    obtain ⟨hi, n⟩ := List.nodup_cons.1 n
    have ne (j) (hj : j ∈ ms) : j ≠ i := fun e => hi (e ▸ hj)
    obtain ⟨L', r', a', b'⟩ := ih n (update L i (k i)) fun j hj => by
      rw [update_of_ne (ne j hj)]; exact h j (List.mem_cons_of_mem _ hj)
    refine ⟨L', .cons (h i List.mem_cons_self).1 (h i List.mem_cons_self).2 r', fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [b' _ hi, update_self]
      · exact a' j hj
    · rw [List.mem_cons, not_or] at hj; rw [b' j hj.2, update_of_ne hj.1]
end Rime.Live.Sign
