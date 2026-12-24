import LowerBounds.Copies.Statement.Twin
import LowerBounds.Copies.Proof.Net
import LowerBounds.Copies.Proof.Prob
import LowerBounds.Copies.Proof.Nonce
/-! # Proof that twin runs give the key -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Finset
open scoped ENNReal

theorem both_map {α β γ δ : Type} (p : PMF α) (p' : PMF β) (f : α → γ) (g : β → δ) :
    (both p p').map (Prod.map f g) = both (p.map f) (p'.map g) := by
  simp only [both, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl

theorem twin : Twin := by
  intro Ω K ι W St In Out ℓ n S π B quiet i j hij hk hi hj
  rw [Prepared.win, Prepared.clash, ← mean_add]
  refine mean_mono fun ω _ => ?_
  set P := S.lone π B quiet n i ω with hP
  set P' := S.lone π B quiet n j ω with hP'
  let E : Set (Option (Response ℓ) × Option (Response ℓ)) := {r | ∃ c z c' z', r.1 = some (c, z) ∧
    r.2 = some (c', z') ∧ extractMod c c' z z' = fun m => (S.key ω m : ℚ)}
  have h1 := congrArg (PMF.map (Prod.map (fun v => S.read (S.record ω) i v.2) fun v => S.read (S.record ω) j v.2))
    (independent _ _ _ _ _ S.net π (B (S.record ω)) quiet (S.first ω) n i j hij)
  rw [both_map, PMF.map_comp, PMF.map_comp, PMF.map_comp] at h1
  have h2 := congrArg (fun p => p.toOuterMeasure E) h1
  simp only [PMF.toOuterMeasure_map_apply] at h2
  refine le_trans ?_ (add_le_add_left (le_of_eq h2.symm) _)
  change _ ≤ (both P P').toOuterMeasure E + (both P P').toOuterMeasure _
  rw [both, prob_bind, prob_bind, mul_comm, prob_eq P, ← mean_mul, ← mean_add]
  refine mean_mono fun a ha => ?_
  rcases a with _ | ⟨c, z⟩
  · simp [ind]
  · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    simp only [ind, Set.mem_ofPred_eq, Option.isSome_some, if_true, mul_one]
    rw [prob_eq, prob_eq, prob_eq, ← mean_add]
    refine mean_mono fun b hb => ?_
    rcases b with _ | ⟨c', z'⟩
    · simp [ind]
    · by_cases hc : c = c'
      · exact le_add_left (ind_mono fun _ => ⟨c, z, z', hc ▸ rfl⟩)
      · obtain ⟨w, rfl⟩ := hi ω c z ha
        obtain ⟨w', rfl⟩ := hj ω c' z' hb
        exact le_add_right (ind_mono fun _ => ⟨_, _, _, _, rfl, rfl, nonceShort _ _ _ _ _ hc w w' (hk ω)⟩)
end LowerBounds.Copies
