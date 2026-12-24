import Rime.Mldsa87.Proof.Adaptive.MoveDefs
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} (cs : Finset (Fin ρ.n) × Fin ρ.n)

theorem inst_back (a : Run (setting ρ W)) : mvInst (W := recast W cs) (W.C, W.h) (mvInst cs a) = a := by cases a <;> rfl
theorem store_back (s : Store ρ W) : mvStore (W := recast W cs) (W.C, W.h) (mvStore cs s) = s := by
  obtain ⟨o, c, r⟩ := s
  simp only [mvStore, Option.map_map]
  congr 1
  funext u
  cases r u <;> rfl
theorem secret_back (z : Secret ρ W) : mvSecret (W := recast W cs) (W.C, W.h) (mvSecret cs z) = z := by
  obtain ⟨seed, coins, runs, procs⟩ := z
  simp only [mvSecret, List.map_map, Secret.mk.injEq, true_and]
  constructor
  · conv_rhs => rw [← List.map_id runs]
    refine List.map_congr_left fun y _ => ?_
    obtain ⟨m, a⟩ := y
    cases a with
    | none => rfl
    | some a => simp only [comp_apply, Option.map_some, inst_back]; rfl
  · conv_rhs => rw [← List.map_id procs]
    refine List.map_congr_left fun y _ => ?_
    obtain ⟨m, g, a, s⟩ := y
    simp only [comp_apply, store_back]; rfl
theorem secret_mv (s : Model.State ρ W) (c : List Bytes) (i : Fin ρ.n) :
    secret (mvState cs s) c i = mvSecret cs (secret s c i) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  simp only [secret, mvState, mvSecret, List.length_map, List.zip_map_right, List.filterMap_map, List.map_filterMap,
    Secret.mk.injEq, true_and]
  constructor
  · congr 1; funext y; obtain ⟨m, j, a⟩ := y; simp only [comp_apply, Prod.map]; split <;> rfl
  · congr 1; funext y; obtain ⟨m, g, a⟩ := y
    simp only [comp_apply, Prod.map, show (mvHeld cs a).i = a.i from rfl]; split <;> rfl
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
