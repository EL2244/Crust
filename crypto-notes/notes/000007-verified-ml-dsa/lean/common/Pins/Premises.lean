import Pins.Honest
import Runs.End
/-! The premises of the claims on single calls hold together. -/
namespace MlDsa.Witness
open Skel Lang Processor Signer
open OnProgram (entry)

attribute [local irreducible] Fips.keyGen Spec.sign PPf.signO in
theorem premises :
    (∀ i, ∃ P : Entry → List Nat → Place, ∀ e ins, Fit e ins → (∀ b ∈ ins, b.length ≤ 2 ^ 32) → (∀ O, .fault ∉ trace O (entry e) ins) ∧
      ∃ s, ∀ junk ideal, ((signer entry i).call entry e (P e (ins.map (·.length))) ins junk ideal).Ready s ins) ∧
    (∀ i pk M σ, (∀ b ∈ [pk, M, σ], IsBytes b ∧ b.length ≤ 2 ^ 32) → ∃ P s, ∀ junk ideal,
      ((signer (fun _ : Unit => PCode.verify) i).call (fun _ => PCode.verify) () P [pk, M, σ, []] junk ideal).Ready s [pk, M, σ, []]) ∧
    ∀ O O' ξ ξ' pk pk' sk sk', Gives O (Fips.keyGen ξ) (some (pk, sk)) → Gives O' (Fips.keyGen ξ') (some (pk', sk')) → sk.take 32 = sk'.take 32 →
      ∀ ext M r r', ∃ l, Gives zero (Spec.exec (.sign false ext) [[], M, sk, r]) l ∧ Gives zero (Spec.exec (.sign false ext) [[], M, sk', r']) l := by
  refine ⟨fun i => ?_, fun i pk M σ h => ?_, fun _ _ _ _ _ _ _ _ h h' e ext M r r' =>
    ⟨_, PPf.gives_sign zero false ext _ M r, by rw [alike h h' e ext M r r']; exact PPf.gives_sign zero false ext _ M r'⟩⟩
  · obtain ⟨H, ok⟩ := (Free.carried i).2.2.2.1
    refine ⟨H.place, fun e ins f l => ?_⟩
    have n : ∀ O, Ev.fault ∉ trace O (entry e) ins := fun O m => OnProgram.no_fault O f (List.mem_filter.2 ⟨m, rfl⟩)
    have r := ok e ins (fun b m => ⟨l b m, OnProgram.fit_bytes f b m⟩) (by
      cases e with
      | keygen => obtain ⟨ξ, rfl, a, -⟩ := f; simp only [List.map_cons, List.map_nil, a]; rfl
      | sign q x => obtain ⟨M, sk, rnd, rfl, -, -, -, a, -⟩ := f; simp only [List.map_cons, List.map_nil, a]; cases q <;> cases x <;> rfl)
    exact ⟨n, _, fun _ _ => { r with }⟩
  · obtain ⟨H, ok⟩ := (Free.verifier i).2.2.2.1
    have r := ok () [pk, M, σ, []] (by
      simp only [List.forall_mem_cons] at h ⊢
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, ⟨Nat.zero_le _, nofun⟩, nofun⟩) rfl
    exact ⟨_, _, fun _ _ => { r with }⟩
end MlDsa.Witness
