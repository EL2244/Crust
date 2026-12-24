import LowerBounds.Rounds.Proof.OneOracleLists
import LowerBounds.Rounds.Proof.OneOracleTools
/-! The coalition's lister of the family lists the point of each session that a host of the coalition queries in a
useful step, below the triangles: the event of `one_oracle_lists` is within `Whole.ends`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]


namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D f : ℕ)

theorem session_tr_eq (M : Str 64) (acts : ℕ → Fin n → Prop) (st : Fin n → St) (R : Input ℓ → Answer nb) :
    (S.session M acts st D).tr R = (S.net.session M acts st D).tr R := by
  simp [session, Network.session, Tree.tr_map]

variable [Fintype Ω]

omit [Inhabited St] [Fintype Ω] in
/-- The order of chances, across two ways of enumerating the finite type. -/
theorem _root_.LowerBounds.Rounds.pr_mono_inst {α : Type} (i j : Fintype α) {E F : α → Prop} (h : ∀ x, E x → F x) :
    @pr α i E ≤ @pr α j F := (pr_inst i j E).le.trans (pr_mono h)

/-- **Listing.** Below the triangles through an honest host and a host of `F`, a session whose point a host of `F`
queries in a useful step ends on the list of the coalition of the coordinator and `F`. -/
theorem fam_listing (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb)
    (F : Finset (Fin n)) (hF : F ∈ S.sets f)
    (htri : ∀ j g, S.outside F j → g ∈ F → D < S.net.triangle j g) :
    pr (fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2) ≤
      Whole.ends (S.famΛ b c₀ hℓ hnb hB r F hF) T := by
  unfold Whole.ends
  refine pr_mono_inst _ _ ?_
  rintro ⟨μ, ω, H⟩ ⟨σ, w, hrun, hl, hmv, e, he, heF, hp⟩
  have hs : ((famA b c₀ hB r F).setup ω).run (uncurry H) = S.famSetup r ω H := run_expose _ _ _
  have hsess : ((famA b c₀ hB r F).session (S.famSetup r ω H) μ).run (uncurry H) = some σ := by
    simp only [famA, Tree.run_relabel, comp_id]
    rw [run_expose]; exact hrun
  dsimp only
  rw [hs]
  refine ⟨w, by rw [hsess]; exact hl, ?_, ?_⟩
  · rw [hsess]
    obtain ⟨π, h1, h2⟩ := hmv
    exact ⟨π, σ.1, σ.2, rfl, h1, h2⟩
  · -- the querier's step is clean, so the coalition's run lists the point
    have hq : (e.1, e.2) ∈ (S.net.session (r.2 μ) (fun r' h => S.net.Useful D r' h ∧ S.net.Clean (S.outside F) r' h)
        (fun h => if S.outside F h then default else (S.famSetup r ω H).1.2 h) D).tr (S.famO r ω μ H) := by
      refine (light_cone_proof n Unit Unit St Msg (Str 64) (Input ℓ) (Answer nb) Unit Unit S.net D (S.outside F) e.2
        (r.2 μ) (S.famSetup r ω H).1.2 (S.famO r ω μ H)).2 (fun j hj => htri j e.2 hj heF) e.1 ?_
      rw [← session_tr_eq]; exact he
    obtain ⟨π, hπ, -⟩ := hmv
    change (w, H μ w) ∈ (expose (famTable r (S.view F (S.famSetup r ω H).1).1 μ)
      (S.rawList T D F (S.view F (S.famSetup r ω H).1) (r.2 μ) μ)).run (uncurry H)
    rw [run_expose, rawList_run]
    refine List.mem_filterMap.2 ⟨e, ?_, ?_⟩
    · rw [session_tr_eq]; exact hq
    · simp only [hp, Option.bind_some]
      rw [if_pos (by refine ⟨?_, heF, ?_⟩ <;> simp [hπ])]
      simp only [merge, hp, Option.some.injEq, Prod.mk.injEq, true_and]
      exact first_splice _ _ (by omega)

end Signer
end LowerBounds.Rounds
