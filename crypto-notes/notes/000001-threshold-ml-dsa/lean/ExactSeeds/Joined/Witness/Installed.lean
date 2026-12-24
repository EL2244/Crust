import ExactSeeds.Joined.Witness.Whole
import ExactSeeds.Joined.Witness.Deployed
import ExactSeeds.Joined.Proof.Moved
/-! # One deployment of the whole protocol among nine holders -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common

/-- Each set of at most `f` holders is the set of holders among some parties of the set-up, and it lies in a set of `f`. -/
theorem each_set {Γ : Profile} (I : Installation Γ) (C : Finset I.G.H) (few : #C ≤ Γ.f) :
    ∃ (D : Finset I.P.H) (U : SeedEngine.Sets I.G.H Γ.f), I.holders D = C ∧ C ⊆ U.1 := by
  obtain ⟨V, sub, card⟩ := exists_superset_card_eq few (I.G.plus.2.symm.trans_le (card_le_univ _))
  refine ⟨C.map (I.S.holder.toEmbedding.trans I.T.same), ⟨V, card⟩, Finset.ext fun j => ?_, sub⟩
  exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (mem_map' (I.S.holder.toEmbedding.trans I.T.same))
/-- **One deployment of the whole protocol meets the premises,** among nine holders with `f = 4`, for each function in place of ExpandA, at
the ring sizes of the design and with keys of 256 bits. Under each pair of sets an input names a run of key generation. The KEM is a
toy that hides nothing, the keyed functions and the hashes are constant, the statement fixes no size of the set-up, and no run on
these data is shown. `Joined.Statement.Played` has sizes and a run on exact values. -/
theorem installed_met (expandA : Rho → Mat) : ∃ I : Installation (nine true), I.Fits expandA ∅ (q ^ 11) (1 / 2 ^ 300) 0 ∧
    (∀ τ, I.T.fits τ) ∧ Fintype.card I.Y.Key = 2 ^ 256 ∧ I.S.E.Paired 256 ∧ I.S.E.Rings 256 I.S.X.used ∧
    (∀ n, Capped n → Sized I.S.J 256 n) ∧ (∀ D U, ∃ x, (I.under D U).S.X.parse x ≠ none) ∧
    ∀ C : Finset (Fin 9), #C ≤ 4 → ∃ D U, I.holders D = C ∧ (I.under D U).Fits expandA C (q ^ 11) (1 / 2 ^ 300) 0 := by
  let S := suite true ∅ ⟨{0, 1, 2, 3}, by decide⟩ (empty_subset _) expandA
  let Y := bitRing S ⟨rfl, fun _ => rfl⟩
  obtain ⟨P, ok, T, all⟩ := SeedEngine.Setup.Witness.Serving.exists_serves S.E Y.keying (by decide : 4 + 2 ≤ Fintype.card (Fin 9))
    (fun _ h => (notMem_empty _ h).elim) GyreHelped.Links.Key
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]))
  let I : Installation (nine true) := ⟨_, S, Y, P, T, fun _ _ => Classical.arbitrary _,
    SeedEngine.Setup.Witness.toy P fun _ z => (SeedEngine.Setup.Setting.Label.some P z).some⟩
  have fits : I.Fits expandA ∅ (q ^ 11) (1 / 2 ^ 300) 0 := ⟨ok, suite_fits .., fun _ => setup_fits .., runs_fits ..,
    bitRing_reads _ _ (Prep.Key.Design.program (Keygen.order _ _)) (fun A => Prep.Design.program (order _ false 0))
      ⟨rfl, fun _ => rfl⟩⟩
  refine ⟨I, fits, all, Fintype.card_fin _, (suite_rings ..).1, (suite_rings ..).2, (deployed_met true).2.1,
    fun D U => ⟨fun _ => 0, Option.some_ne_none _⟩, fun C few => ?_⟩
  obtain ⟨D, U, rfl, sub⟩ := each_set I C few
  exact ⟨D, U, rfl, (Proof.wholeDeploys expandA _ I _ _ _ fits D U sub).1⟩
end ExactSeeds.Joined.Witness
