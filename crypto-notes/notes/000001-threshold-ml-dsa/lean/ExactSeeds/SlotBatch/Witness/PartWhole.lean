import ExactSeeds.SlotBatch.Witness.PartKeys
import ExactSeeds.SlotBatch.Witness.PlayedWhole
/-! # Runs of the whole game among 25 holders, at the cap of 16 on runs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Part
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open Completes (rate)
open SeedEngine.Setup.Witness.Serving (under_ok serves)
open GyreHelped.Links (Key Digest)
open ExactSeeds.Joined.Witness.Signing (light light_ball calm_of)
open SlotBatch.Witness SlotBatch.Witness.Join Signing
set_option maxRecDepth 4000

/-- The set-up, as for the deployment with the larger cap. -/
abbrev lowSetUp {z expandA} (Y : (lowSuite z expandA).Keyring) (h₁ h₂ h₃) :=
  SeedEngine.Setup.Witness.Serving.under (lowSuite z expandA).E Y.keying (0 : Fin 25) Key h₁ h₂ h₃
/-- The deployment at the cap 16. -/
abbrev lowInstalled (z : Choice) (e : Rho → Mat) (h₁ h₂ h₃) (F : Digest → (plainRing (lowSuite z e) ⟨rfl, fun _ => rfl⟩).keying.Fn)
    (W : (lowSetUp (plainRing (lowSuite z e) ⟨rfl, fun _ => rfl⟩) h₁ h₂ h₃).Wiring) : Installation (profile z.lever) :=
  let Y := plainRing (lowSuite z e) ⟨rfl, fun _ => rfl⟩
  ⟨_, lowSuite z e, Y, lowSetUp Y h₁ h₂ h₃, serves (E := (lowSuite z e).E) (K := Y.keying) (j₀ := (0 : Fin 25)) (h₁ := h₁) (h₂ := h₂)
    (h₃ := h₃) (Fintype.equivFinOfCardEq card_key), F, W⟩
theorem lowInstalled_fits (z e h₁ h₂ h₃ F W) : (lowInstalled z e h₁ h₂ h₃ F W).Fits e ∅ (Engine.least z.brief) 0 0 := by
  have met := (calm_full z e).2.1
  have fits := engine_fits nobody z.lever z.brief
  have spare := (fits.engine.packs .two (.top 0 0) ⟨rfl, nofun⟩).1
  refine ⟨under_ok (E := (lowSuite z e).E) (by decide : 8 + 2 ≤ Fintype.card (Fin 25)) fun B h => ?_, Lowered.suite_fits 16 met.fits,
    fun A => Lowered.setup_fits 16 (met.batches A).fits.1, Lowered.engine_fits 16 fits, plainRing_reads _ _ (calmPlan z e).prog
      (fun A => Prep.Design.program (session nobody z.lever z.brief A []).y) met.family.1 met.family.2⟩
  exact le_of_le_of_eq (by rw [(runs_met nobody z.lever z.brief).slots.1]; decide) (spare.keys B ((met.family.1 B).2 (map_refl.symm ▸ h))).symm
theorem onWideAtCap {ψ : ∀ {Γ : Profile} (I : Installation Γ), I.P.Terms → (I.P.H → I.P.Id) → Prop}
    (h : ∀ z e h₁ h₂ h₃ F W, ψ (lowInstalled z e h₁ h₂ h₃ F W) () id) : OnWideAtCap @ψ := fun lever brief again =>
  let z : Choice := ⟨lever, brief, again⟩
  ⟨profile lever, Join.wide lever, fun e => ⟨_, calm z e, plainRing (lowSuite z e) ⟨rfl, fun _ => rfl⟩,
    lowSetUp _ (fun _ => 0) (fun _ => 0) fun _ => 0, low_suite z e, Fintype.card_fin _, card_key, card_digest,
    Fintype.card_fin 25, Fintype.card_fin 25, fun h₁ h₂ h₃ => ⟨_, (), id, fun F W =>
      ⟨lowInstalled_fits z e h₁ h₂ h₃ F W, h z e h₁ h₂ h₃ F W⟩⟩⟩⟩

theorem begun_blind {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {C : Finset G.H} (msg) : (Begun C msg : S.Test _).Blind :=
  blind_of (kid := Prod.fst) (ψ := fun (a : S.Kid × Bytes × Sig) m u =>
    a.2.1 = msg ∧ Stored C a m (fun _ => .start _) ∧ u.Signed C msg) fun _ _ _ _ _ => id
variable (h : SignsInTurn) (tr : Transfers)
include h tr
theorem whole_run (z e h₁ h₂ h₃ F W H msg U) {m g t : ℕ} (hg : 1 ≤ g) (gm : g ≤ m) (hm : m ≤ 16) (one : 1 ≤ t) (ht : t * m ≤ 36) :
    let I := lowInstalled z e h₁ h₂ h₃ F W
    ∃ B : (I.under ∅ U).S.Forger, Suite.Keeps B fewKeys fewUnder ∧ InTurn B H (I.holders ∅) msg 36 m g t ∧ ∀ c₀,
      Attacker.Keeps (afterSetUp _ (I.under ∅ U).T (I.under ∅ U).W () id c₀ B) fewKeys fewUnder 0 ∧
      1 - 1 / 2 ^ 60 - 625 * I.W.κ.failure ≤ I.meanChance U H () id c₀ B (Begun (S := (I.under ∅ U).S) (I.holders ∅) msg) ∧
      rate 0.132 m g t - 625 * I.W.κ.failure ≤ I.meanChance U H () id c₀ B (Answered (S := (I.under ∅ U).S) H (I.holders ∅) msg) := by
  intro I
  have none := holders_empty I
  have any κ k := lowLeads_any z e H msg (U := U) (κ' := κ) (k := k) h hg gm hm one ht none
  have keeps := lowLeads_keeps z e H msg 0 (g := g) (none.le.trans (empty_subset U.1)) ht (hg.trans gm)
  refine ⟨_, keeps .., lowLeads_turns z e H msg 0 hg gm hm one ht, fun c₀ => ⟨afterSetUp_keeps (keeps ..), ?_, ?_⟩⟩
  · exact (after_le I U tr (lowInstalled_fits ..) ⟨Fintype.card_fin 25, Fintype.card_fin 25⟩ H trivial injective_id _ (begun_blind msg)
      (fun a b => (any _ _ a b).1) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Begun C msg)) none.symm)
  · exact (after_le I U tr (lowInstalled_fits ..) ⟨Fintype.card_fin 25, Fintype.card_fin 25⟩ H trivial injective_id _ (answered_blind msg)
      (fun a b => (any _ _ a b).2) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Answered H C msg)) none.symm)
theorem wholeSignsPart_of : WholeSignsPart := onWideAtCap fun z e h₁ h₂ h₃ F W H msg U _ _ _ hg gm hm one ht =>
  whole_run h tr z e h₁ h₂ h₃ F W H msg U hg gm hm one ht
theorem wholeIssuesPart_of : WholeIssuesPart := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨A, light, r, fun z => by simpa [light_ball] using congrFun z 0, onWideAtCap fun z e h₁ h₂ h₃ F W same H short msg U => ?_⟩
  let I := lowInstalled z e h₁ h₂ h₃ F W
  have never (kid) : ¬ Odd (S := (I.under ∅ U).S) H kid msg := by
    rintro (n | ⟨mu, -, c⟩)
    · exact n ((same kid.2.1).symm ▸ r :)
    · rw [calm_of short] at c; norm_num at c
  refine ⟨never, fun m g t hg gm hm one ht => ?_⟩
  obtain ⟨B, keeps, runs, all⟩ := whole_run h tr z e h₁ h₂ h₃ F W H msg U hg gm hm one ht
  have test : Answered (S := (I.under ∅ U).S) H (I.holders ∅) msg =
      fun a r st => a.2.1 = msg ∧ Issued (S := (I.under ∅ U).S) H (I.holders ∅) a r st :=
    funext₃ fun a r st => propext (and_congr_right fun _ => or_iff_left fun c => never a.1 c.2)
  exact ⟨B, keeps, runs, fun c₀ => ⟨(all c₀).1, (all c₀).2.2.trans_eq (congrArg (I.meanChance U H () id c₀ B) test)⟩⟩
end ExactSeeds.SlotBatch.Joined.Witness.Part
