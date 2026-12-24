import ExactSeeds.Joined.Witness.PartKeys
import ExactSeeds.Joined.Witness.WholeWins
/-! # Runs of the whole game among nine holders at the cap 16 -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Completes (GatedRate)
open SeedEngine.Setup.Witness.Serving (under_ok serves)
open GyreHelped.Links (Key Digest)
open Signing

/-- The set-up of `setUp` for the suite at the cap 16, and the deployment on which the runs are played. -/
abbrev lowSetUp {e} (Y : (lowSuite e).Keyring) (h₁ h₂ h₃) :=
  SeedEngine.Setup.Witness.Serving.under (lowSuite e).E Y.keying (0 : Fin 9) Key h₁ h₂ h₃
abbrev lowInstalled (e : Rho → Mat) (h₁ h₂ h₃) (F : Digest → (plainRing (lowSuite e) ⟨rfl, fun _ => rfl⟩).keying.Fn)
    (W : (lowSetUp (plainRing (lowSuite e) ⟨rfl, fun _ => rfl⟩) h₁ h₂ h₃).Wiring) : Installation (nine true) :=
  let Y := plainRing (lowSuite e) ⟨rfl, fun _ => rfl⟩
  ⟨_, lowSuite e, Y, lowSetUp Y h₁ h₂ h₃, serves (E := (lowSuite e).E) (K := Y.keying) (j₀ := (0 : Fin 9)) (h₁ := h₁) (h₂ := h₂)
    (h₃ := h₃) (Fintype.equivFinOfCardEq card_key), F, W⟩
theorem lowInstalled_fits (e h₁ h₂ h₃ F W) : (lowInstalled e h₁ h₂ h₃ F W).Fits e ∅ (q ^ 11) 0 0 :=
  ⟨under_ok (E := (lowSuite e).E) (by decide : 4 + 2 ≤ Fintype.card (Fin 9)) fun _ h => (notMem_empty _ h).elim, (low_full e).2.1,
    lowered_ok.2, lowered_ok.1, plainRing_reads _ _ (Prep.Key.Design.program (Keygen.order _ _))
      (fun A => Prep.Design.program (order _ false 0)) ⟨rfl, fun _ => rfl⟩⟩
theorem onLow {ψ : ∀ {Γ : Profile} (I : Installation Γ), I.P.Terms → (I.P.H → I.P.Id) → Prop}
    (h : ∀ e h₁ h₂ h₃ F W, ψ (lowInstalled e h₁ h₂ h₃ F W) () id) : OnNine @ψ :=
  ⟨nine true, ⟨rfl, rfl, rfl, rfl⟩, fun e => ⟨_, lowSuite e, plainRing (lowSuite e) ⟨rfl, fun _ => rfl⟩,
    lowSetUp _ (fun _ => 0) (fun _ => 0) fun _ => 0, low_full e, Fintype.card_fin _, card_key, card_digest, Fintype.card_fin 9,
    Fintype.card_fin 9, fun h₁ h₂ h₃ => ⟨_, (), id, fun F W => ⟨lowInstalled_fits e h₁ h₂ h₃ F W, h e h₁ h₂ h₃ F W⟩⟩⟩⟩

section Blind
variable {Γ : Profile} {G : Shares.Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H}
theorem begun_blind (msg) : (Begun C msg : S.Test _).Blind := blind_of (kid := Prod.fst) (ψ := fun (a : S.Kid × Bytes × Sig) m u =>
  a.2.1 = msg ∧ Stored C a m (fun _ => .start _) ∧ u.Signed C msg) fun _ _ _ _ _ => id
theorem answered_blind (msg) : (Answered H C msg : S.Test _).Blind := blind_of (kid := Prod.fst) (ψ := fun (a : S.Kid × Bytes × Sig) m u =>
  a.2.1 = msg ∧ (Stored C a m (fun _ => .start _) ∧ u.Signed C a.2.1 ∧ u.GivenOn H C a.1.pk (fun i => (m.keys i a.1).getD 0) a.2.1 a.2.2 ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of a.1.pk.1 a.1.pk.2) a.2.1 a.2.2 = pure True ∨
    Stored C a m (fun _ => .start _) ∧ Odd H a.1 msg)) fun _ _ _ _ _ => id
end Blind

variable (h : SignsInTurn) (gr : GatedRate) (tr : Transfers)
include h gr tr
theorem low_played (e h₁ h₂ h₃ F W H msg U) {m g n : ℕ} (one : 1 ≤ g) (le : g ≤ m) (hm : m ≤ 16) (pos : 1 ≤ n) (all : n * m ≤ 32) :
    let I := lowInstalled e h₁ h₂ h₃ F W
    ∃ B : (I.under ∅ U).S.Forger, Suite.Keeps B fewKeys fewUnder ∧ InTurn B H (I.holders ∅) msg 32 m g n ∧ ∀ c₀,
      Attacker.Keeps (afterSetUp _ (I.under ∅ U).T (I.under ∅ U).W () id c₀ B) fewKeys fewUnder 0 ∧
      1 - 1 / 2 ^ 60 - 81 * I.W.κ.failure ≤ I.meanChance U H () id c₀ B (Begun (S := (I.under ∅ U).S) (I.holders ∅) msg) ∧
      Completes.rate 0.132 m g n - 81 * I.W.κ.failure ≤ I.meanChance U H () id c₀ B (Answered (S := (I.under ∅ U).S) H (I.holders ∅) msg) := by
  intro I
  have none := holders_empty I
  have any κ k := low_leads e (H := H) (msg := msg) (U := U) (κ' := κ) (k := k) h gr one le hm pos all none
  have keeps := low_keeps (g := g) (U := U) e H msg 0 (none.le.trans (empty_subset _)) (one.trans le) all
  refine ⟨_, keeps .., low_turns e (lead := 0) one le hm pos all, fun c₀ => ⟨afterSetUp_keeps (keeps ..), ?_, ?_⟩⟩
  · exact (after_le I U tr (lowInstalled_fits ..) ⟨Fintype.card_fin 9, Fintype.card_fin 9⟩ H trivial injective_id _ (begun_blind msg)
      (fun a b => (any _ _ a b).1) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Begun C msg)) none.symm)
  · exact (after_le I U tr (lowInstalled_fits ..) ⟨Fintype.card_fin 9, Fintype.card_fin 9⟩ H trivial injective_id _ (answered_blind msg)
      (fun a b => (any _ _ a b).2) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Answered H C msg)) none.symm)
theorem wholeSignsPart_of : WholeSignsPart := onLow fun e h₁ h₂ h₃ F W =>
  ⟨low_cap e, fun H msg U _ _ _ one le hm pos all => low_played h gr tr e h₁ h₂ h₃ F W H msg U one le hm pos all⟩
theorem wholeIssuesPart_of : WholeIssuesPart := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨A, light, r, fun z => by simpa [light_ball] using congrFun z 0, onLow fun e h₁ h₂ h₃ F W => ⟨low_cap e, fun same H one msg U => ?_⟩⟩
  let I := lowInstalled e h₁ h₂ h₃ F W
  have never (kid) : ¬ Odd (S := (I.under ∅ U).S) H kid msg := by
    rintro (n | ⟨mu, -, c⟩)
    · exact n ((same kid.2.1).symm ▸ r :)
    · rw [calm_of one] at c; norm_num at c
  refine ⟨never, fun m g n a le hm pos all => ?_⟩
  obtain ⟨B, keeps, run, each⟩ := low_played h gr tr e h₁ h₂ h₃ F W H msg U a le hm pos all
  have test : Answered (S := (I.under ∅ U).S) H (I.holders ∅) msg =
      fun a r st => a.2.1 = msg ∧ Issued (S := (I.under ∅ U).S) H (I.holders ∅) a r st :=
    funext₃ fun a r st => propext (and_congr_right fun _ => or_iff_left fun c => never a.1 c.2)
  exact ⟨B, keeps, run, fun c₀ => ⟨(each c₀).1, (each c₀).2.2.trans_eq (congrArg (I.meanChance U H () id c₀ B) test)⟩⟩
end ExactSeeds.Joined.Witness
