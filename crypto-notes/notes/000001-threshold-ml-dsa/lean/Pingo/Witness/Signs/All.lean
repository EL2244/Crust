import Pingo.Witness.Signs.Reached
import Pingo.Witness.Signs.Lax
import Pingo.Witness.Signs.Excused
import Pingo.Witness.Signs.Coded

/-! # Pingo: the game with the engine signs, and its controls

With all parties honest, the coordinator of `Signs/Coordinator` reaches a valid signature under a key that is not zero, within named counts under the caps.
Its output is no win against the signers of the protocol. With its approvals sent as messages it wins the broken games of `Signs/Lax`.

**Limits.** The chances are only shown to be above zero. The proved path needs one matrix, a small key, one string under twist, chosen seeds and draws, and chosen
answers of the hash and the chain. So a guess meets such a goal too, no rate of signing follows, and no bound is shown to fail for the broken signer.
No clause here ties the responses to the key, and shares that miss the key meet the goal too. `Signs/Tied` adds the clause. On a ramp the test on the nonces alone still takes off
the fraction. The families with the printed strings on stock pieces and on coverings have no witness here. Seeds, the matrix, the dealer's draws and the masks are ideal, as in the claims. -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Common Common.Threshold Pingo.Honest Pingo.Honest.Keyed
open Pingo.Coin (Row rows)
variable {Γ : Family}

/-- What is shown of a job, with no corrupt party. -/
def Shown (κ : Arith Γ) (J : Job Γ) : Prop :=
  let M : Model (whole κ) := .static fun _ => Γ.row.f; let M' : Model (lax κ) := .static fun _ => Γ.row.f; let N := counts J
  0 < M.adv κ.rom ∅ (needed κ J) (network κ J) ∧ N.Covers (network κ J) ∧ N.Covers (signer κ J) ∧
  N.relayed.Capped Γ.row.T Γ.row.active ∧ N.relayed.Capped (Γ.row.T - Γ.row.f) (min Γ.row.active (Γ.row.T - Γ.row.f)) ∧
  (κ.forgery ∅ (signer κ J) = 0 ∧ Contents.wholeForgery Γ κ ∅ (signer κ J) = 0 ∧ Refused.strictWhole κ ∅ (signer κ J) = 0) ∧
  0 < M'.adv κ.rom ∅ (M'.unapproved 4) (thief κ J) ∧ 0 < κ.rom.Pr (Contents.game (lax κ) plainly shown ∅ (thief κ J)) ∧
  0 < κ.rom.Pr (Refused.game (lax κ) plainly shown ∅ (thief κ J))
/-- It holds for each field that fits, signer set and message, with one block of one attempt, and there are such fields and sets. -/
def Served (Γ : Family) (off : Γ.X → Finset (Party Γ) → Vec 5 Fq) : Prop :=
  (∃ κ : Arith Γ, κ.Fit) ∧ Nonempty ((Place Γ ↪o Party Γ) × Place Γ) ∧
  ∀ (κ : Arith Γ) S j (msg : Bytes × Bytes), κ.Fit → msg.1.length < 256 → Shown κ (one S j msg off)

/-- **From ideal coins to the engine**, for each family on a row and each job that fits. -/
theorem shown_of (row : Γ.row ∈ rows) {κ : Arith Γ} (fit : κ.Fit) {J : Job Γ} (job : J.Fit ∅)
    (pos : 0 < (static Γ).adv (rom Γ) ∅ J.needs J.network) : Shown κ J := by
  have h : κ.Runs J.L ∅ := ⟨row, fit, fun _ => notMem_empty _, job.2.2.2.1, job.2.2.2.2.1⟩
  obtain ⟨a, b⟩ := needed_pos h pos
  obtain ⟨c, d, e⟩ := excused Γ κ J job
  obtain ⟨x, y, z⟩ := laxWins Γ κ J ∅ (Nat.zero_le _) (by have := job.1.1; omega)
  exact ⟨a, covers h, covers_signer h, (counts_capped h).1, (counts_capped h).2, ⟨e, d, c⟩, b.trans_le x, b.trans_le y, b.trans_le z⟩
theorem signs_of (row : Γ.row ∈ rows) {off} (h : ∀ S j (msg : Bytes × Bytes), msg.1.length < 256 → let J := one (Γ := Γ) S j msg off
    J.Fit ∅ ∧ 0 < (static Γ).adv (rom Γ) ∅ J.needs J.network) : Served Γ off :=
  have size := (Coin.Proof.rowSizes.2 _ row).corrupt
  ⟨(Game.Engine.arithExists Γ row).imp fun _ k => k.1, ⟨Fin.castLEOrderEmb size.2.2.1, ⟨0, by omega⟩⟩,
    fun _ S j msg fit len => shown_of row fit (h S j msg len).1 (h S j msg len).2⟩

/-- **On the ten rows on a ramp**, under each of the three dealers of the claims with a number for the rate, with the printed program for rotations and exact draws. -/
def RampSigns : Prop := Nonempty Scores.KeptWords ∧ ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime), ρ ∈ rows → ρ.key = .ramp →
  ∀ x ∈ Opened.dealers ρ, let deal := given ((rampOf ρ).deal ρ x.1) x.2
  let Γ := design ρ h Scores.printed Pair (deal.map Prod.swap)
  (∃ U, Γ.Proper ∅ ((rampOf ρ).handed x.1 U ∅) deal) ∧ Served Γ fun φ _ => (1024 : Fq)⁻¹ • modq (show Pair from φ).1
/-- **The same with the integer programs** for rotations and draws, which is the family of `Calls.Ranged`, `FixedRamp` and `Programs.RatedRamp`. -/
def CodedSigns : Prop := Nonempty Scores.KeptWords ∧ ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime), ρ ∈ rows → ρ.key = .ramp →
  ∀ x ∈ Opened.dealers ρ, let D : ℤ := 1024 * Ramp.scale ρ; let deal := given ((rampOf ρ).deal ρ x.1) x.2
  let Γ := coded ρ h D Pair (deal.map Prod.swap)
  (∃ U, Γ.Programmed D (fun w => Scores.vectors w.2) ∅ (Handed.coded (Γ := Γ) ((rampOf ρ).handed (h := h) x.1 U ∅)) deal) ∧
    Served Γ fun φ _ => (1024 : Fq)⁻¹ • modq φ.1
/-- **On each row with stock pieces**, the constant `κ = 6,000` and the string that turns nothing. The claims with a number for the rate have another dealer, and
`StockSized` has the printed strings. -/
def StockSigns : Prop := ∀ (ρ : Row) (row : ρ ∈ rows),
  let deal := given (allSets ρ.N ρ.f flat).deal (AllPass ρ); let Γ := plain (few_signers row) (deal.map Prod.swap)
  Γ.Proper ∅ (ownParts Γ ∅ ()) deal ∧ Served Γ 0
theorem rampSigns : RampSigns := ⟨Scores.printedHolds.1, fun ρ _ row ramp x hx =>
  have k := Aimed.shapedNeeds ρ row ramp x hx _ Scores.printedHolds.2.1 Coded.printed_live ∅ (Nat.zero_le _)
  ⟨k.1, signs_of row fun S j msg len => ⟨(k.2 S j msg len).1, (k.2 S j msg len).2.2⟩⟩⟩
theorem codedSigns : CodedSigns := ⟨Scores.printedHolds.1, fun ρ h row ramp x hx =>
  have k := Coded.codedNeeds ρ h row ramp x hx ∅ (Nat.zero_le _)
  ⟨k.1, signs_of row fun S j msg len => ⟨(k.2 S j msg len).1, (k.2 S j msg len).2.2⟩⟩⟩
theorem stockSigns : StockSigns := fun ρ row =>
  have k := stockNeeds ρ row ∅ (Nat.zero_le _)
  ⟨k.1, signs_of row fun S j msg len => ⟨(k.2.2 S j msg len).1, (k.2.2 S j msg len).2.2.1⟩⟩
end Pingo.Witness.Signs
