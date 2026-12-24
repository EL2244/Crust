import LargeTables.Proof.Many.Work
import LargeTables.Proof.Many.Numbers
import Common.LowBits.Main
import Common.Ladder.Main

/-! # The step to the standard's game and to the lattice problems -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical Run.Frame
open MoulinCores (Costs costs_iff bits)
open MoulinCores.Join (bits_ofNat)
open LargeTables.Signer.Counting (costs_each)

theorem end_le {p : Profile} (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) {L : ℕ} (l₁ : 814 ≤ L) (l₂ : L ≤ 2 ^ 64) (pre S) :
    endTerm C Q A h m ≤ lastTerm L pre S (forger C Q A) h m := by
  have k := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 (forger C Q A)).1 Ladder.Main.worlds.1.1
  have e := LowBits.Main.keyOnly .rom true Stock.key L (forger C Q A)
  have s := ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) (LowBits.silent .rom (forger C Q A))).1
  have t := LowBits.Main.total
  refine le_min ?_ ?_
  · unfold endTerm stockTerm stock
    rw [bits_ofNat 199]
    exact add_le_add_left ((e.trans_le s).trans (add_le_add_right t _)) _
  · unfold endTerm MoulinTables.latticeTerm
    linarith
theorem stock_counted (pre S) {B : Public → P (Bytes × Sig)} {n : ℕ} (h : ∀ k, Law.Calls (fun _ => true) (B k) n) : Counted pre S B n := by
  have all {c : Bytes ⊕ Bytes → ℕ} {a b : ℕ} (l : ∀ x, c (.inl x) = a) (r : ∀ x, c (.inr x) = b) (k) :
      Costs c (stock pre S B k) (2 ^ 38 * (b + a) + a * n) := by
    refine (costs_each fun _ => ?_).bind (fun _ => Costs.via (c := fun _ => a * 1) (fun _ => Costs.call ((l _).trans (mul_one a).symm).le) ((costs_iff.2 (h _)).times a)) le_rfl
    refine (Costs.sample _ 0).bind (fun m => (Costs.call (r m).le).bind (b := a) (fun o => ?_) le_rfl) (by omega)
    cases o with
    | none => trivial
    | some s => exact ⟨(l _).le, fun _ => trivial⟩
  exact fun k => ⟨costs_iff.1 ((all (a := 0) (b := 1) (fun _ => rfl) (fun _ => rfl) k).le (by omega)),
    costs_iff.1 ((all (a := 1) (b := 0) (fun _ => rfl) (fun _ => rfl) k).le (by omega))⟩

theorem toStandard_of (deployed : Deployed) : ToStandard := by
  intro p F X d C C' Q dealer P N h h' n m w L a pre S J s fit dev cap hN hP hw c₁ c₂ c₃ c₄ c₅ c₆ c₇ l₁ l₂
  refine ⟨stock_counted pre S fun k => (forgerWork p F X C C' Q h w k J).1 dealer P hP.1 hw,
    (deployed p F X d C C' Q dealer P N h h' n m a J s fit dev cap hN hP c₁ c₂ c₃ c₄ c₅ c₆ c₇).2.trans ?_⟩
  gcongr
  exact end_le C Q _ _ _ l₁ l₂ pre S
theorem allToStandard_of (deployed : DeployedAll) : AllToStandard := by
  intro p F X d C C' Q k P N h h' n m w L a pre S J s fit dev cap hN hP hw c₁ c₂ c₃ c₄ c₅ c₇ l₁ l₂
  refine ⟨fun i => stock_counted pre S fun key => (forgerWork p F X C C' Q h w key J).2 d k P i hP.1 hw,
    (deployed p F X d C C' Q k P N h h' n m a J s fit dev cap hN hP c₁ c₂ c₃ c₄ c₅ c₇).2.trans ?_⟩
  gcongr
  exact end_le C Q _ _ _ l₁ l₂ pre S

end LargeTables.Run
