import MoulinMajority.Proof.CallJoinMach
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {k : Kit G}

def Met (bad : RunSummary G → Prop) (y : Account G) (s : State G) : Prop := bad y.1 ∧ ∀ a ∈ s.runs,
  List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports
def offs (_ : Account G) (s : State G) : Bool := decide (∃ x ∈ s.reports, Off x.2 s)
theorem split_all (bad : RunSummary G → Prop) (D : Linking.Above G (Account G)) :
    (machW k fun a _ τ => Log.verdict (decide (Met bad a (lt τ.1))) τ.1.1.2 = true).chance D ≤
    (machW k fun a r τ => Met bad a (lt τ.1) ∧ ¬ Lost τ ∧ (¬ ∃ x ∈ (lg τ.1).hashes, x.1 ≠ r.1 ∧ x.2 = r.2) ∧
      ¬ ∃ x ∈ (lt τ.1).reports, Off x.2 (lt τ.1)).chance D +
    ((machW k fun a _ τ => offs a (lt τ.1) = true ∧ ¬ τ.1.2.misplaced ∧ ¬ τ.1.2.misstep).chance D +
    ((machW k fun _ _ τ => (τ.1.1.2.2.bad ∨ (τ.1.2.misplaced ∨ τ.1.2.misstep) ∧ τ.1.1.2.1.cts.Nodup) ∧ ¬ τ.1.1.2.2.Clash ∧
      ¬ τ.1.2.hit).chance D +
    ((machW k fun _ r τ => (lg τ.1).Clash ∨ ∃ x ∈ (lg τ.1).hashes, x.1 ≠ r.1 ∧ x.2 = r.2).chance D +
    ((machW k fun _ _ τ => τ.1.2.hit = true).chance D + (machW k fun _ _ τ => τ.2 = true).chance D)))) := by
  refine (machW_split k ?_ D).trans (add_le_add le_rfl ((machW_split k (fun _ _ _ h => h) D).trans (add_le_add le_rfl
    ((machW_split k (fun _ _ _ h => h) D).trans (add_le_add le_rfl ((machW_split k (fun _ _ _ h => h) D).trans
      (add_le_add le_rfl (machW_split k (fun _ _ _ h => h) D))))))))
  intro a r τ h
  simp only [Log.verdict, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have : Lost τ ↔ τ.2 = true ∨ ¬ τ.1.1.2.1.cts.Nodup ∨ τ.1.1.2.2.Clash ∨ τ.1.2.hit = true := .rfl
  simp only [offs, decide_eq_true_eq, this, lg]
  generalize Met bad a (lt τ.1) = p₁, (∃ x ∈ τ.1.1.2.2.hashes, x.1 ≠ r.1 ∧ x.2 = r.2) = p₂, (∃ x ∈ (lt τ.1).reports, Off x.2 (lt τ.1)) = p₃ at h ⊢
  tauto
end MoulinMajority.ByteBlame.Road
