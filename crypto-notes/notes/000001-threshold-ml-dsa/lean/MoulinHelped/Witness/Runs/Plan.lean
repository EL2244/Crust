import MoulinHelped.Model.Coordinator
import MoulinHelped.Model.Steps
import MoulinHelped.Proof.Selection.Text
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def trio (m : ℕ) : Setup := ⟨3 * m, 64, 1, 1, 1, 32, ∅, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩

def _root_.MoulinHelped.Mode.pinned {U : Above G} (μ : Mode G (Laws U)) (T : Table G) (δ : Row → ℕ → Pair) : Mode G (Laws U) :=
  { μ with table := fun _ => pure T, dither := fun _ a => pure (δ a.transcript.task.roundingRow) }
def Pins : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) stop aim k (T : Table G) (δ : Row → ℕ → Pair) (x : Move G) z,
  (∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) →
  (step ρ ((mode' ρ U stop aim k).pinned T δ) x z).support ⊆ (step ρ (mode' ρ U stop aim k) x z).support

def honest (t : Task G) (spread : Bool) (b : Party G → Message G) (r : Broadcast G) : View G :=
  formReply t spread ⟨fun _ => .quiet, fun _ => ∅, ∅, 0, ⟨0, 0, 0, 0, 0⟩, 0, none, false, textSearch, ∅, false, 0, 0⟩ b r
def ownOf (t : Task G) (T : Table G) (δ : Party G → ℕ → Pair) (j : Party G) : PartyState G :=
  ⟨fun i => (T j i, T i j), fun b i => t.plan.entry t i ⟨fun l => (T i l, T l i), 0, 0⟩ b j, δ j⟩
def after (t : Task G) (j : Party G) (l : List (Broadcast G)) : PreCommit G (PrepResult G) := (t.plan.party t j).after (l.map fun r => (r, r.list))
def nextBody (t : Task G) (o : Party G → PartyState G) (l : List (Broadcast G)) (j : Party G) : Message G :=
  match after t j l with | .send s _ => s.body (o j) | _ => {}
def replies (t : Task G) (o : Party G → PartyState G) (r : ℕ → Broadcast G) : ℕ → List (Broadcast G)
  | 0 => []
  | n + 1 => let l := replies t o r n; l ++ [(honest t false (nextBody t o l) (r n)).broadcast]
theorem trio_ok (m : ℕ) : (trio m).Ok := by
  refine ⟨fun j => ⟨by simp [trio], by simp only [trio]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb hab
    have ha' : a.val / 3 = ρ := (mem_filter.1 ha).2
    have hb' : b.val / 3 = ρ := (mem_filter.1 hb).2
    have : a.val < b.val := hab
    show a.val % 3 + 1 < b.val % 3 + 1
    omega
  · exact (card_le_card inter_subset_right).trans ((card_empty (α := Party (trio m))).le.trans (Nat.zero_le _))
  · by_cases h : (trio m).members ρ = ∅
    · exact .inl h
    · right
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 h
      have hj' : j.val / 3 = ρ := (mem_filter.1 hj).2
      have hlt : 3 * ρ + 2 < 3 * m := by have := j.2; simp only [trio] at this; omega
      let x (i : ℕ) (hi : i < 3) : Party (trio m) := ⟨3 * ρ + i, by simp only [trio]; omega⟩
      have hsub : ({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) ⊆ (trio m).members ρ := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        apply mem_filter.2; refine ⟨mem_univ _, ?_⟩
        show y.val / 3 = ρ
        rcases hy with rfl | rfl | rfl <;> simp only [x] <;> omega
      have hc : #({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [x, Fin.ext_iff]
      refine ⟨by simp [trio], ?_, rfl⟩
      show 3 ≤ #((trio m).members ρ)
      exact hc.symm.le.trans (card_le_card hsub)

end MoulinHelped.Witness
