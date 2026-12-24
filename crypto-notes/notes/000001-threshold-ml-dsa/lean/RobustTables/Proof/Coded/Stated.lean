import RobustTables.Proof.Coded.Plan

/-! # Accounts on finite data: honest statements are tidy and small -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open RobustTools (Checks Accounting holding only veil Mask Quad Claim)
open Common.Negacyclic (mul conj)
namespace Coded.Sworn
open Firm
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
theorem yields_all {Z α β : Type} {V : Z → Type} {P : β → Prop} (f : α → β) (h : ∀ a, P (f a)) (x : Prog Z V α) : Yields P (f <$> x) := by
  induction x with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact ih
/-- No input, and block counts up to 8. -/
def Slim {W K : Type} (x : Sheet W K) : Prop := x.inner = [] ∧ ∀ b ∈ x.blocks, b ≤ 8
theorem slim_rows (ok : Y.Ok C) (c : Ring) (l : List (Row (X.WireOf c) (Y.carrier c))) (h : (l.map (·.prods.length)).sum ≤ 18) : Slim (rows c l) := by
  refine ⟨rfl, fun b hb => ?_⟩
  simp only [rows] at hb
  split_ifs at hb with e
  · cases hb
  · exact ((ok.room.2.2.2 _ h (Nat.pos_of_ne_zero e)).1 b hb).2
theorem slim_plain (ok : Y.Ok C) (c : Ring) (l : List (Lin (X.WireOf c) (Y.carrier c))) : Slim (plain c l) :=
  slim_rows ok c _ (by simp [List.map_map, comp_def])
theorem length_filter_le (P P' : Fin 16 → Bool) : (((List.finRange 16).filter P).filter P').length ≤ 16 :=
  (List.length_filter_le ..).trans ((List.length_filter_le ..).trans_eq (List.length_finRange ..))
theorem slim_row (ok : Y.Ok C) (slot j d ω mine ψ) (c : Ring) : Slim (onRow (Y := Y) slot j d ω mine ψ c) := by
  cases c
  · refine slim_rows ok .key _ ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append, List.length_map, add_zero]
    refine (Nat.add_le_add (?_ : _ ≤ 2) (length_filter_le ..)).trans le_rfl
    split_ifs <;> simp
  · refine slim_rows ok .wide _ ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_map, add_zero]
    exact (List.length_filter_le ..).trans ((List.length_finRange ..).trans_le (by norm_num))
  exacts [slim_plain ok .lane _, slim_plain ok .word _]
variable [X.Letters]
/-- The statement is tidy and small. -/
def Neat (C : Finset p.Party) (S : Statement Y) : Prop := S.tidy = S ∧ Small (G := (Y.accounting C).toChecks) 16 S
theorem tidy_read (forms : CodedForms) (S : Statement Y) : S.tidy.read = S.read := funext fun c => (forms.1 _ _ rank (S c) (S c)).1
theorem tidy_good (forms : CodedForms) (S : Statement Y) (h : ∀ c, Slim (S c)) : Neat C S.tidy :=
  ⟨funext fun c => (forms.1 _ _ rank (S c) (S c)).2.1, fun c => ⟨by
    show ((S c).inner.map _).length ≤ 16
    rw [(h c).1]; exact Nat.zero_le _, (h c).2⟩⟩

theorem stated_of (honest : CodedHonest) (forms : CodedForms) : Stated := by
  intro p X _ Y C Q A early late F j c ok
  obtain ⟨h₁, h₂, h₃, h₄⟩ := honest p X Y
  rcases c with (⟨a, K, s, y⟩ | ⟨a, y⟩) | ⟨v, i, c, s, y⟩ | ⟨d, mine, ψ⟩
  · refine ⟨?_, yields_all (P := Neat C) _ (fun w => tidy_good forms _ fun c => ?_) _⟩
    · simp only [Ledger.statement, statement, Functor.map_map, tidy_read forms, h₁]
    · cases c <;> exact slim_plain ok _ _
  · refine ⟨?_, tidy_good forms _ fun c => ?_⟩
    · simp only [Ledger.statement, statement, map_pure, tidy_read forms, h₂]
    · cases c <;> exact slim_plain ok _ _
  · refine ⟨?_, yields_all (P := Neat C) _ (fun w => tidy_good forms _ fun c => ?_) _⟩
    · simp only [Ledger.statement, statement, Functor.map_map, tidy_read forms, h₃]
    · cases c <;> exact slim_plain ok _ _
  · refine ⟨?_, yields_all (P := Neat C) _ (fun w => tidy_good forms _ (slim_row ok _ _ _ _ _ _)) _⟩
    simp only [Ledger.statement, statement, Functor.map_map, tidy_read forms, h₄]
end Coded.Sworn
end RobustTables
