import Rime.BoundSessions.Witness.Sessions.Run
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (chal byte msgOf)
open Rime.Live.Sign.M (F)
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} (S : SignerSet (setting ρ (W0 C h)))
def members : List (Fin ρ.n) := (honest C).filter (· ∈ S.1)
def notes (c : Act ρ (W0 C h)) : Log ρ (W0 C h) := (members S).reverse.flatMap c.notes
def bound (b : Bool) : Log ρ (W0 C h) := notes S (reveals 0 S b 0) ++ (notes S (commits 0 1 S) ++ (notes S (offers 0) ++ []))
theorem mem_members {i} : i ∈ members S ↔ i ∈ S.1 ∧ i ∉ C := by simp [members, mem_honest, and_comm]
theorem members_nodup : (members S).Nodup := ((List.nodup_finRange _).filter _).filter _
theorem members_le : (members S).length ≤ ρ.t := by
  rw [← List.toFinset_card_of_nodup (members_nodup S)]
  exact (card_le_card fun i m => ((mem_members S).1 (List.mem_toFinset.1 m)).1).trans S.2.le
theorem members_some (few : #C < ρ.t) : ∃ i, i ∈ members S := by
  obtain ⟨i, a, b⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := S.1) (few.trans_eq S.2.symm)
  exact ⟨i, (mem_members S).2 ⟨a, b⟩⟩
theorem mem_notes {c gid j n} : (gid, j, n) ∈ notes S c ↔ gid = 0 ∧ j ∈ members S ∧ n ∈ c.n := by
  simp only [notes, Act.notes, List.mem_flatMap, List.mem_reverse, List.mem_map, Prod.mk.injEq]
  exact ⟨by rintro ⟨_, a, _, b, rfl, rfl, rfl⟩; exact ⟨rfl, a, b⟩, by rintro ⟨rfl, a, b⟩; exact ⟨_, a, _, b, rfl, rfl, rfl⟩⟩
theorem count_notes (c) (p : Note _ → Bool) : (notes S c).countP (p ·.2.2) = (members S).length * c.n.countP p := by
  rw [notes, ← List.length_reverse]
  induction (members S).reverse with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons, List.countP_append, ih, Act.notes, List.countP_map, List.length_cons, add_mul, one_mul, add_comm]; rfl
theorem mem_under {G : Setting} {L gid} {e : Party G × Note G} : e ∈ under L gid ↔ (gid, e) ∈ L := by
  simp only [under, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact a, fun a => ⟨_, ⟨a, rfl⟩, rfl⟩⟩
def isOffer {G : Setting} : Note G → Bool | .offer => true | _ => false
def isCommit {G : Setting} : Note G → Bool | .commit => true | _ => false
theorem in_bound {b gid j n} (a : (gid, j, n) ∈ bound S b) : n = .bind S 0 (format [] (msgOf b)) ∨ n = .offer ∨ n = .commit := by
  simp only [bound, List.mem_append, mem_notes, offers, commits, reveals, List.mem_cons, List.not_mem_nil] at a
  tauto
end Rime.BoundSessions.Model.Wit
