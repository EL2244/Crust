import Moulin.Proof.Engine.InnerTag
import MoulinUnaided.Whole.Commit.IdealToss
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {d d' : Digest G} {i j : Party G} {w : World G} {e : Echo}

@[simp] theorem Digest.under_four (d : Digest G) : d.under .four = d.near := if_pos rfl
theorem Digest.under_of_ne (h : e ≠ .four) (d : Digest G) : d.under e = d := if_neg h
@[simp] theorem Digest.under_fst (d : Digest G) (e : Echo) : (d.under e).1 = d.1 := by unfold Digest.under; split <;> simp
@[simp] theorem Digest.under_near (d : Digest G) (e : Echo) : (d.under e).near = d.near := by
  unfold Digest.under; split <;> simp
@[simp] theorem Digest.under_under (d : Digest G) (e : Echo) : (d.under e).under e = d.under e := by
  unfold Digest.under; split <;> simp
theorem Digest.under_of_not (h : ¬ d.1.Hands) (e : Echo) : d.under e = d := by
  unfold Digest.under; split <;> simp [Digest.near_of_not h]
theorem Digest.held_eq_under (h : d.1.Ok) (hj : j ∈ e.pieces d.1) : d.held j = d.under e := by
  by_cases he : e = .four
  · subst he
    by_cases m : d.1.Hands
    · rw [Digest.under_four, Digest.held_new (disjoint_right.1 (h.disjoint m) hj)]
    · rw [Digest.held_of_not m, Digest.under_of_not m]
  · rw [Digest.under_of_ne he, Digest.held_old (by cases e <;> first | exact hj | exact absurd rfl he)]
theorem Digest.under_of_held (hu : e = .four ∨ j ∈ d.1.old) (h : d'.held j = d.held j) : d'.under e = d.under e := by
  rcases hu with rfl | hj
  · simpa using Digest.near_of_held h
  · rw [(Digest.held_eq_old hj).1 h]
theorem exists_held_under {p : Digest G → Prop} (hu : e = .four ∨ j ∈ d.1.old) :
    (∃ d' : Digest G, d'.held j = d.held j ∧ p (d'.under e)) ↔ p (d.under e) :=
  ⟨fun ⟨_, h, h'⟩ => Digest.under_of_held hu h ▸ h', fun h => ⟨d, rfl, h⟩⟩
theorem World.tag_under (h : d.1.Ok) (hj : j ∈ e.pieces d.1) : w.tag e (d.under e) j = w.tag e d j :=
  World.tag_congr (by
    rw [Digest.held_eq_under h hj, Digest.held_eq_under (by simpa using h) (by simpa using hj), Digest.under_under])
theorem Digest.nonce_of_near (h : d.near = d'.near) (j : Party G) :
    d.2.getLast?.map (·.nonces j) = d'.2.getLast?.map (·.nonces j) := by
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (· j)) (Digest.nonces_of_near h)
theorem Digest.aux_of_near (h : d.near = d'.near) (hj : j ∈ d.1.new) :
    d.2.getLast?.elim [] (·.aux j) = d'.2.getLast?.elim [] (·.aux j) := by
  cases hr : d.2.getLast? with
  | none =>
    have : d'.2 = [] := List.eq_nil_of_length_eq_zero (by rw [← Digest.length_of_near h, List.getLast?_eq_none_iff.1 hr]; rfl)
    rw [this]; rfl
  | some r => obtain ⟨r', h1, -, -, -, h2⟩ := Digest.first_of_near h hr; rw [h1]; exact (h2 j hj).symm
theorem point_under (κ : Reader G) (e e' : Echo) (d : Digest G) (x : Party G → Piece) :
    point κ e (d.under e') x = point κ e d x := by simp only [point, Digest.under_near, Digest.under_fst]
variable {κ : Reader G}
theorem pledged_of_near (h : d.near = d'.near) (hj : j ∈ d.1.new) (e : Echo) : pledged κ e d j = pledged κ e d' j := by
  unfold pledged; rw [Digest.aux_of_near h hj]
theorem pledged_under (hj : j ∈ e.pieces d.1) : pledged κ e (d.under e) j = pledged κ e d j := by
  by_cases he : e = .four
  · subst he; exact pledged_of_near (d.under_near _) (by rw [Digest.under_fst]; exact hj) _
  · rw [Digest.under_of_ne he]
end Moulin.Engine
