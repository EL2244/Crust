import Graupel.Proof.Strong.Release.Split
import Graupel.Statement.Tamper.Strong.Course
/-! # Graupel: a longer record gives more picked points -/
noncomputable section
namespace Graupel.Tamper.Strong.Longer
open Classical Finset Common Common.Threshold
open Graupel.Release (Entry Released)
open Graupel.Release.Marks (Mark ReleasedOn)
open Graupel.Release.Marks.Up (eventPoints pointsVal pickedVal Off)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {w : Log (scheme F T N)}

theorem releasedOn {l l' : List Mark} (h : l ⊆ l') {r o a} (u : ReleasedOn F T N l w r o a) : ReleasedOn F T N l' w r o a := by
  obtain ⟨view, v', z, e, enough, all⟩ := u
  have up {c} (m : Released F T N (l.map (·.1)) w (view, o, v') z c r) : Released F T N (l'.map (·.1)) w (view, o, v') z c r :=
    let ⟨f, run, st, e⟩ := m; ⟨f, run, st, List.map_subset _ h e⟩
  exact ⟨view, v', z, e, enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))),
    fun c m u => up (all c m u)⟩
theorem points_sub {msg P P'} (h : ∀ c r o a, P c r o a → P' c r o a) : pointsVal F T N g w msg P ⊆ pointsVal F T N g w msg P' := by
  intro z m
  obtain ⟨_, m', u⟩ := List.mem_flatten.1 m
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 m'
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, ?_⟩
  unfold eventPoints at u ⊢
  split at u
  swap; · cases u
  next c run o _ _ =>
  revert u
  rcases requestOf F T N w c run with _ | ⟨r, rid⟩
  · exact id
  dsimp only [Option.elim]
  cases bodiesOf F T N w c rid
  · exact id
  intro u
  obtain ⟨a, m, u⟩ := List.mem_filterMap.1 u
  refine List.mem_filterMap.2 ⟨a, m, ?_⟩
  split_ifs at u with p
  exact (if_pos (h _ _ _ _ p)).trans u
theorem picked_sub {l l' : List Mark} (h : l ⊆ l') {msg k} : pickedVal F T N g w msg l k ⊆ pickedVal F T N g w msg l' k :=
  points_sub fun _ _ _ _ u => ⟨u.1, u.2.1, releasedOn h u.2.2.1, u.2.2.2⟩
theorem off_marks {l l' : List Mark} (h : l ⊆ l') {a} (u : Off F T N g l' a w) : Off F T N g l a w :=
  ⟨u.1, u.2.imp_left (.imp fun _ v => ⟨v.1, v.2.1, fun m => v.2.2 (picked_sub h m)⟩)⟩
/-- A list that wins against the longer record wins against the shorter one. -/
theorem off {l l' : List Entry} (h : l ⊆ l') {a} (u : Off F T N g (blank l') a w) : Off F T N g (blank l) a w :=
  off_marks (List.map_subset _ h) u
end Graupel.Tamper.Strong.Longer
