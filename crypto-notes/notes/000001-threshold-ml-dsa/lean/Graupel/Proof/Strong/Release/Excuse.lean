import Graupel.Proof.Strong.Release.Picks
import Graupel.Witness.Strong.Release.Trace
/-! # Graupel: the hash at a picked point of a released attempt is excused -/
noncomputable section
namespace Graupel.Control.Trace
open Classical Finset Function Common Common.Threshold
open Graupel.Release.Marks (Mark releases Excused ReleasedOn)
open Graupel.Release.Marks.Up (pointsVal pickedVal eventPoints point_of_pick)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {c : Conf F T N} {k : List Mark}
  {h : Threshold.Holding types} {msg : Bytes}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-- The hash at a point that a released attempt picked is excused. -/
theorem released_of (w : Whole g (c, k)) {y P} (m : y ∈ pointsVal F T N g c.log msg P)
    (hP : ∀ j r o i, P j r o i → r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N k c.log r o i) : ∃ j r o rid I i s, P j r o i ∧
      r.aux = .inr (rid, I) ∧ ((rid, i), s) ∈ releases F T N k c.log h msg ∧ List.ofFn s = take 48 (g (.H y)) := by
  obtain ⟨⟨l, tied, -, named⟩, w⟩ := w
  obtain ⟨_, a₀, b⟩ := List.mem_flatten.1 m
  obtain ⟨e, ev, rfl⟩ := List.mem_map.1 a₀
  unfold eventPoints at b
  split at b
  swap; · cases b
  next i run o _ _ =>
  cases q : requestOf F T N c.log i run <;> rw [q] at b
  · cases b
  next r =>
  obtain ⟨r, rid⟩ := r
  cases q' : bodiesOf F T N c.log i rid <;> simp only [q', Option.elim] at b
  · cases b
  obtain ⟨a, -, pt⟩ := List.mem_filterMap.1 b
  split_ifs at pt with v
  obtain ⟨rfl, rfl, view, v', z, rfl, enough, all⟩ := hP _ _ _ _ v
  obtain ⟨e, ev', u⟩ := List.exists_of_findSome?_eq_some q
  split at u
  swap; · cases u
  split_ifs at u with same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨⟨_, I⟩, aux, e⟩ := Option.map_eq_some_iff.1 u
  cases e
  replace aux := Sum.getRight?_eq_some_iff.1 aux
  obtain ⟨mem, good, -⟩ := More.signer tied named ev ⟨_, _, ev'⟩ aux
  obtain ⟨-, ρ, began, mark⟩ := all _ mem (good _)
  obtain ⟨⟨_, s⟩, mark', rfl⟩ := List.mem_map.1 mark
  obtain ⟨p, _, _, _, hash, ⟨_, _, _, o', _, _, began', aux', bodies, second, picks⟩, third, live⟩ := w.marks _ mark'
  obtain rfl : s = some p.1 := hash
  cases named.once _ _ _ _ began began'
  cases aux.symm.trans aux'
  obtain ⟨_, _, _, _, opened, aux', held⟩ := tied.third _ _ _ _ _ third
  obtain ⟨_, _, _, first⟩ := id opened
  cases named.once _ _ _ _ began ⟨_, _, first⟩
  cases aux.symm.trans aux'
  obtain ⟨⟨_, _, _, _, _, first'⟩, -, once⟩ := tied.second _ _ _ _ _ ev
  cases named.once _ _ _ _ ⟨_, _, ev'⟩ ⟨_, _, first'⟩
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, first'⟩ opened aux aux (held _ live) (held _ live)
  cases once _ _ _ second
  cases q'.symm.trans bodies
  obtain ⟨_, at', same⟩ := point_of_pick g (picks _ _ ⟨rfl, rfl⟩)
  cases pt.symm.trans at'
  exact ⟨_, _, _, _, I, _, p.1, v, aux, ⟨_, z, _, I, rfl, rfl, aux, rfl, enough, all, _, _, began, mark'⟩, same.symm⟩
theorem excused_of (w : Whole g (c, k)) {y} (m : y ∈ pickedVal F T N g c.log msg k h) :
    Excused F T N k c.log h msg (take 48 (g (.H y))) :=
  let ⟨_, _, _, _, _, _, _, _, _, a, b⟩ := released_of w m fun _ _ _ _ u => ⟨u.1, u.2.1, u.2.2.1⟩; ⟨_, a, b⟩
end Graupel.Control.Trace
