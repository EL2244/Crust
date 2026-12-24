import Graupel.Turns.Keys.Proof.Tokens.BarredRun
import Graupel.Turns.Whole.Proof.BarredNever
/-! # After key generation, Graupel with tokens: with the guard, no member goes on with an approval missing -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Barred
open Classical Function Common Common.Threshold Common.Hop Graupel.Control
open Graupel.Turns.Crew (Mask Late)
open Graupel.Turns.Whole.Barred (Cells Here oracles)
open Graupel.Turns.Whole.Barred.Guard
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans}

theorem Idle.inv {c} (h : Idle F Z C c) (l) : ∃ d, Inv F Z C g d c.log c.state { Crew.Late.start with touched := l } := by
  obtain ⟨e, d, h⟩ := h
  have none {i r x y n} : Event.step (S := Whole.scheme F Z) i r x y n ∉ c.log.events := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 (e ▸ m); cases e
  exact ⟨d, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩, fun i m => by
      rw [Log.Corrupt, e]; exact List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩,
    fun _ _ _ _ _ _ _ _ m => (none m).elim, fun i r _ _ _ _ _ _ u => (nomatch (congrFun (h i).2.2.2.1 r).symm.trans u),
    fun _ _ _ _ _ m => (none (m.subset List.mem_cons_self)).elim, nofun⟩
variable (F Z C g) in
/-- Before the change the parties are idle. After it the invariant of the game without stages holds, at the table that the
host reads. -/
def Safe (s : Staged (Dealt.Held (Whole.scheme F Z) (Late × Bool × List Mask) Whole.Pass.Entry)) : Prop :=
  let c := s.2.2.1.2.1; let u := s.2.2.1.2.2
  s.2.1 = none ∧ Idle F Z C c ∧ u.1 = Crew.Late.start ∧ u.2.1 = false ∨
    s.1 = none ∧ s.2.1.isSome ∧ u.2.1 = true ∧ ∃ d, Inv F Z C (rerouted u.2.2 g) d c.log c.state u.1
theorem sure_routed (l) (c : Cells) : Sure g (routed l c) (· = rerouted l g c) := by
  unfold rerouted routed; split
  · cases List.find? .. <;> rfl
  · rfl
theorem never : Never := fun E F Z o C α => ⟨aim F Z α, aim_goal, fun A => by
  rw [late, chance_gameOf]
  refine (congrArg ENNReal.toReal (le_antisymm ?_ zero_le)).trans ENNReal.toReal_zero
  refine (Proof.Text.lazy_of_fixed (p' := pure false) _ fun g => (fixed_false ?_).le.trans zero_le).trans_eq (by simp [lazy_pure])
  refine Sure.bind (P := fun y => Safe F Z C g y.2) ((sure_of_leaves (leaves_begun oracles _)).mono fun y ⟨_, _, h, e⟩ =>
    by rw [e]; exact .inl ⟨rfl, h, rfl, rfl⟩) fun y z => (sure_serve (I := Safe F Z C g) ?_ _ _ z).bind ?_
  · rintro ((x | d) | k) ⟨t, b, ⟨κ, c, u, f, l⟩, n⟩ (⟨⟨⟩, h, ⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, hb, ⟨⟩, d, z⟩) <;> simp only [staged] <;> split_ifs with w
    · obtain ⟨z | q, rfl⟩ : ∃ z, x = .oracle z := by cases x <;> first | exact ⟨_, rfl⟩ | simp [Move.isOracle] at w
      exacts [.inl ⟨rfl, h, rfl, rfl⟩, .inl ⟨rfl, h, rfl, rfl⟩]
    · exact .inl ⟨rfl, h, rfl, rfl⟩
    · refine sure_map.2 (sure_map.2 ?_)
      rw [aware_signing]
      exact sure_map.2 ((Sure.via (sure_routed l) (move_keeps x (c, u) z)).mono fun _ z => .inr ⟨rfl, hb, rfl, d, z⟩)
    · exact .inr ⟨rfl, hb, rfl, d, z⟩
    · exact .inr ⟨w.1 ▸ by simpa using w.1, rfl, rfl, (h.changed d κ).inv _⟩
    · exact .inl ⟨rfl, h, rfl, rfl⟩
    · exact (by simp_all : False).elim
    · exact .inr ⟨rfl, hb, rfl, _, z⟩
    · exact fun _ _ => .inl ⟨rfl, h.filled _, rfl, rfl⟩
    · exact .inl ⟨rfl, h, rfl, rfl⟩
    · cases w
    · exact .inr ⟨rfl, hb, rfl, d, z⟩
  · rintro ⟨a, t, _ | b, s⟩ (z | ⟨-, -, -, d, z⟩)
    · rfl
    · rfl
    · cases z.1
    refine sure_map.2 (Sure.mono (P := (· = false)) ?_ fun _ e => by simp [e])
    refine sure_map.2 (Sure.via (g := fun y => g (.inl (.inl (.H y)))) (fun _ => rfl) ?_)
    refine Sure.next (sure_mapM (g := fun y => g (.inl (.inl (.H y)))) (f := fun m => (m, ·) <$> digest call s.1.2.1.log.pub.pk m)
      (v := fun m => (m, muOf g s.1.2.1.log.pub.pk m)) (fun _ => rfl) _) ?_
    have := not_barred z
    exact decide_eq_false this⟩
end Graupel.Turns.Keys.WithTokens.Barred
