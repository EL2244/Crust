import MoulinMajority.Sealed.Adaptive.Moves.Tables.Spell
/-! # An input names one atom -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
variable {T : Site} {w : Pinned G}
theorem Atom.spell_inj (hG : G.Fit) (g : w.Good) {a a' : Atom G} (h : a.Ok T w) (h' : a'.Ok T w) (e : a.spell T w = a'.spell T w) : a = a' := by
  have hr : a.rank = a'.rank := by rw [← rank_eq h, e, rank_eq h']
  rcases a with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (_ | ⟨_, ⟨_, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
  all_goals try exact h.elim
  all_goals
    rcases a' with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (_ | ⟨_, ⟨_, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
    all_goals first | exact h'.elim | cases hr
  case whole.hash.rid.whole.hash.rid.refl parts row parts' row' =>
    simp only [Atom.spell] at e
    obtain c | ⟨c, u, rfl, m, -⟩ := h <;> obtain c' | ⟨c', u', rfl, m', -⟩ := h'
    · rw [if_pos c, if_pos c'] at e; obtain ⟨rfl, rfl⟩ := rid_inj c.2 c'.2 (Spelt.h.inj e).2; rfl
    · rw [if_pos c, if_neg c'] at e; exact absurd (Spelt.h.inj e).1 (by decide)
    · rw [if_neg c, if_pos c'] at e; exact absurd (Spelt.h.inj e).1 (by decide)
    · rw [if_neg c, if_neg c'] at e; rw [u, u', g.bytes m m' (List.cons.inj (Spelt.h.inj e).2).1]
  case more.half.more.half.refl => obtain ⟨rfl, rfl⟩ := Spelt.r.inj e; rfl
  case more.coins.more.coins.refl =>
    simp only [Atom.spell, Spelt.p.injEq, List.cons.injEq, List.ofFn_inj, and_true, true_and] at e
    obtain ⟨rfl, e₁, e₂, -, e₃⟩ := e
    cases h.1.1.inj e₁; cases h.1.eq g h'.1; cases g.2.1 e₃
    rw [h.1.number hG h.2.1 h'.2.1 (le_inj (number_lt hG ..) (number_lt hG ..) e₂)]
  case more.context.more.context.refl =>
    cases (Spelt.h.inj e).2
    obtain ⟨_, _, rfl, h⟩ := h; obtain ⟨_, _, rfl, h'⟩ := h'
    cases h.eq g h'; rfl
  all_goals
    simp only [Atom.spell, Spelt.h.injEq, Spelt.x.injEq, Spelt.p.injEq, List.cons.injEq, List.ofFn_inj, and_true, true_and] at e
    simp only [Atom.Ok] at h h'
    try casesm* _ ∧ _
    subst_vars
    congr
  all_goals first
    | (refine both_inj ?_ ?_ ?_ ?_ <;> assumption) | (refine two_inj ?_ ?_ ?_ ?_ <;> first | assumption | exact Placed.two ‹_›)
    | (refine g.2.1 ?_; assumption) | (refine fin_inj (by norm_num) ?_; assumption) | (refine blocks_inj (by norm_num) ?_; assumption)
    | (refine small_inj ?_ ?_ ?_ <;> assumption) | (refine counted_inj ?_ ?_ ?_ <;> assumption) | (refine purpose_inj ?_ ?_ ?_ ?_ ?_ <;> assumption)
    | (refine kept_inj ?_; assumption) | (refine le_inj (n := 8) ?_ ?_ ?_ <;> assumption) | (refine le_inj (n := 2) ?_ ?_ ?_ <;> assumption)
    | (refine modulus_inj ?_; assumption) | exact absurd (modulus_inj ‹_›) (by decide)
theorem namesOne : NamesOne := fun _ _ _ hG g _ _ _ e e' =>
  let ⟨a, b⟩ := Atom.of_input e; let ⟨a', b'⟩ := Atom.of_input e'
  Atom.spell_inj hG g a a' (Spelt.fn_inj (Atom.good a) (Atom.good a') (b.trans b'.symm))
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
