import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Spell
/-! # An input names one atom -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinHelped.Byte
variable {T : Site} {w : Pinned G} {μ : Low → Mask}
/-- The first bytes under both masks. -/
abbrev topOf (T : Site) (w : Pinned G) (μ : Low → Mask) (m : Made) : Bytes := w.topAt T (μ (block 62 m.cx 0)) m
theorem top_level : Level T (topOf T w μ) := ⟨fun cx => w.2 (block 62 cx 0), fun _ _ => if_pos rfl⟩
theorem half_inj (hG : G.Ok) (hT : T.Codes G) {k k' a a' b b' h h'} (u : (Atom.more (.half k a b h)).Ok w (topOf T w μ)) (u' : (Atom.more (.half k' a' b' h')).Ok w (topOf T w μ))
    (e : (Atom.more (.half k a b h)).spell w (topOf T w μ) = (Atom.more (.half k' a' b' h')).spell w (topOf T w μ)) : (Atom.more (.half k a b h) : Atom G) = .more (.half k' a' b' h') := by
  obtain ⟨⟨cx, own, ρ₁, ρ₂⟩, c₁, c₂⟩ := h; obtain ⟨⟨cx', own', ρ₁', ρ₂'⟩, c₁', c₂'⟩ := h'
  simp only [Atom.spell, Atom.Ok, Spelt.p.injEq, List.ofFn_inj, true_and] at e u u'
  obtain ⟨rfl, e⟩ := e
  have small (j : Party G) : G.point j < 256 ^ 1 := by have := (hG.1 j).2; omega
  obtain ⟨rfl, l, ma, mb, m₁, m₂, t⟩ := u; obtain ⟨rfl, l', ma', mb', m₁', m₂', t'⟩ := u'
  by_cases n : ρ₁ = ρ₂ <;> by_cases n' : ρ₁' = ρ₂'
  · subst n n'
    simp only [if_true, List.cons.injEq, List.ofFn_inj, and_true, union_idempotent] at e ma mb ma' mb'
    obtain ⟨e₁, e₂, e₃, rfl, rfl⟩ := e
    obtain ⟨e₆, rfl⟩ := List.append_inj e₃ (t.trans t'.symm)
    simp only [topOf, Pinned.topAt, Pinned.top, Site.top, if_true, List.cons.injEq, and_true] at e₆
    cases hT m₁ m₁' (xor_left e₆.1)
    rw [(hG.2 _).1.injOn ma ma' (le_inj (small _) (small _) e₁), (hG.2 _).1.injOn mb mb' (le_inj (small _) (small _) e₂)]
  · rw [if_pos n, if_neg n'] at e; simpa [le_length] using congrArg List.length (List.cons.inj e).1
  · rw [if_pos n', if_neg n] at e; simpa [le_length] using congrArg List.length (List.cons.inj e).1
  rw [if_neg n, if_neg n'] at e
  simp only [List.cons.injEq, List.ofFn_inj, and_true] at e
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  obtain ⟨e₆, rfl⟩ := List.append_inj e₃ (t.trans t'.symm)
  simp only [topOf, Pinned.topAt, if_neg n, if_neg n', Site.top, List.cons.injEq, and_true] at e₆
  cases hT m₁ m₁' (xor_left e₆.1); cases hT m₂ m₂' (xor_left e₆.2)
  cases number_inj hG ma ma' (le_inj (number_lt hG ..) (number_lt hG ..) e₁); cases number_inj hG mb mb' (le_inj (number_lt hG ..) (number_lt hG ..) e₂)
  split_ifs at e₄ e₅ <;> cases e₄ <;> cases e₅ <;> rfl
theorem Atom.spell_inj (hG : G.Ok) (hT : T.Codes G) (g : w.Good) {a a' : Atom G} (h : a.Ok w (topOf T w μ)) (h' : a'.Ok w (topOf T w μ))
    (e : a.spell w (topOf T w μ) = a'.spell w (topOf T w μ)) : a = a' := by
  have hr : a.rank = a'.rank := by rw [← rank_eq h, e, rank_eq h']
  rcases a with ((_ | _ | _ | _ | _ | ⟨_, _, _, _⟩ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩ | _⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (⟨_, _, _, ⟨_, _, _, _⟩, _, _⟩ | ⟨_, ⟨_, _, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
  all_goals try exact h.elim
  all_goals
    rcases a' with ((_ | _ | _ | _ | _ | ⟨_, _, _, _⟩ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩ | _⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (⟨_, _, _, ⟨_, _, _, _⟩, _, _⟩ | ⟨_, ⟨_, _, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
    all_goals first | exact h'.elim | cases hr
  case whole.hash.rid.whole.hash.rid.refl parts row parts' row' => obtain ⟨rfl, rfl⟩ := rid_inj h.2 h'.2 (Spelt.h.inj e).2; rfl
  case whole.hash.context.whole.hash.context.refl =>
    simp only [Atom.spell, Spelt.h.injEq, List.cons.injEq, List.ofFn_inj, and_true, true_and] at e
    obtain ⟨rfl, rfl, rfl⟩ := e; obtain rfl := told_inj h.2 h'.2; rfl
  case more.half.more.half.refl => exact half_inj hG hT h h' e
  case more.coins.more.coins.refl =>
    simp only [Atom.spell, Spelt.p.injEq, List.cons.injEq, List.ofFn_inj, and_true, true_and] at e
    obtain ⟨rfl, e₁, e₂, e₃, rfl⟩ := e
    cases h.1.1.inj e₁; cases h.1.eq hT top_level h'.1
    rw [h.1.number hG h.2.1 h'.2.1 (le_inj (number_lt hG ..) (number_lt hG ..) e₂), h.1.number hG h.2.2.1 h'.2.2.1 (le_inj (number_lt hG ..) (number_lt hG ..) e₃)]
  case more.context.more.context.refl =>
    cases (Spelt.h.inj e).2
    obtain ⟨_, _, rfl, h⟩ := h; obtain ⟨_, _, rfl, h'⟩ := h'
    cases h.eq hT top_level h'; rfl
  case more.cohort.more.cohort.refl =>
    cases (Spelt.h.inj e).2
    rw [oneCommittee G w.1 _ _ _ hG g.2.injOn h h']
  all_goals
    simp only [Atom.spell, Spelt.h.injEq, Spelt.x.injEq, Spelt.p.injEq, List.cons.injEq, List.ofFn_inj, and_true, true_and] at e
    simp only [Atom.Ok] at h h'
    try casesm* _ ∧ _
    subst_vars
    congr
  all_goals first
    | (refine both_inj ?_ ?_ ?_ ?_ <;> assumption) | (refine two_inj ?_ ?_ ?_ ?_ <;> first | assumption | exact Placed.two ‹_›)
    | (refine g.2 ?_; assumption) | (refine fin_inj (by norm_num) ?_; assumption) | (refine blocks_inj (by norm_num) ?_; assumption)
    | (refine small_inj ?_ ?_ ?_ <;> assumption) | (refine counted_inj ?_ ?_ ?_ <;> assumption) | (refine purpose_inj ?_ ?_ ?_ ?_ ?_ <;> assumption)
    | (refine kept_inj ?_; assumption) | (refine kind_inj ?_; assumption) | (refine le_inj (n := 8) ?_ ?_ ?_ <;> assumption) | (refine le_inj (n := 2) ?_ ?_ ?_ <;> assumption)
    | (refine modulus_inj ?_; assumption) | exact absurd (modulus_inj ‹_›) (by decide)
theorem oneToOne : OneToOne := fun _ _ _ _ hG hT g _ _ _ e e' =>
  let ⟨a, b⟩ := Atom.of_input e; let ⟨a', b'⟩ := Atom.of_input e'
  Atom.spell_inj hG hT g a a' (Spelt.fn_inj (Atom.good hG a) (Atom.good hG a') (b.trans b'.symm))
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
