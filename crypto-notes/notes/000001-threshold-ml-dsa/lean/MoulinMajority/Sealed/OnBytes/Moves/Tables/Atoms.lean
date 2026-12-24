import MoulinMajority.Sealed.OnBytes.Moves.Tables.Spell
/-! # An input names one atom -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
variable {T : Site} {w : Pinned G} {μ : Low → Mask}
/-- The first bytes under the masks μ. -/
abbrev topOf (T : Site) (μ : Low → Mask) (m : Made) : Bytes := T.top (μ (block 62 m.cx 0)) m
theorem half_inj (hG : G.Ok) (hT : T.Codes G) (g : w.Good) {k k' a a' b b' h h'} (u : (Atom.more (.half k a b h)).Ok T w (topOf T μ)) (u' : (Atom.more (.half k' a' b' h')).Ok T w (topOf T μ))
    (e : (Atom.more (.half k a b h)).spell T w (topOf T μ) = (Atom.more (.half k' a' b' h')).spell T w (topOf T μ)) : (Atom.more (.half k a b h) : Atom G) = .more (.half k' a' b' h') := by
  obtain ⟨⟨cx, ρ₁, ρ₂⟩, c₁, c₂⟩ := h; obtain ⟨⟨cx', ρ₁', ρ₂'⟩, c₁', c₂'⟩ := h'
  simp only [Atom.spell, Atom.Ok, Spelt.p.injEq, List.ofFn_inj, true_and] at e u u'
  obtain ⟨rfl, e⟩ := e
  have small (j : Party G) : G.point j < 256 ^ 1 := by have := (hG.1 j).2; omega
  obtain ⟨rfl, rfl, ma, mb, -⟩ | ⟨n, l, ma, mb, m₁, m₂, -⟩ := u <;> obtain ⟨rfl, rfl, ma', mb', -⟩ | ⟨n', l', ma', mb', m₁', m₂', -⟩ := u'
  · simp only [if_true, List.cons.injEq, List.ofFn_inj, and_true] at e
    obtain ⟨e₁, e₂, e₃, rfl, rfl⟩ := e
    cases g.cx ⟨a, ma⟩ ⟨a', ma'⟩ e₃
    rw [(hG.2 _).1.injOn ma ma' (le_inj (small _) (small _) e₁), (hG.2 _).1.injOn mb mb' (le_inj (small _) (small _) e₂)]
  · rw [if_pos rfl, if_neg n'] at e; simpa [le_length] using congrArg List.length (List.cons.inj e).1
  · rw [if_pos rfl, if_neg n] at e; simpa [le_length] using congrArg List.length (List.cons.inj e).1
  rw [if_neg n, if_neg n'] at e
  simp only [List.cons.injEq, List.ofFn_inj, and_true] at e
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  obtain ⟨e₆, rfl⟩ := List.append_inj e₃ rfl
  simp only [topOf, Site.top, List.cons.injEq, and_true] at e₆
  cases hT.2 m₁ m₁' (xor_left e₆.1); cases hT.2 m₂ m₂' (xor_left e₆.2)
  cases number_inj hG ma ma' (le_inj (number_lt hG ..) (number_lt hG ..) e₁); cases number_inj hG mb mb' (le_inj (number_lt hG ..) (number_lt hG ..) e₂)
  split_ifs at e₄ e₅ <;> cases e₄ <;> cases e₅ <;> rfl
theorem Atom.spell_inj (hG : G.Ok) (hT : T.Codes G) (g : w.Good) {a a' : Atom G} (h : a.Ok T w (topOf T μ)) (h' : a'.Ok T w (topOf T μ))
    (e : a.spell T w (topOf T μ) = a'.spell T w (topOf T μ)) : a = a' := by
  have hr : a.rank = a'.rank := by rw [← rank_eq h, e, rank_eq h']
  rcases a with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (⟨_, _, _, ⟨_, _, _⟩, _, _⟩ | ⟨_, ⟨_, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
  all_goals try exact h.elim
  all_goals
    rcases a' with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (⟨_, _, _, ⟨_, _, _⟩, _, _⟩ | ⟨_, ⟨_, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
    all_goals first | exact h'.elim | cases hr
  case whole.hash.rid.whole.hash.rid.refl parts row parts' row' =>
    simp only [Atom.spell] at e
    obtain c | ⟨c, u, rfl, m, -⟩ := h <;> obtain c' | ⟨c', u', rfl, m', -⟩ := h'
    · rw [if_pos c, if_pos c'] at e; obtain ⟨rfl, rfl⟩ := rid_inj c.2 c'.2 (Spelt.h.inj e).2; rfl
    · rw [if_pos c, if_neg c'] at e; exact absurd (Spelt.h.inj e).1 (by decide)
    · rw [if_neg c, if_pos c'] at e; exact absurd (Spelt.h.inj e).1 (by decide)
    · rw [if_neg c, if_neg c'] at e; rw [u, u', g.bytes m m' (List.cons.inj (Spelt.h.inj e).2).1]
  case more.half.more.half.refl => exact half_inj hG hT g h h' e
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
theorem oneToOne : OneToOne := fun _ _ _ _ hG hT g _ _ _ e e' =>
  let ⟨a, b⟩ := Atom.of_input e; let ⟨a', b'⟩ := Atom.of_input e'
  Atom.spell_inj hG hT g a a' (Spelt.fn_inj (Atom.good a) (Atom.good a') (b.trans b'.symm))
end MoulinMajority.Sealed.OnBytes.Moves.Making
