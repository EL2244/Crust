import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Balance for looped pads (Proposition 1(a)), given witnesses. -/
open Finset

namespace LatticeCommitment.Pads

/-- Pads and padded values live modulo M₀ = 2^72. -/
abbrev ZM := ZMod (2 ^ 72)

variable {L C Z R : Type*} (link : ZM → Z → L) (com : ZM × L × L → R → C)

/-- The witness of a leaf: its value, the openings of its incoming and outgoing links, and the randomness of cv. -/
structure Leaf (Z R : Type*) where
  v : ℤ
  sIn : ZM
  ζIn : Z
  sOut : ZM
  ζOut : Z
  r : R

/-- The message (z, incoming link, outgoing link) to which a leaf's proof opens cv. -/
def Leaf.msg (w : Leaf Z R) : ZM × L × L := (w.v + w.sIn - w.sOut, link w.sIn w.ζIn, link w.sOut w.ζOut)

/-- The witness of the close: an opening of every cv and a matching of the links. -/
structure Close (n : ℕ) (L R : Type*) where
  msg : Fin n → ZM × L × L
  r : Fin n → R
  π : Equiv.Perm (Fin n)

variable {n : ℕ}

/-- Every witness satisfies its relation. -/
structure Valid (b : ℤ) (cv : Fin n → C) (w : Fin n → Leaf Z R) (c : Close n L R) : Prop where
  size : n ≤ 4096
  balance_range : |b| < 2 ^ 63
  value_range : ∀ i, |(w i).v| < 2 ^ 55
  leaf : ∀ i, cv i = com ((w i).msg link) (w i).r
  opens : ∀ i, cv i = com (c.msg i) (c.r i)
  total : ∑ i, (c.msg i).1 = b
  matched : ∀ i, (c.msg i).2.1 = (c.msg (c.π i)).2.2

/-- Two openings of one commitment to different messages. -/
def Collision {M R C : Type*} (f : M → R → C) (m : M) (r : R) (m' : M) (r' : R) : Prop := m ≠ m' ∧ f m r = f m' r'

/-- **Proposition 1(a), given witnesses.** The values add up to b over the integers, or the two openings of some cv,
or of some matched link, have different messages. -/
theorem pads_balance {b : ℤ} {cv : Fin n → C} {w : Fin n → Leaf Z R} {c : Close n L R} (h : Valid link com b cv w c) :
    ∑ i, (w i).v = b ∨ (∃ i, Collision com ((w i).msg link) (w i).r (c.msg i) (c.r i)) ∨
      ∃ i, Collision link (w i).sIn (w i).ζIn (w (c.π i)).sOut (w (c.π i)).ζOut := by
  by_contra hc
  simp only [not_or, not_exists, Collision, not_and] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  have e1 : ∀ i, (w i).msg link = c.msg i := fun i => by
    by_contra e; exact h1 i e ((h.leaf i).symm.trans (h.opens i))
  have e2 : ∀ i, (w i).sIn = (w (c.π i)).sOut := fun i => by
    by_contra e
    have := h.matched i
    rw [← e1, ← e1] at this
    exact h2 i e this
  have e3 : ((∑ i, (w i).v - b : ℤ) : ZM) = 0 := by
    have := h.total
    simp only [← e1, Leaf.msg, sum_sub_distrib, sum_add_distrib, e2, Equiv.sum_comp c.π fun i => (w i).sOut,
      add_sub_cancel_right] at this
    push_cast; rw [this, sub_self]
  refine h0 (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e3) ?_))
  have a1 : |∑ i, (w i).v| ≤ n * 2 ^ 55 := (abs_sum_le_sum_abs _ _).trans <| by
    simpa using sum_le_sum (s := univ) fun i _ => (h.value_range i).le
  have a2 := h.size
  have a3 := abs_lt.1 h.balance_range
  rw [abs_le] at a1
  rw [abs_lt]; push_cast; omega

/-- A commitment that binds perfectly has no collision. -/
theorem not_collision {M R C : Type*} {f : M → R → C} (h : ∀ m r m' r', f m r = f m' r' → m = m') (m r m' r') :
    ¬ Collision f m r m' r' := fun e => e.1 (h _ _ _ _ e.2)

/-- With commitments that bind perfectly, the values add up. -/
theorem pads_balance_binding {b : ℤ} {cv : Fin n → C} {w : Fin n → Leaf Z R} {c : Close n L R}
    (hl : ∀ s ζ s' ζ', link s ζ = link s' ζ' → s = s') (hc : ∀ m r m' r', com m r = com m' r' → m = m')
    (h : Valid link com b cv w c) : ∑ i, (w i).v = b :=
  (pads_balance link com h).resolve_right fun h =>
    h.elim (fun ⟨_, e⟩ => not_collision hc _ _ _ _ e) fun ⟨_, e⟩ => not_collision hl _ _ _ _ e

/-- Completeness: a loop of up to 4,096 honest leaves is valid, for any commitments, pads and randomness. -/
theorem pads_complete (hn : n + 1 ≤ 4096) {v : Fin (n + 1) → ℤ} (hv : ∀ i, |v i| < 2 ^ 55) (hb : |∑ i, v i| < 2 ^ 63)
    (s : Fin (n + 1) → ZM) (ζ : Fin (n + 1) → Z) (r : Fin (n + 1) → R) :
    let w (i) : Leaf Z R := ⟨v i, s (i - 1), ζ (i - 1), s i, ζ i, r i⟩
    Valid link com (∑ i, v i) (fun i => com ((w i).msg link) (r i)) w ⟨fun i => (w i).msg link, r, Equiv.subRight 1⟩ :=
  ⟨hn, hb, hv, fun _ => rfl, fun _ => rfl, by
    simp [Leaf.msg, sum_sub_distrib, sum_add_distrib, show ∑ i, s (i - 1) = ∑ i, s i from Equiv.sum_comp (Equiv.subRight 1) s],
    fun _ => rfl⟩

/-- Without the matching of links, one leaf of value 0 closes to any balance. Every other equation of Valid holds, and the
close opens cv exactly as the leaf does. -/
theorem unmatched_links_create_value (b : ℤ) (ζ : Z) (r : R) :
    let w : Fin 1 → Leaf Z R := fun _ => ⟨0, b, ζ, 0, ζ, r⟩
    let c : Close 1 L R := ⟨fun i => (w i).msg link, fun _ => r, 1⟩
    let cv (i) := com ((w i).msg link) (w i).r
    ∑ i, (w i).v = 0 ∧ (∀ i, cv i = com (c.msg i) (c.r i)) ∧ ∑ i, (c.msg i).1 = b ∧
      ∀ i, ¬ Collision com ((w i).msg link) (w i).r (c.msg i) (c.r i) := by
  simp [Leaf.msg, Collision]

#print axioms pads_balance
#print axioms pads_balance_binding
#print axioms pads_complete
#print axioms unmatched_links_create_value
end LatticeCommitment.Pads
