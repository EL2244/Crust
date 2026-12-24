import Pingo.Game.Inner.Scoring.Fits

/-! # Pingo: new bits, coins and scores are uniform among the values that fit -/
noncomputable section
namespace Pingo.Game.Scoring
open Classical Finset Function
open Common Coin Relation Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {l : Ledger Γ} {s : St Γ} {n : ℕ} {pid : Dig} {L : Layout Γ} {T : Tapes Γ}

variable (C l s pid L) in
/-- The last score of an attempt at stage 13, from the bits of the coin. -/
def lastOf (b k : Serial) (e : CoinBits Γ.row.nE) : Score :=
  (((Γ.row.coin e : ℤ) + ∑ p ∈ Γ.actives b with L.S p ∉ C, (s.late pid b k p).elim 0 (·.score) : ℤ) : Score) -
    (l.got (.coins pid)).elim 0 (· b k) + ∑ p ∈ Γ.actives b,
      if L.S p ∈ C then (Coin.mask p (bitsAt s.tapes L pid b k p) : Score) else -(l.scored pid b k p).elim 0 (·.2)
theorem even_pool (e : l.layout pid = none) : EvenFibres (Fits n C l s) fun ω => bitsOf ω.2 pid :=
  even_of pid (fun _ w => w) fun v v' => ⟨id, Equiv.swap v v', injective_id, Equiv.injective _, fun _ w =>
    ⟨by simp [e], fun h => ⟨by simp [show w = v from h], by simp [e]⟩⟩⟩
section Shift
variable {w w' : Bits Γ} {δ : Serial → Serial → Place Γ → Score} (h : ∀ b k p, maskOf C L T pid b k p (w' b k p) =
  maskOf C L T pid b k p (w b k p) + if L.S p ∈ C then 0 else δ b k p) (e e' : Fairs Γ)
include h
theorem coinsOf_shift (b k : Serial) : coinsOf C L T pid e' w' b k = coinsOf C L T pid e w b k +
    ((Γ.row.coin (e' b k) : Score) - Γ.row.coin (e b k) + ∑ p ∈ Γ.actives b, if L.S p ∈ C then 0 else δ b k p) := by
  simp only [coinsOf, masked, h, sum_add_distrib]; push_cast; ring
theorem shown_shift (t : T = s.tapes) (c : ∀ b k, (Γ.row.coin (e' b k) : Score) - Γ.row.coin (e b k) +
    (∑ p ∈ Γ.actives b, if L.S p ∈ C then 0 else δ b k p) = 0) (o : ∀ b k p, l.scored pid b k p ≠ none → δ b k p = 0)
    (f : Shown C l s pid L e w) : Shown C l s pid L e' w' := by
  subst t
  have : coinsOf C L s.tapes pid e' w' = coinsOf C L s.tapes pid e w := by funext b k; rw [coinsOf_shift h e e', c, add_zero]
  refine ⟨this ▸ f.1, fun b k p y u => ?_⟩
  rw [h, o b k p (by simp [Option.mem_def.1 u]), ite_self, add_zero]; exact f.2 b k p y u
end Shift
variable (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (hL : l.layout pid = some L)
include r few hL
theorem even_coins (h : Legal C l) (c : l.got (.coins pid) = none) :
    EvenFibres (Fits n C l s) fun ω => coinsOf C L s.tapes pid (ω.1 pid) (bitsOf ω.2 pid) := by
  refine even_of pid (coinsOf C L s.tapes pid) fun v v' => ?_
  choose j act hon using fun b : Serial => exists_honest_active r few L b
  obtain ⟨τ, i, m⟩ := exists_shift r few L s.tapes pid fun b k p => if p = j b then v' b k - v b k else 0
  refine ⟨id, τ, injective_id, i, fun e w => ⟨fun b k p a u q L' hL' => ?_, fun q => ⟨?_, fun L' _ _ => ⟨by simp [c], ?_⟩⟩⟩⟩
  · cases hL.symm.trans hL'; exact (m w).1 b k p a u q
  · funext b k
    rw [coinsOf_shift (m w).2 e, q, sum_eq_single_of_mem (j b) (mem_actives.2 (act b)) fun p _ q => by simp [q]]
    simp [hon]
  · exact fun b k p y u => (got_eq_none.1 c (of_scored h u).1).elim
variable {b k : Serial} {j : Place Γ} (act : Γ.Active b j) (hon : L.S j ∉ C) (new : l.scored pid b k j = none)
include act hon new
theorem even_score (y : ℤ) {i : Place Γ} (act' : Γ.Active b i) (hon' : L.S i ∉ C) (ne : i ≠ j) (new' : l.scored pid b k i = none) :
    EvenFibres (Fits n C l s) fun ω => shown y (maskOf C L s.tapes pid b k j (bitsOf ω.2 pid b k j)) := by
  refine even_of pid (fun _ w => shown y (maskOf C L s.tapes pid b k j (w b k j))) fun v v' => ?_
  obtain ⟨τ, inj, m⟩ := exists_shift r few L s.tapes pid fun b' k' p =>
    (if (b', k', p) = (b, k, j) then v - v' else 0) + if (b', k', p) = (b, k, i) then v' - v else 0
  refine ⟨id, τ, injective_id, inj, fun e w => ⟨fun b k p a u q L' hL' => ?_, fun q => ⟨?_, fun L' hL' => ?_⟩⟩⟩
  · cases hL.symm.trans hL'; exact (m w).1 b k p a u q
  · simp only [(m w).2, ← q, Coin.shown]; simp [hon, ne.symm]; ring
  · cases hL.symm.trans hL'
    refine shown_shift (m w).2 _ _ rfl (fun b' k' => ?_) fun b' k' p u => ?_
    · by_cases q : (b', k') = (b, k)
      · cases q
        rw [sum_eq_add_of_mem j i (mem_actives.2 act) (mem_actives.2 act') ne.symm fun p _ q => by simp [q]]
        simp [hon, hon', ne, ne.symm]
      · have p' : ∀ p p' : Place Γ, (b', k', p) ≠ (b, k, p') := fun p p' e => q (by cases e; rfl)
        simp [p']
    · rw [if_neg, if_neg, add_zero] <;> intro q <;> cases q
      exacts [u new', u new]
theorem even_last : EvenFibres (Fits n C l s) fun ω => ω.1 pid b k := by
  refine even_of pid (fun e _ => e b k) fun v v' => ?_
  obtain ⟨τ, inj, m⟩ := exists_shift r few L s.tapes pid fun b' k' p =>
    if (b', k', p) = (b, k, j) then (Γ.row.coin v : Score) - Γ.row.coin v' else 0
  refine ⟨fun e b' k' => if (b', k') = (b, k) then Equiv.swap v v' (e b' k') else e b' k', τ, fun e e' q => funext₂ fun b' k' => ?_,
    inj, fun e w => ⟨fun b k p a u q L' hL' => ?_, fun q => ⟨by simp [show e b k = v from q], fun L' hL' => ?_⟩⟩⟩
  · have := congrFun₂ q b' k'
    dsimp only at this; split_ifs at this
    exacts [Equiv.injective _ this, this]
  · cases hL.symm.trans hL'; exact (m w).1 b k p a u q
  · cases hL.symm.trans hL'
    refine shown_shift (m w).2 _ _ rfl (fun b' k' => ?_) fun b' k' p u => if_neg fun q => by cases q; exact u new
    by_cases q' : (b', k') = (b, k)
    · cases q'
      rw [sum_eq_single_of_mem j (mem_actives.2 act) fun p _ q => by simp [q]]
      simp [hon, show e b k = v from q]
    · have p' : ∀ p p' : Place Γ, (b', k', p) ≠ (b, k, p') := fun p p' e => q' (by cases e; rfl)
      simp only [if_neg q', if_neg (p' _ _), ite_self, sum_const_zero, sub_self, add_zero]
omit r few in
/-- The last score follows from the coin and what was shown. -/
theorem last_score {e w} (f : Shown C l s pid L e w) (c : l.Has (.coins pid)) (hb : b < L.blocks) (hk : k < L.size) (y : Late Γ)
    (all : ∀ p ∈ Γ.actives b, L.S p ∉ C → p ≠ j → l.scored pid b k p ≠ none) :
    shown y.score (maskOf C L s.tapes pid b k j (w b k j)) = lastOf C l (s.keep pid b k j y) pid L b k (e b k) := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (got_isSome.2 c)
  have (p) (hp : p ∈ Γ.actives b) : (if L.S p ∈ C then (Coin.mask p (bitsAt s.tapes L pid b k p) : Score) else
      -(l.scored pid b k p).elim 0 (·.2)) = maskOf C L s.tapes pid b k p (w b k p) -
      ((if L.S p ∉ C then ((s.keep pid b k j y).late pid b k p).elim 0 (·.score) else 0 : ℤ) : Score) +
        if p = j then shown y.score (maskOf C L s.tapes pid b k j (w b k j)) else 0 := by
    have sc : ((s.keep pid b k j y).late pid b k p).elim 0 (·.score) = if p = j then y.score else scoreAt s pid b k p := by
      simp only [scoreAt, St.keep, Prod.mk.injEq, true_and]; split_ifs <;> rfl
    rw [sc]
    by_cases q : p = j
    · subst q; simp only [hon, new, Coin.shown, if_true, if_false, not_false_eq_true, Option.elim]; ring
    by_cases u : L.S p ∈ C
    · simp only [q, u, maskOf_corrupt u, if_true, if_false, not_true_eq_false]; push_cast; ring
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (all p hp u q)
      simp only [q, u, hz, ← f.2 b k p z hz, Coin.shown, if_true, if_false, not_false_eq_true, Option.elim]; ring
  rw [lastOf, show (s.keep pid b k j y).tapes = s.tapes from rfl, sum_congr rfl this, hd, ← f.1 d hd]
  simp only [Option.elim, cutTo, hb, hk, and_self, if_true, coinsOf, masked, sum_filter, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
    mem_actives, act]
  push_cast; ring
end Pingo.Game.Scoring
