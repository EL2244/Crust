import Pingo.Game.Inner.Locks.Book

/-! # Pingo: behind the simulator of the game on keys, the front is stage 9 -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
open Ledger Seeds.Lock
variable {Γ : Family} {C : Finset (Party Γ)} {few : #C ≤ Γ.row.f} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s s₀ : St Γ}
  {vw pid : Dig} {x : Pingo.Scene Γ} {b : Serial} {L : Layout Γ} {j q : Place Γ} {p : Slot Γ} {i : Party Γ} {ξ : F} {f : Prop} {tab : Fips}
  {k : Seeds.Lock.Book (Label Γ) Γ.row.T F}

/-- At a closing the check values of the honest proofs are zero. -/
theorem closing_zero (r : Lasting.OnLine Γ.row) (g : Legal C l) (h : Proofs C part l s) (u : l.Allows C s.tapes s.pick (.part vw j p))
    (e : found l vw = some (x, pid, b, L)) (c : l.Closes C L vw j p) (a : Slot Γ) (m : L.S (x.item a).p ∉ C) :
    (x.item a).delta (s.at C L) L = 0 := by
  obtain ⟨e₁, e₂⟩ := found_some.1 e
  obtain ⟨-, z, e₃, -, v⟩ := g.backed (scene_mem e₁)
  cases e₂.symm.trans e₃
  obtain ⟨x', e₄, z, e₅, a', o, own⟩ := g.backed (responded g u e c m ⟨a, (v a).1.symm⟩)
  cases e₁.symm.trans e₄; cases e₂.symm.trans e₅
  cases (seat_inj r).1 ((v a').1.symm.trans (o.trans (v a).1))
  obtain ⟨c, n⟩ := (v a).2
  exact h.zero e₂ own rfl n
theorem simulate_part (r : Lasting.OnLine Γ.row) (g : Kept C l s) (pr : Proofs C part l s) (h : Booked few s₀ l s k)
    (u : l.Allows C s.tapes s.pick (.part vw j p)) (e : found l vw = some (x, pid, b, L)) {i} (hi : i = Γ.seat j b p)
    (n : k.scene (vw, L.S i) = some ⟨(named few s L x vw i).corruptᶜ, (named few s L x vw i).term, (named few s L x vw i).delta = 0⟩)
    (m : L.S i ∈ C → k.keys (vw, L.S i) = some (keyAt s.tapes L vw i)) : simulate (π := Γ.places) (f := Γ.row.f) (.part (vw, L.S i) j) k =
      if l.Closes C L vw j p ∧ x.Clears s.tapes L C then (if L.S i ∈ C then .pure (keyAt s.tapes L vw i) else Common.unif F).map fun ξ =>
        (some (ξ - before C l s L x vw i p), (k.keyed (vw, L.S i) ξ).noted (vw, L.S i) j (ξ - before C l s L x vw i p))
      else (Common.unif F).map fun a => (some a, k.noted (vw, L.S i) j a) := by
  subst hi
  have got := h.got (j := j) (p := p) r g.legal e
  have c₁ : (∀ q ∈ (named few s L x vw (Γ.seat j b p)).corruptᶜ, q ≠ j → k.parts (vw, L.S (Γ.seat j b p)) q ≠ none) ↔ l.Closes C L vw j p := by
    simp only [mem_compl, named_corrupt, got, Ne, Closes]
    exact forall₃_congr fun q _ _ => by rw [got_eq_none (x := .part vw q p), not_not]
  have c₂ ξ : (named few s L x vw (Γ.seat j b p)).term + ξ - k.earlier (vw, L.S (Γ.seat j b p)) = ξ - before C l s L x vw (Γ.seat j b p) p := by
    rw [named_term, Seeds.Lock.Book.earlier, before, sub_eq_sub_iff_add_eq_add, add_comm _ ξ, add_assoc, add_right_inj, neg_add_eq_iff_eq_add,
      ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [got]; split_ifs with o
    · rw [got_eq_none.2 fun d => honest_has g.legal d e o, Option.getD_none, add_zero]
    · rw [zero_add]
  have c₃ : k.draw (vw, L.S (Γ.seat j b p)) = if L.S (Γ.seat j b p) ∈ C then .pure (keyAt s.tapes L vw (Γ.seat j b p)) else Common.unif F := by
    rw [Seeds.Lock.Book.draw]; split_ifs with o
    · rw [m o]; rfl
    · rw [h.keys _ o]
      rcases d : s.key vw (L.S (Γ.seat j b p)) with _ | ξ
      · rfl
      · obtain ⟨x', pid', b', L', q, -, e', o', -, -, ⟨-, a, o₁, o₂⟩, -⟩ := g.keys _ _ _ d
        cases e.symm.trans e'; cases L.S.injective o'; cases (seat_inj r).1 o₁
        exact (u.1 (o₂ j (honest_part g.legal u e))).elim
  simp only [simulate, n, Option.elim_some]
  rw [if_pos ⟨by simpa using honest_part g.legal u e, (got j).trans (got_eq_none.2 u.1)⟩]
  by_cases c : l.Closes C L vw j p
  · rw [if_pos (c₁.2 c)]
    have z := named_delta few s L x vw (Γ.seat j b p) (closing_zero r g.legal pr u e c)
    by_cases d : x.Clears s.tapes L C
    · rw [if_pos (z.2 d), if_pos ⟨c, d⟩, c₃]; simp only [c₂]
    · rw [if_neg (mt z.1 d), if_neg fun o => d o.2]
      conv_rhs => rw [← unif_map_equiv (Equiv.subRight (k.earlier (vw, L.S (Γ.seat j b p)))), PMF.map_comp]
      rfl
  · rw [if_neg (mt c₁.1 c), if_neg fun o => c o.1]

theorem sim_step (r : Lasting.OnLine Γ.row) (z : Bytes ⊕ Inner Γ) (g : Kept C l s) (pr : Proofs C part l s) (h : Booked few s₀ l s k) :
    (under simulate (front few key part) z (((l, f, s), tab), k)).map (fun v => (v.1, v.2.1)) = hostAt 9 C key part z ((l, f, s), tab) ∧
    ∀ v ∈ (under simulate (front few key part) z (((l, f, s), tab), k)).support, Booked few s₀ v.2.1.1.1 v.2.1.1.2.2 v.2.2 := by
  rcases plain_or z with c | ⟨vw, j, p, rfl⟩ | ⟨vw, i, ξ, rfl⟩
  · rw [under_sample _ (front_plain c _), PMF.map_comp]
    refine ⟨PMF.map_id _, fun v hv => ?_⟩
    obtain ⟨v', hv', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    rcases guarded_cases (look := fun s : St Γ => (s.tapes, s.pick)) hv' with ⟨e, e'⟩ | ⟨y, a, rfl, -, u, e, m⟩
    · simp only [e, e']; exact h
    · have fr := (frame C key part l y s).law tab _ m
      have n v j p : y ≠ .part v j p := fun o => c _ rfl (o ▸ trivial)
      simp only [e]; exact h.keep g.legal u n fr.tapes fr.hid (fr.key n)
  · by_cases u : l.Allows C s.tapes s.pick (.part vw j p)
    · obtain ⟨x, pid, b, L, e⟩ := found_part u
      obtain ⟨k', e₁, h', n, m⟩ := h.name e (Γ.seat j b p)
      simp only [under, front_part u e, ask, lawWith_call_seq, e₁, PMF.pure_bind, simulate_part r g pr h' u e rfl n m, hostAt_allowed u,
        nine_part e, lawWith_pure]
      by_cases c : l.Closes C L vw j p ∧ x.Clears s.tapes L C
      · simp only [if_pos c, PMF.bind_map, PMF.map_comp, comp_def, after, Option.getD_some, sub_add_cancel, PMF.map_bind, PMF.pure_map]
        refine ⟨rfl, fun v hv => ?_⟩
        obtain ⟨ξ, hξ, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
        rw [(PMF.mem_support_pure_iff _ _).1 hv]
        refine (h'.keyed (by simp [n]) fun o => ?_).noted r g.legal u e _
        rw [if_pos o, PMF.mem_support_pure_iff] at hξ
        rw [hξ, m o]
      · simp only [if_neg c, PMF.bind_map, PMF.map_comp, comp_def, after, Option.getD_some, PMF.map_bind, PMF.pure_map]
        refine ⟨rfl, fun v hv => ?_⟩
        obtain ⟨a, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
        rw [(PMF.mem_support_pure_iff _ _).1 hv]
        exact h'.noted r g.legal u e _
    · rw [under_sample _ (front_refused u), PMF.pure_map, PMF.pure_map, hostAt_refused u]
      exact ⟨rfl, fun v hv => by rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact h⟩
  · rw [hostAt_allowed (x := .tryKey vw i ξ) trivial, nine_try, lawWith_pure, PMF.pure_map]
    by_cases c : ∃ x pid b L, found l vw = some (x, pid, b, L) ∧ ∃ q, L.S q = i ∧ i ∉ C ∧ q ∈ Γ.keepers b
    · obtain ⟨x, pid, b, L, e, q, rfl, hq, hk⟩ := c
      obtain ⟨k', e₁, h', -⟩ := h.name e q
      simp only [under, front_try e hq hk, ask, lawWith_call_seq, e₁, PMF.pure_bind]
      simp only [simulate, PMF.pure_bind, lawWith_pure, PMF.pure_map, h'.keys (vw, L.S q) hq]
      have t : tried C l s vw x b L q (if s.key vw (L.S q) = some ξ then some ξ else none) =
          (if s.key vw (L.S q) = some ξ then ((l.scene vw).bind (l.place ·.ct)).bind fun y =>
            (s.locks vw).bind fun u => if e : ∃ p, y.2.2.S p = L.S q then some (u e.choose) else none else none, s) := by
        split_ifs with d
        · obtain ⟨x', pid', b', L', q', u, e', o, -, -, rel, -, o₁, o₂⟩ := g.keys _ _ _ d
          cases e.symm.trans e'; cases L.S.injective o
          have ex : ∃ p, L.S p = L.S q := ⟨q, rfl⟩
          simp only [tried, reduceCtorEq, if_false, if_pos rel, (found_some.1 e).1, (found_some.1 e).2, Option.bind_some, o₁, o₂,
            dif_pos ex, L.S.injective ex.choose_spec]
        · simp only [tried, if_true]
      rw [t]
      exact ⟨rfl, fun v hv => by
        rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact h'.keep (y := .tryKey ..) g.legal trivial nofun rfl rfl rfl⟩
    · have m := front_miss (s := s) (few := few) (key := key) (part := part) (ξ := ξ) (f := f) (t := tab) fun x pid b L e k => c ⟨x, pid, b, L, e, k⟩
      rw [under, m, lawWith_pure, PMF.pure_map, PMF.pure_map, if_neg fun d => let ⟨x, pid, b, L, q, _, e, o₁, o₂, o₃, _⟩ := g.keys _ _ _ d
        c ⟨x, pid, b, L, e, q, o₁, o₂, o₃⟩]
      exact ⟨rfl, fun v hv => by
        rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact h.keep (y := .tryKey ..) g.legal trivial nofun rfl rfl rfl⟩
end Pingo.Game.Locks
