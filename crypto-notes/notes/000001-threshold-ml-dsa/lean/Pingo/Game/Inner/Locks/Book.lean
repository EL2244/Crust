import Pingo.Game.Inner.Locks.Held
import Pingo.Game.Inner.Locks.Proofs
import Pingo.Seeds.Proof.Lock

/-! # Pingo: the book of the simulator of the game on keys, beside the ledger -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
open Ledger Seeds.Lock
variable {Γ : Family} {C : Finset (Party Γ)} {few : #C ≤ Γ.row.f} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s s' s₀ : St Γ}
  {vw pid : Dig} {x : Pingo.Scene Γ} {b : Serial} {L : Layout Γ} {j q : Place Γ} {p : Slot Γ} {i : Party Γ} {ξ : F} {y : Inner Γ}
  {a : y.Ans} {k : Seeds.Lock.Book (Label Γ) Γ.row.T F}

variable (few s₀) in
structure Booked (l : Ledger Γ) (s : St Γ) (k : Seeds.Lock.Book (Label Γ) Γ.row.T F) : Prop where
  tapes : s.tapes = s₀.tapes
  hid : s.hid = s₀.hid
  scene : ∀ w u, k.scene w = some u → ∃ z, Names few l s₀ w z ∧ u = ⟨z.corruptᶜ, z.term, z.delta = 0⟩ ∧
    (w.2 ∈ C → k.keys w = some (value (without z.keeper z.key)))
  unnamed : ∀ w, k.scene w = none → k.keys w = none
  keys : ∀ w, w.2 ∉ C → k.keys w = s.key w.1 w.2
  parts : ∀ w j a, k.parts w j = some a ↔ ∃ p, Slotted l w j p ∧ ⟨.part w.1 j p, a⟩ ∈ l
theorem Booked.keep (h : Booked few s₀ l s k) (g : Legal C l) (u : l.Allows C s.tapes s.pick y) (n : ∀ v j p, y ≠ .part v j p)
    (e : s'.tapes = s.tapes) (e' : s'.hid = s.hid) (e'' : s'.key = s.key) : Booked few s₀ (⟨y, a⟩ :: l) s' k := by
  refine ⟨e.trans h.tapes, e'.trans h.hid, fun w v m => (h.scene w v m).imp fun z c => ⟨c.1.keep u, c.2⟩, h.unnamed, e'' ▸ h.keys,
    fun w j a => (h.parts w j a).trans ⟨fun ⟨p, c, d⟩ => ⟨p, c.keep u, List.mem_cons_of_mem _ d⟩, fun ⟨p, c, d⟩ => ?_⟩⟩
  have d' := (List.mem_cons.1 d).resolve_left fun o => n _ _ _ (congrArg Sigma.fst o).symm
  exact ⟨p, c.back g u ⟨_, d'⟩, d'⟩
/-- The book after a label is named. -/
theorem Booked.name (h : Booked few s₀ l s k) (e : found l vw = some (x, pid, b, L)) (q : Place Γ) : ∃ k',
    simulate (.name (vw, L.S q) (named few s L x vw q)) k = .pure (none, k') ∧ Booked few s₀ l s k' ∧
    k'.scene (vw, L.S q) = some ⟨(named few s L x vw q).corruptᶜ, (named few s L x vw q).term, (named few s L x vw q).delta = 0⟩ ∧
    (L.S q ∈ C → k'.keys (vw, L.S q) = some (keyAt s.tapes L vw q)) := by
  have c := named_congr few s₀ L x vw q h.tapes h.hid
  rcases o : k.scene (vw, L.S q) with _ | u
  · refine ⟨⟨update k.scene (vw, L.S q) (some ⟨(named few s L x vw q).corruptᶜ, (named few s L x vw q).term, (named few s L x vw q).delta = 0⟩),
      k.parts, update k.keys (vw, L.S q) (if (named few s L x vw q).keeper ∈ (named few s L x vw q).corrupt then
        some (value (without (named few s L x vw q).keeper (named few s L x vw q).key)) else none)⟩,
      by simp only [simulate, o, if_true], ⟨h.tapes, h.hid, fun w u m => ?_, fun w m => ?_, fun w m => ?_, h.parts⟩,
      update_self .., fun m => by simp only [update_self, named_keeper, named_corrupt, m, if_true, named_key]⟩
    all_goals by_cases d : w = (vw, L.S q)
    · subst d
      simp only [update_self, Option.some.injEq] at m
      exact ⟨_, ⟨x, pid, b, L, q, e, rfl, c⟩, m.symm, fun m => by simp only [update_self, named_keeper, named_corrupt, show L.S q ∈ C from m, if_true]⟩
    · simpa only [update_of_ne d] using h.scene w u (by simpa only [update_of_ne d] using m)
    · subst d; simp at m
    · simpa only [update_of_ne d] using h.unnamed w (by simpa only [update_of_ne d] using m)
    · subst d
      simp only [update_self, named_keeper, named_corrupt, m, if_false]
      exact (h.unnamed _ o).symm.trans (h.keys _ m)
    · simpa only [update_of_ne d] using h.keys w m
  · obtain ⟨z, n, rfl, m⟩ := h.scene _ u o
    cases (n.eq e).trans c.symm
    exact ⟨k, by simp only [simulate, o, reduceCtorEq, if_false], h, o, m⟩
theorem Booked.got (r : Lasting.OnLine Γ.row) (h : Booked few s₀ l s k) (g : Legal C l) (e : found l vw = some (x, pid, b, L)) (q : Place Γ) :
    k.parts (vw, L.S (Γ.seat j b p)) q = l.got (.part vw q p) := Option.ext fun a => by
  rw [h.parts, g.got_iff (x := .part vw q p) trivial]
  exact ⟨fun ⟨p', c, d⟩ => c.eq r e ▸ d, fun d => ⟨p, ⟨x, pid, b, L, e, rfl⟩, d⟩⟩
/-- The book after a part. -/
theorem Booked.noted (r : Lasting.OnLine Γ.row) (h : Booked few s₀ l s k) (g : Legal C l) (u : l.Allows C s.tapes s.pick (.part vw j p))
    (e : found l vw = some (x, pid, b, L)) (a : F) : Booked few s₀ (⟨.part vw j p, a⟩ :: l) s (k.noted (vw, L.S (Γ.seat j b p)) j a) := by
  refine ⟨h.tapes, h.hid, fun w v m => (h.scene w v m).imp fun z c => ⟨c.1.keep u, c.2⟩, h.unnamed, h.keys, fun w j' a' => ?_⟩
  by_cases c : w = (vw, L.S (Γ.seat j b p)) ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := c
    simp only [Seeds.Lock.Book.noted, update_self, Option.some.injEq]
    refine ⟨fun o => ⟨p, ⟨x, pid, b, L, found_keep u e, rfl⟩, o ▸ List.mem_cons_self⟩, fun ⟨p', c, d⟩ => ?_⟩
    cases c.eq r (found_keep u e)
    rcases List.mem_cons.1 d with o | o
    · cases o; rfl
    · exact (u.1 ⟨_, o⟩).elim
  · have : (k.noted (vw, L.S (Γ.seat j b p)) j a).parts w j' = k.parts w j' := by
      by_cases d : w = (vw, L.S (Γ.seat j b p))
      · subst d; simp only [Seeds.Lock.Book.noted, update_self, update_of_ne fun o => c ⟨rfl, o⟩]
      · simp only [Seeds.Lock.Book.noted, update_of_ne d]
    rw [this, h.parts]
    refine ⟨fun ⟨p, c, d⟩ => ⟨p, c.keep u, List.mem_cons_of_mem _ d⟩, fun ⟨p', ⟨x', pid', b', L', e', o⟩, d⟩ => ?_⟩
    rcases List.mem_cons.1 d with d' | d'
    · obtain ⟨vw', i'⟩ := w
      cases d'; cases e'.symm.trans (found_keep u e)
      exact (c ⟨congrArg _ o.symm, rfl⟩).elim
    · exact ⟨p', Slotted.back g u ⟨_, d'⟩ ⟨x', pid', b', L', e', o⟩, d'⟩
/-- The book after the key is drawn. -/
theorem Booked.keyed (h : Booked few s₀ l s k) (n : k.scene (vw, i) ≠ none) (c : i ∈ C → k.keys (vw, i) = some ξ) :
    Booked few s₀ l (closed C s vw i ξ) (k.keyed (vw, i) ξ) := by
  by_cases m : i ∈ C
  · rw [Seeds.Proof.keyed_self (c m)]
    exact ⟨h.tapes, h.hid, h.scene, h.unnamed, fun w o => by simpa only [closed, if_pos m] using h.keys w o, h.parts⟩
  refine ⟨h.tapes, h.hid, fun w u o => (h.scene w u o).imp fun z d => ⟨d.1, d.2.1, fun m' => ?_⟩, fun w o => ?_, fun w o => ?_, h.parts⟩
  · simp only [Seeds.Lock.Book.keyed]; rw [update_of_ne (by rintro rfl; exact m m'), d.2.2 m']
  · simp only [Seeds.Lock.Book.keyed]; rw [update_of_ne (by rintro rfl; exact n o), h.unnamed w o]
  · obtain ⟨v, i'⟩ := w
    simp only [Seeds.Lock.Book.keyed, closed, if_neg m]
    by_cases d : v = vw
    · subst d
      by_cases d : i' = i
      · subst d; simp only [update_self]
      · rw [update_self, update_of_ne d, update_of_ne (by simpa using d)]; exact h.keys _ o
    · rw [update_of_ne d, update_of_ne (by simp [d])]; exact h.keys _ o
end Pingo.Game.Locks
