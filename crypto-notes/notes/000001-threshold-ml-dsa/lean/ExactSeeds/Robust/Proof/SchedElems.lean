import ExactSeeds.Robust.Proof.SchedTask
/-! The element that carries a place, the slots of a bundle, and the number of honest messages that completes a place. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

theorem mem_among {p : Place X.Γ.σ c → Prop} {y} : y ∈ u.among X.t c p ↔ u.Holds X.t y.1 (.plain c y.2) ∧ p y.2 := by simp [Sight.among]
/-- Each place of Table 2 is packed, or summed, or lies modulo `q`. -/
theorem kind (x : Place X.Γ.σ c) : (Packs c x ∧ ¬ Sums c x ∧ c ≠ .long) ∨ (Sums c x ∧ ¬ Packs c x ∧ c ≠ .long) ∨
    (c = .long ∧ ¬ Packs c x ∧ ¬ Sums c x) := by
  cases c <;> cases x <;> simp [Packs, Sums]
theorem place_elem {a : Fin X.G.most} {x} (q : u.Holds X.t a (.plain c x)) : ∃! e : X.G.Elem c, (a, x) ∈ u.places X.t e := by
  rcases kind x with ⟨p, n, l⟩ | ⟨p, n, l⟩ | ⟨l, n, n'⟩
  · refine ⟨.packed (u.pos X.t c (a, x)).1, by simp [Sight.places, mem_among, q, p], fun e h => ?_⟩
    cases e <;> simp [Sight.places, mem_among, n, l] at h
    rw [h.2]
  · refine ⟨.summed (u.line X.t c (a, x)).1, by simp [Sight.places, mem_among, q, p], fun e h => ?_⟩
    cases e <;> simp [Sight.places, mem_among, n, l] at h
    rw [h.2]
  · refine ⟨.bare x, ?_, fun e h => ?_⟩
    · simp only [Sight.places, if_pos l, mem_among, q, and_self]
    · cases e <;> simp only [Sight.places, if_pos l, mem_filter, mem_among, n, n', and_false, false_and, notMem_empty] at h
      rw [h.2]
theorem zone_card (f : Fit u) {e : X.G.Elem c} (q : u.Sends X.t e) : 0 < #(u.zone X.t e) ∧ 2 * X.Γ.f + #(u.zone X.t e) ≤ #u.O := by
  unfold Fit at f
  cases e with
  | packed n =>
    obtain ⟨y, h⟩ := q
    obtain ⟨h', rfl⟩ := mem_filter.1 h
    obtain ⟨b, m⟩ := X.fits.engine.pos c (#u.O - 2 * X.Γ.f) (u.among X.t c (Packs c)) (u.home c) (by omega)
    have : #(u.zone X.t (.packed (u.pos X.t c y).1 : X.G.Elem c)) ≤ _ := b (u.pos X.t c y).1
    exact ⟨card_pos.2 ⟨_, (m y h').1⟩, by omega⟩
  | _ => simpa [Sight.zone] using f
theorem corrupt_card : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
theorem room_eq (O : Finset X.G.H) (σ : Finset X.G.Sl) : RobustTools.room O σ X.C = #O - #σ - #(X.C ∩ O) := by
  unfold RobustTools.room
  congr!
theorem need_bounds (f : Fit u) (q : u.Holds X.t a z) : 0 < need u a z ∧ need u a z ≤ #(u.O \ X.C) ∧
    ((∀ w, z ≠ .plain .long w) → 2 * X.Γ.f + 1 ≤ need u a z + #(X.C ∩ u.O)) := by
  have C : #(X.C ∩ u.O) ≤ X.Γ.f := (card_le_card inter_subset_left).trans corrupt_card
  have S : #(u.O \ X.C) + #(X.C ∩ u.O) = #u.O := by rw [inter_comm]; exact card_sdiff_add_card_inter ..
  have F : 2 * X.Γ.f + 1 ≤ #u.O := f
  rcases z with ⟨c, x⟩ | _ | _ <;> simp only [need]
  · split_ifs with h l
    · have := zone_card (e := .packed (u.pos X.t c (⟨a, h.2⟩, x)).1) f ⟨(⟨a, h.2⟩, x), mem_filter.2 ⟨mem_among.2 ⟨q, h.1⟩, rfl⟩⟩
      rw [room_eq]
      omega
    · subst l
      exact ⟨by omega, by omega, fun n => (n x rfl).elim⟩
    · omega
  · omega
  · omega
end ExactSeeds.Robust.Proof.Sched
