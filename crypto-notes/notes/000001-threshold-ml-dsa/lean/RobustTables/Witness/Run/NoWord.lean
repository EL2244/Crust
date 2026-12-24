import RobustTables.Witness.Run.NoTally

/-! # Control: no word in round 1

A message of round 1 is then a point of the form `u - r`, whose product has degree `2f` and whose mask has degree `f`. At `f = 1` two messages give `u` itself, the product of
the nonce and the key, which never opens in the protocol. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
namespace Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}

/-- The value at `j` of the polynomial with zeros on `U` and the value 1 at the slot of the attempt. -/
def slope (Y : X.Course) (U : Finset p.Party) (a : Name) (j : p.Party) : X.R.R₁ := X.R.pts₁.phi (X.R.slot₁ (Y.slotOf a)) U (X.R.pts₁.x j)
/-- Two preparers start the run, and the adversary solves their messages for the term of degree 2. -/
def peek (U : Finset p.Party) (j l : p.Party) (b a : Name) : Y.Player C (Fin 256 → Short) := do
  prepare b
  let m : Option Y.Msg ← turn (.start j b []); let n : Option Y.Msg ← turn (.start l b [])
  let read (m : Option Y.Msg) (c : Fin 256) : X.R.R₁ := (m.map fun m => m (.inl (Y.group a, c))).getD 0
  pure fun c => X.R.pr₁ ((read m c * Ring.inverse (slope Y U a j) - read n c * Ring.inverse (slope Y U a l)) * Ring.inverse (slope Y U a j - slope Y U a l))

variable {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {ε : ℝ} {j l : p.Party} {b a : Name}
/-- On one slot the bare message is the form on the points of the sender. -/
theorem bare_form (hY : Y.Ok) (one : #(Y.zone b) = 1) (ha : a ∈ X.attempts b) (hj : j ∈ X.crew b) (C' : Finset p.Party) (G : Y.Ground) (g g' : Y.Dg) (c : Fin 256) :
    bare C' G b j ⟨g, g', []⟩ (.inl (Y.group a, c)) = G.form C' j a c := by
  obtain ⟨s, hs⟩ := card_eq_one.1 one
  have lay := (hY.layout b).2
  have slot {a} (ha : a ∈ X.attempts b) : Y.slotOf a = s := by simpa [hs] using (lay a ha).1
  have : j ∈ (Sight.frame b (⟨g, g', []⟩ : Y.Sight) (.inl (Y.group a, c))).P := by simpa [Sight.frame, (lay a ha).2.1] using hj
  simp only [bare, if_pos this, Sight.terms]
  rw [sum_eq_single_of_mem a (by simpa using ha) fun a' h ne => ?_]
  · simp [RobustTools.basis, hs, slot ha]
  · obtain ⟨h, e⟩ := mem_filter.1 h
    have h := List.mem_toFinset.1 h
    exact absurd ((lay a' h).2.2 a ha e ((slot h).trans (slot ha).symm)) ne
theorem peek_ends (ok : X.Ok ε) (hY : Y.Ok) (hf : p.f = 1) (hk : KeyTest key.2) (one : #(Y.zone b) = 1) (ha : a ∈ X.attempts b) (sub : C ⊆ U.1)
    (hj : j ∈ X.crew b \ U.1) (hl : l ∈ X.crew b \ U.1) (ne : j ≠ l) : Ends { word := False } U N key E
      (fun u w => u = fun c => (product (w.1.1.2.2.nonces a).x key.2 c : Short)) (peek U.1 j l b a) (World.first Y C) := by
  refine ends_then (prepare_ends ok hk b) ?_
  rintro _ ⟨⟨s, T, br⟩, τ⟩ ⟨μ, h⟩
  have sj := h.stands (sdiff_subset_sdiff Subset.rfl sub hj); have sl := h.stands (sdiff_subset_sdiff Subset.rfl sub hl)
  obtain rfl : T = _ := h.track
  refine ends_seq (on_start sj (by simp) (ends_seq (on_start ⟨sl.known, sl.offers, sl.stage⟩ (by simp [Track.put, ne.symm]) (ends_pure (funext fun c => ?_)))))
  have unit {j} (hj : j ∈ X.crew b \ U.1) : IsUnit (slope Y U.1 a j) := Points.isUnit_phi (Y.isSlot _) (mem_sdiff.1 hj).2
  have gap : IsUnit (slope Y U.1 a j - slope Y U.1 a l) := by
    obtain ⟨x, hx⟩ := card_eq_one.1 (U.2.trans hf)
    simp only [slope, Points.phi, hx, prod_singleton, ← sub_mul, sub_sub_sub_cancel_right]
    exact (X.R.pts₁.apart j l ne).mul (isUnit_ringInverse.2 (Y.isSlot _ x))
  have form (j) := form_blank ok.rings hY.twice h.blank U.1 j a c
  simp only [if_false, Option.map_some, Option.getD_some, Fixed.opening, bare_form hY one ha (mem_sdiff.1 hj).1, bare_form hY one ha (mem_sdiff.1 hl).1, form]
  have cut (u v : X.R.R₁) {φ} (h : IsUnit φ) : (u * φ ^ 2 - v * φ) * Ring.inverse φ = u * φ - v := by
    rw [show u * φ ^ 2 - v * φ = (u * φ - v) * φ by ring, Ring.mul_inverse_cancel_right _ _ h]
  erw [cut _ _ (unit hj), cut _ _ (unit hl), sub_sub_sub_cancel_right, ← mul_sub, Ring.mul_inverse_cancel_right _ _ gap]
  simpa [ok.rings.linear.2.1, groundOf, trueUnder] using ok.rings.linear.1 (product (s.2.2.nonces a).x key.2 c) 1
end Run
open Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- **The word in round 1 is needed.** Take `f = 1`, a batch on one slot with an attempt, two preparers outside `C⁺` and a key that passes its test. If messages of round 1
hold no word, then the script returns the product `u` of the nonce and the key modulo `2^17` at each end, whatever the oracles of the game below answer. -/
theorem word_needed {ε : ℝ} {U : Sets p.Party p.f} (ok : X.Fine C U.1 ε) (hY : Y.Ok) (hf : p.f = 1) (N : ℕ) {key : Key} (hk : KeyTest key.2) {b a : Name}
    (one : #(Y.zone b) = 1) (ha : a ∈ X.attempts b) {j l : p.Party} (hj : j ∈ X.crew b \ U.1) (hl : l ∈ X.crew b \ U.1) (ne : j ≠ l) (G : Controls.Fix X) :
    ∀ y ∈ (fixed G.all (ranBy { word := False } U N key (peek (Y := Y) (C := C) U.1 j l b a))).support,
      y.1 = fun c => (product (y.2.1.2.2.nonces a).x key.2 c : Short) :=
  Ends.ranBy (P := fun u s => u = fun c => (product (s.1.2.2.nonces a).x key.2 c : Short)) fun _ _ => peek_ends ok.ok hY hf hk one ha ok.sub hj hl ne
/-- **The premises of this control are met** on the row among 4 holders, with one corrupt holder, a batch among 3 and a stock key. -/
theorem word_needed_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course) (U : Sets p.Party p.f) (key : Key) (b a : Name)
    (j l : p.Party), p.N = 4 ∧ p.f = 1 ∧ X.Fine U.1 U.1 (MoulinCores.bits 256) ∧ RunMet Y ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ #(Y.zone b) = 1 ∧
      a ∈ X.attempts b ∧ j ∈ X.crew b \ U.1 ∧ l ∈ X.crew b \ U.1 ∧ j ≠ l := by
  obtain ⟨p, -, X, _, _, Y, U, key, b, a, j, l, hN, hf, -, hY, ok, hs, hk, n, rest⟩ := four_met 3 (.inl rfl)
  exact ⟨p, X, _, _, Y, U, key, b, a, j, l, hN, hf, ok, hY, hs, hk, by have := hY.zone b; omega, rest⟩

end RobustTables.Witness
