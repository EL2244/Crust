import RobustTables.Witness.Run.Values

/-! # The run for `u`: a corrupt preparer can take part

A preparer in `C⁺` forms its terms and its points of the tested wires from named values. One in `C` forms its messages and its entry so too. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying holding only word factor)
namespace Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}

/-- A holder in `B` has the named point, whatever the value is. -/
theorem fill_named {H R : Type} [CommRing R] (π : Points H R) (a : R) (ha : π.Slot a) (B : Finset H) (x : R) (y : H → R) (j : H) (hj : j ∈ B) :
    π.fill a B x y j = y j := by
  unfold Points.fill Points.phi
  rw [prod_eq_zero hj (by simp), mul_zero, zero_add, sum_eq_single j (fun l hl ne => ?_) (fun c => absurd hj c)]
  · have u : IsUnit (π.x j - a) := by simpa using (ha j).neg
    rw [Ring.mul_inverse_cancel _ u, one_mul, prod_eq_one, mul_one]
    exact fun l hl => Ring.mul_inverse_cancel _ (π.apart j l (ne_of_mem_erase hl).symm)
  · rw [prod_eq_zero (mem_erase.2 ⟨ne.symm, hj⟩) (by simp), mul_zero, mul_zero]
/-- The streams of the sets that hold `C` add nothing to the word of a member of `C`. -/
theorem word_hidden {H R S : Type} [Fintype H] [CommRing R] {π : Points H R} (T : Slots π S) {f : ℕ} (P : Finset H) (σ : Finset S) {D : Finset H} {j : H}
    (hj : j ∈ D) (r) : word T P σ (only (holding f D) r) j = 0 := sum_eq_zero fun V hV => by
  have : V ∉ holding f D := fun h => (mem_filter.1 hV).2 ((mem_filter.1 h).2 hj)
  simp [RobustTools.wordPiece, only, this]
/-- The piece of a set in a blind has the factor zero at a member of this set. -/
theorem factor_named {H K S : Type} [Fintype H] [CommRing K] [Fintype S] {π : Points H K} (T : Slots π S) {f : ℕ} (P : Finset H) (V : Sets H f) {j : H}
    (hj : j ∈ V.1) (Δ) : factor T P V Δ j = 0 := sum_eq_zero fun s _ => by
  rw [Points.phi, prod_eq_zero hj (by simp), zero_mul, mul_zero]

/-- Two grounds with the same named values: the points on the key, on `x₁`, `x₂`, `r` and the masks, and the known streams and pieces. -/
structure Alike (G' G : Y.Ground) : Prop where
  (known : G'.known = G.known) (offer : G'.offer = G.offer) (x₁ : ∀ a, (G'.named a).x₁ = (G.named a).x₁) (x₂ : ∀ a, (G'.named a).x₂ = (G.named a).x₂)
namespace Alike
variable {ε : ℝ} {G' G : Y.Ground} (h : Alike G' G) {j : p.Party} (hj : j ∈ U.1) (ok : X.R.Ok ε) (b : Name) (u : Y.Sight)
include h hj
theorem key (s) : G'.key U.1 j s = G.key U.1 j s := by simp only [Ground.key, fill_named _ _ (Y.isSlot _) _ _ _ _ hj, h.known]
theorem cover (a c) : G'.cover U.1 j a c = G.cover U.1 j a c := by simp only [Ground.cover, fill_named _ _ (Y.isSlot _) _ _ _ _ hj, h.offer]
theorem mask (n m) : G'.mask U.1 j n m = G.mask U.1 j n m := by simp only [Ground.mask, fill_named _ _ (Y.slotsΛ.slot _) _ _ _ _ hj, h.offer]
include ok
theorem nonce (a) : G'.nonce U.1 j a = G.nonce U.1 j a := by
  simp only [Ground.nonce, fill_named _ _ (Y.isSlot _) _ _ _ _ hj, fill_named _ _ (ok.slots _).2.2 _ _ _ _ hj, h.x₁, h.x₂]
theorem start : u.start U.1 G' b j = u.start U.1 G b j := by
  simp only [Sight.start, h.key hj, h.nonce hj ok, h.cover hj, fill_named _ _ (Y.slotsΛ.slot _) _ _ _ _ hj, h.offer]
theorem folded (l n) : u.folded U.1 G' b j l n = u.folded U.1 G b j l n := by
  induction n with
  | zero => exact h.start hj ok b u
  | succ n ih => simp only [Sight.folded, ih, h.mask hj]
theorem terms : u.terms U.1 G' b j = u.terms U.1 G b j := by
  funext x
  rcases x with x | x | x <;> simp only [Sight.terms, Ground.form, h.folded hj ok, h.key hj, h.nonce hj ok, h.cover hj, h.mask hj]
theorem tested : u.tested U.1 G' b j = u.tested U.1 G b j := by simp only [Sight.tested, h.folded hj ok, h.start hj ok]
end Alike
end Run
open Run

/-- **A corrupt preparer forms its messages and its entry from named values.** On each view, the true message and the true entry of a holder in `C` are the
same for all nonces, keys, masks `r`, hidden masks of the check and hidden streams of words and tallies, if the named values are the same. -/
theorem cheater_forms {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {ε : ℝ}
    (fine : X.Fine C U.1 ε) {G' G : Y.Ground} (h : Alike G' G) (w' w : (Y.words C).Table) (t' t : (Y.tallying C).Table) (b : Name) (u : Y.Sight)
    {j : p.Party} (hj : j ∈ C) : message C U G' b w' u j = message C U G b w u j ∧ entered C U G' b t' u j = entered C U G b t u j := by
  constructor
  · funext x
    simp only [message, Wording.real, Sight.sending, word_hidden _ _ _ hj, h.terms (fine.sub hj) fine.ok.rings, h.known]
  · funext c
    simp only [entered, Tallying.real, Sight.entering, word_hidden _ _ _ hj, factor_named _ _ _ (fine.sub hj), h.tested (fine.sub hj) fine.ok.rings, h.known,
      h.offer, mul_zero]

end RobustTables.Witness
