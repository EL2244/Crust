import ExactSeeds.Robust.Proof.SumsTruth
/-! A packed or bare place has its whole form in its home slot. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Wire)
variable {Γ : Profile} {G : Engine Γ} (A : Mat) (s : G.Seen)

/-- Modulo `q` the linear summands vanish with the wires of this ring. -/
theorem line_long {v : G.Hand} (e : ∀ w, v.wire .long w = 0) (x) : s.line A v .long x = 0 := by
  have e : v.wire .long = (⟨0, 0⟩ : G.Hand).wire .long := funext e
  have n : s.nonce v = s.nonce ⟨0, 0⟩ := by unfold Seen.nonce; rw [e]
  refine Eq.trans ?_ (Setup.Truth.line_sum A s (∅ : Finset Unit) (fun _ => v) ⟨0, 0⟩ (fun _ _ => rfl) .long x).symm
  cases x <;> simp only [Seen.line, e, n]
/-- A packed or bare place has no part outside its home. -/
theorem part_away (h : G.Store) (cubic : Bool) {c x t} (p : Packs c x ∨ c = .long) (n : s.home c x ≠ t) : s.part A h cubic c x t = 0 := by
  rw [Seen.part, Seen.less, if_neg n, if_neg n, add_zero, zero_add]
  match c, x, p with
  | .two, .top .., _ => exact if_neg n
  | .short, .fetch .., _ => rfl
  | .long, x, _ => exact line_long A s (fun w => if_neg n) x
  | .two, .mark _, p | .short, .shift _, p => exact p.elim (·.elim) nofun
theorem sum_part_home (h : G.Store) (cubic : Bool) {c x} (p : Packs c x ∨ c = .long) {R : Type} [AddCommMonoid R]
    (φ : G.Sl → G.P c → R) (z : ∀ t, φ t 0 = 0) : ∑ t, φ t (s.part A h cubic c x t) = φ (s.home c x) (s.part A h cubic c x (s.home c x)) :=
  sum_eq_single_of_mem _ (mem_univ _) fun t _ n => by rw [part_away A s h cubic p n.symm, z]
/-- A part reads wires and masks only. -/
theorem part_congr {h h' : G.Store} (w : h.wire = h'.wire) (m : h.mask = h'.mask) : s.part A h = s.part A h' := by
  cases h; cases h'; cases w; cases m; rfl
/-- On values, the part of a packed or bare place at its home is the image of its true reply. -/
theorem Setup.Vals.part_home {X : Setup} (V : X.Vals) (s : X.G.Seen) (cubic : Bool) {c x} (p : Packs c x ∨ c = .long) :
    s.part X.A V.store cubic c x (s.home c x) = X.G.up c (V.plain s cubic c x) :=
  (sum_part_home X.A s V.store cubic p (fun _ y => y) fun _ => rfl).symm.trans (Setup.Truth.form_up V s cubic c x)
end ExactSeeds.Robust.Proof
