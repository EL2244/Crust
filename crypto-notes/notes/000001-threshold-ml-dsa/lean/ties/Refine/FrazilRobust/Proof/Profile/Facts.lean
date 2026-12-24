import Refine.FrazilRobust.Statement.Profile
import Refine.Frazil.Proof.Profile.Facts
/-! Facts on robust rows. -/
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.Frazil Refine.Frazil.Proof Classical
open frazil.profile (Profile)
variable {p : Profile}

theorem Robust.f_le (h : Robust p) : 1 ≤ p.f.val ∧ p.f.val ≤ 8 := by
  obtain ⟨x, hx, -⟩ := h.row
  unfold rows at hx
  split at hx <;> first | omega | cases hx
theorem Robust.cheaters (h : Robust p) : p.cheaters.val = p.f.val := by rw [h.sizes.2.2.2]
theorem Robust.three (h : Robust p) : Three p := h.kind.1
theorem Robust.loose (h : Robust p) : Loose p := by
  obtain ⟨n, t, s, c⟩ := h.sizes
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h.kind
  obtain ⟨f1, f2, f3⟩ := h.firm
  obtain ⟨x, hx, r1, r2, r3⟩ := h.row
  have := h.f_le
  refine ⟨⟨?_, by simp [h.three, k2, k3], ?_, .inl k6, fun _ => k5, fun _ => ⟨k4, f2, f3⟩, fun g => absurd f2 g, fun g => absurd f3 g⟩, by simp [Fixed, k5]⟩
  · simp only [f1, h.three, if_true]
    rw [r1, r2, r3, n, t, s]
    generalize p.f.val = f at *
    obtain ⟨-, _⟩ := this
    interval_cases f <;> first | (cases hx; exact ⟨_, rfl, rfl, rfl⟩) | cases hx
  · rw [k5, c, n, t]
    generalize p.f.val = f at *
    obtain ⟨-, _⟩ := this
    interval_cases f <;> rfl
theorem Robust.tabled (h : Robust p) : Tabled p := h.loose.toTabled
theorem Robust.served (h : Robust p) : Served p := h.loose.served
theorem robust_of (h : Tabled p) (e : p.firm = true) : Robust p := by
  obtain ⟨t, m⟩ := h.mem_firm e
  have k := (by decide : ∀ x ∈ firmRows, x.2.2.1 = 3 * x.2.2.2.1 + 1 ∧ x.2.1 = 2 * x.2.2.2.1 + 1 ∧ x.2.2.2.2.1 = x.2.2.2.1 + 1 ∧
    seedsOf x.2.1 x.2.2.1 x.2.2.2.1 = (.All, x.2.2.2.1) ∧ rows x.2.2.2.1 = some (x.2.2.2.2.2[0]!, x.2.2.2.2.2[3]!) ∧ x.2.2.2.2.2[1]! = x.2.1 ∧
    x.2.2.2.2.2[2]! = if x.2.2.2.1 = 1 then 11 else 12) _ m
  rw [const_eq] at k
  obtain ⟨a, b, c, d, r, u, v⟩ := k
  have s := h.seeds
  rw [d] at s
  obtain ⟨s1, s2⟩ := Prod.mk.inj s
  exact ⟨⟨a, b, c, UScalar.eq_of_val_eq s2⟩, ⟨_, r, (panels_eq p).trans (congrArg ([_, ·]) u), rfl, v⟩,
    ⟨t, (h.three t).1, (h.three t).2, (h.firm e).1, s1, h.signers.resolve_right fun g => by simpa [Fixed, s1] using g.1⟩, e, (h.firm e).2⟩
theorem robust_iff : Robust p ↔ Loose p ∧ p.firm = true := ⟨fun h => ⟨h.loose, h.firm.1⟩, fun h => robust_of h.1 h.2⟩
/-- N, T and κ by f. -/
theorem Robust.numbers (h : Robust p) : 1 ≤ p.f.val ∧ p.f.val ≤ 8 ∧ p.n.val = 3 * p.f.val + 1 ∧ p.t.val = 2 * p.f.val + 1 ∧ p.slots.val = p.f.val + 1 :=
  ⟨h.f_le.1, h.f_le.2, h.sizes.1, h.sizes.2.1, h.sizes.2.2.1⟩
theorem Robust.pulls (h : Robust p) (i : ℕ) : ¬ Pulls p i := by unfold Pulls; rw [h.firm.2.2]; simp
theorem Robust.half (h : Robust p) : half p = 0 := if_neg (h.pulls 1)
theorem Robust.late (h : Robust p) : late p = p.f.val := h.loose.late
theorem Robust.lanes (h : Robust p) : lanes p = p.f.val + 1 := h.loose.lanes_eq
theorem Robust.ringBits (h : Robust p) (a : ℕ) : ringBits p a = 17 - a := by
  simp [Frazil.ringBits, h.half, rowOf, h.kind.2.1, MoulinTables.Row.n]
theorem Robust.heldBits (h : Robust p) : heldBits p = 17 := by
  have := h.numbers
  rw [Frazil.heldBits, if_neg (by unfold Folds; omega), h.ringBits]
theorem Robust.cells (h : Robust p) : cells p = 128 := (h.tabled.cells_three h.three).1
theorem Robust.panels (h : Robust p) : p.f.val + 1 ≤ panelSize p 0 ∧ panelSize p 0 ≤ panelSize p 1 ∧ panelSize p 1 = p.t.val := by
  have k := (by decide : ∀ x ∈ firmRows, x.2.2.2.1 + 1 ≤ x.2.2.2.2.2[0]! ∧ x.2.2.2.2.2[0]! ≤ x.2.2.2.2.2[1]! ∧ x.2.2.2.2.2[1]! = x.2.1) _
    (h.tabled.mem_firm h.firm.1).2
  rwa [const_eq] at k
theorem Robust.bytes (h : Robust p) : profileBytes p = firmBytes p := by simp [profileBytes, firmBytes, h.firm.1, h.firm.2.2]
instance : Coe (Robust p) (Loose p) := ⟨Robust.loose⟩

end Refine.FrazilRobust
