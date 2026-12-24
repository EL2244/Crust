import ByRun.Static
/-! Controls: m = 1 gives the bound with g, below m starts and clones the terms of keys vanish, and N starts in a family of equal committees count once. -/
namespace Threshold.Moulin.Control

theorem stays_one {W : Num → Com} (h : ∀ d, (W d).Fit) : Stays W 1 := ⟨Nat.one_pos, fun d => by have := h d; unfold Com.Fit Com.least at this; omega⟩
theorem per_static {code red} (h : ByRun.Secure code red) : Secure code (red 1) := fun W A q n k r g γ a => by
  have := h 1 W A q n k r g γ a (stays_one a)
  rwa [Nat.div_one] at this
theorem per_quantum {code red} (h : ByRun.SecureQ code red) : SecureQ code (red 1) := fun G W A q n k r g γ a => by
  have := h 1 G W A q n k r g γ a (stays_one a)
  rwa [Nat.div_one] at this
theorem per_on {ι B code red} (h : ByRun.SecureOn (ι := ι) B code red) : SecureOn B code (red 1) := fun W A q n k r g γ a => by
  have := h 1 W A q n k r g γ a (stays_one a)
  rwa [Nat.div_one] at this
theorem per_onQ {ι B code red} (h : ByRun.SecureOnQ (ι := ι) B code red) : SecureOnQ B code (red 1) := fun G W A x q n k r g γ a => by
  have := h 1 G W A x q n k r g γ a (stays_one a)
  rwa [Nat.div_one] at this
theorem per_one {code red} (h : SecureG code red) : SecureA code (red 1) := fun W A z ν γ a => by
  have := h 1 W A z ν γ (stays_one fun d => (a.1 d).1) a
  rwa [Size.per, Nat.div_one] at this
theorem per_clock {code red} (h : SecureTG code red) : SecureTA code (red 1) := fun W C A z ν γ c a => by
  have := h 1 W C A z ν γ (stays_one fun d => (a.1 d).1) c a
  rwa [Size.per, Nat.div_one] at this
theorem per_onA {ι B code red} (h : SecureOnG (ι := ι) B code red) : SecureOnA B code (red 1) := fun W A z ν γ a => by
  have := h 1 W A z ν γ (stays_one fun d => (a.1 d).1) a
  rwa [Size.per, Nat.div_one] at this
theorem per_onTA {ι B code red} (h : SecureOnTG (ι := ι) B code red) : SecureOnTA B code (red 1) := fun W C A z ν γ c a => by
  have := h 1 W C A z ν γ (stays_one fun d => (a.1 d).1) c a
  rwa [Size.per, Nat.div_one] at this
theorem per_none {x B ν γ} {z : Size} {m : Nat} (l : z.g < m) (h : Bounds x 0 B (z.per m) ν γ) : Below x (checks z ν) B.kem z 0 γ := by
  have := h.1
  rw [show (z.per m).g = 0 from Nat.div_eq_of_lt l, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_add, Rat.add_zero] at this
  exact this
theorem per_try {c : Com} (h : c.Fit) : Stays (fun _ => c) (c.N - c.f) ∧ c.N / (c.N - c.f) = 1 := by
  unfold Com.Fit Com.least at h
  exact ⟨⟨by omega, fun _ => by dsimp only; omega⟩, Nat.div_eq_of_lt_le (by omega) (by omega)⟩
end Threshold.Moulin.Control
