import MirroredPick.Proof.View
import MirroredPick.Witness.Mirror
/-! # Masks and the simulator: a witness and controls -/
noncomputable section
namespace MirroredPick.Witness
open Classical Finset Common

/-- The nonce on the row `K = 16` meets the premises of the simulator. -/
theorem view_met : even.Ok ∧ ∀ i, (even.kit i).v ≠ -1 := ⟨row_met.1, fun _ => high_ne⟩

/-- The mask of a kit that takes `η = 1` in place of a fresh sign. -/
def stale (r : Row) (σ' : ℤˣ) : PMF ℤ := do
  let b ← interval 0 (2 ^ (r.n - 1) - 1)
  let low ← interval 0 (2 ^ r.l - 1)
  let first ← interval 0 (r.U / 2 ^ r.l - 1)
  pure (r.U * (2 ^ (r.n - 1) * ((1 + σ') / 2) + b) + (r.U / 2 ^ r.l : ℕ) * low + first)

/-- Control: with no fresh `η` the mask is not uniform, and it reads the sign. -/
theorem fresh_needed : stale row16 1 ≠ interval 0 (P - 2) ∧ stale row16 1 ≠ stale row16 (-1) := by
  have no : (0 : ℤ) ∉ (stale row16 1).support := fun h => by
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨low, hl, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨first, hf, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    have e := (PMF.mem_support_pure_iff ..).1 h
    have hb := (mem_interval.1 hb).1
    have hl := (mem_interval.1 hl).1
    have hf := (mem_interval.1 hf).1
    rw [show row16.U = 524243 * 2 ^ 40 by decide] at e
    change (0 : ℤ) = (524243 * 2 ^ 40 : ℕ) * (2 ^ 12 * 1 + b) + (524243 * 2 ^ 40 / 2 ^ 4 : ℕ) * low + first at e
    omega
  have zero {w : ℕ} : (0 : ℤ) ∈ (interval 0 w).support := mem_interval.2 (by omega)
  refine ⟨fun h => no (h ▸ zero), fun h => no (h ▸ ?_)⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨0, zero, (PMF.mem_support_bind_iff ..).2 ⟨0, zero,
    (PMF.mem_support_bind_iff ..).2 ⟨0, zero, (PMF.mem_support_pure_iff ..).2 (by decide)⟩⟩⟩

/-- The game with a view that shows the sign. -/
def leak (ν : Nonce) : PMF (ℤ × Run × ℤˣ) := (unif ℤˣ).bind fun σ => (ν.under σ).map fun z => (z.1, z.2, σ)

theorem under_mem {ν : Nonce} {σ : ℤˣ} {y : ℤ} (hy : y ∈ (interval 0 (ν.line - 1)).support) {v}
    (hv : v ∈ (ν.verdicts σ (ν.point σ y)).support) :
    (ν.point σ y, search ν.b₁ ν.bs (ν.look v)) ∈ (ν.under σ).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨y, hy, (PMF.mem_support_bind_iff ..).2 ⟨v, hv, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩

theorem all_above {σ : ℤˣ} {y : ℤ} (hy : y ∈ (interval 0 (even.line - 1)).support) {v}
    (hv : v ∈ (even.verdicts σ (even.point σ y)).support) (hu : (524243 * 2 ^ 51 - 524243 * 2 ^ 40 : ℤ) ≤ even.point σ y) :
    search even.b₁ even.bs (even.look v) = search even.b₁ even.bs (· < 17) := by
  have h : even.Ok := row_met.1
  have s16 : even.S 16 = 16 * (524243 * 2 ^ 46 : ℕ) := S_const ..
  have w : ¬ even.Wrap (even.point σ y) := not_wrap (by change even.S 16 - _ ≤ _; omega)
  refine search_congr h.2.2.1 fun i hi => ?_
  have hi : i ∈ Icc 1 16 := hi
  obtain ⟨i1, i2⟩ := mem_Icc.1 hi
  have s : even.S i = i * (524243 * 2 ^ 46 : ℕ) := S_const ..
  have c : even.c = 524243 * 129 * 2 ^ 33 := c_eq
  have := (Nonce.look_support h (Nonce.point_range h hy).2 w hv i2).2
  rw [decide_eq_true (by omega)]
  by_contra n
  have := this (by simpa using n)
  omega

/-- Control: no simulator on the path serves a view that shows the sign. -/
theorem sign_hidden : ¬ ∃ sim : List (ℕ × Bool) → PMF ℤˣ,
    leak even = even.game.bind fun z => (sim z.2.2).map fun w => (z.1, z.2, w) := by
  rintro ⟨sim, e⟩
  have h : even.Ok := row_met.1
  have l : even.line = 524243 * 2 ^ 51 := line_eq
  have st : even.start = -(524243 * 2 ^ 39) := start_eq
  have y0 : (0 : ℤ) ∈ (interval 0 (even.line - 1)).support := mem_interval.2 (by omega)
  have y1 : (524243 * 2 ^ 51 - 1 : ℤ) ∈ (interval 0 (even.line - 1)).support := mem_interval.2 (by omega)
  obtain ⟨v0, hv0⟩ := (even.verdicts (-1) (even.point (-1) 0)).support_nonempty
  obtain ⟨v1, hv1⟩ := (even.verdicts 1 (even.point 1 (524243 * 2 ^ 51 - 1))).support_nonempty
  have p0 := Nonce.point_neg h 0
  have p1 := Nonce.point_one (ν := even) (524243 * 2 ^ 51 - 1)
  have r0 := all_above y0 hv0 (by omega)
  have r1 := all_above y1 hv1 (by omega)
  have m1 : (even.point 1 (524243 * 2 ^ 51 - 1), search even.b₁ even.bs (· < 17), (1 : ℤˣ)) ∈ (leak even).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨1, PMF.mem_support_uniformOfFintype _,
      (PMF.mem_support_map_iff ..).2 ⟨_, under_mem y1 hv1, by rw [r1]⟩⟩
  rw [e] at m1
  obtain ⟨z, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m1
  obtain ⟨w, hw, q⟩ := (PMF.mem_support_map_iff ..).1 m
  simp only [Prod.mk.injEq] at q
  obtain ⟨-, q2, rfl⟩ := q
  rw [q2] at hw
  have g0 : (even.point (-1) 0, search even.b₁ even.bs (· < 17)) ∈ even.game.support :=
    (PMF.mem_support_bind_iff ..).2 ⟨-1, PMF.mem_support_uniformOfFintype _, r0 ▸ under_mem y0 hv0⟩
  have m0 : (even.point (-1) 0, search even.b₁ even.bs (· < 17), (1 : ℤˣ)) ∈ (leak even).support := by
    rw [e]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, g0, (PMF.mem_support_map_iff ..).2 ⟨1, hw, rfl⟩⟩
  obtain ⟨σ, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m0
  obtain ⟨z', hz, q⟩ := (PMF.mem_support_map_iff ..).1 m
  simp only [Prod.mk.injEq] at q
  obtain ⟨q1, -, rfl⟩ := q
  obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨v, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  have e1 := congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 hz)
  have := (mem_interval.1 hy).2
  have p := Nonce.point_one (ν := even) y
  simp only at e1
  omega

end MirroredPick.Witness
