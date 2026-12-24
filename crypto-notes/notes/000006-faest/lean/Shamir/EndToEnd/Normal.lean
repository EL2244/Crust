import Shamir.Spec.Programs
import Potluck.Static.Sketch
/-! The normal form O1. -/
namespace Faest.Shamir.Batch
open Thr Thr.Shamir GF
variable {G : Group} {b : Batch G}

theorem receivers_sub {i} (h : i ∈ b.receivers) : i ∈ b.signers := by
  unfold receivers at h; split at h
  · exact List.mem_of_mem_drop h
  · exact h

theorem head_eq (en : G.t ≤ b.signers.length) (p : Fin (G.t - 1)) : b.head p = b.signers[p.val]'(by omega) := by
  have : p.val < b.signers.length := by omega
  simp [head, this]

theorem head_mem (en : G.t ≤ b.signers.length) (p) : b.head p ∈ b.signers := head_eq en p ▸ List.getElem_mem _

theorem of_not_receiver (en : G.t ≤ b.signers.length) {i} (h : i ∈ b.signers) (n : i ∉ b.receivers) : b.normal = true ∧ ∃ p, b.head p = i := by
  unfold receivers at n; split at n
  next e =>
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem h
    refine ⟨e, ⟨k, Nat.lt_of_not_le fun le => n ?_⟩, head_eq en _⟩
    exact List.mem_drop_iff_getElem.2 ⟨k - (G.t - 1), by omega, by congr 1; omega⟩
  next => exact absurd h n

theorem spread_add (y z : G.Party → G.K) (i) : b.spread (fun h => y h + z h) i = b.spread y i + b.spread z i := by
  simp only [spread, GF.add_mul, sumOver_add]

theorem spread_congr (en : G.t ≤ b.signers.length) {y z : G.Party → G.K} (h : ∀ i ∈ b.signers, y i = z i) (i) : b.spread y i = b.spread z i :=
  sumOver_congr fun p => by rw [h _ (head_mem en p)]

variable (hn : G.n < 2 ^ G.C.P.lam) (nd : b.signers.Nodup) (en : G.t ≤ b.signers.length)
include hn nd en

theorem head_inj (p q) (e : G.point (b.head p) = G.point (b.head q)) : p = q := by
  have := point_inj hn e
  rw [head_eq en, head_eq en] at this
  exact Fin.ext ((List.Nodup.getElem_inj nd).1 this)

variable [GF.IsField G.C.P.lam]

theorem spread_is (y : G.Party → G.K) : ∃ Z, (Deg (G.t - 1 + 1) Z ∧ Z 0 = 0 ∧ ∀ p, Z (G.point (b.head p)) = y (b.head p)) ∧
    ∀ i, b.spread y i = Z (G.point i) :=
  ⟨_, Static.Sketch.normal_scalar (head_inj hn nd en) (fun _ => point_ne_zero hn _) fun p => y (b.head p), fun _ => rfl⟩

theorem spread_head (y : G.Party → G.K) (p) : b.spread y (b.head p) = y (b.head p) := by
  obtain ⟨Z, ⟨-, -, z⟩, e⟩ := spread_is hn nd en y
  rw [e, z]

theorem spread_coeffs (y : G.Party → G.K) :
    ∃ z : Fin (G.t - 1) → G.K, ∀ i, b.spread y i = sumOver fun d => z d * G.point i ^ (d.val + 1) := by
  obtain ⟨Z, ⟨d, z0, -⟩, e⟩ := spread_is hn nd en y
  obtain ⟨z, hz⟩ := d.coeffs
  exact ⟨z, fun i => by rw [e, hz, z0, GF.zero_add]⟩

theorem spread_poly (r : Fin (G.t - 1) → G.K) (i) :
    b.spread (fun h => sumOver fun d => r d * G.point h ^ (d.val + 1)) i = sumOver fun d => r d * G.point i ^ (d.val + 1) := by
  obtain ⟨Z, ⟨d, z0, zp⟩, e⟩ := spread_is hn nd en fun h => sumOver fun d => r d * G.point h ^ (d.val + 1)
  have := ((Static.Sketch.poly_deg 0 r).add d).vanish (pt := Fin.cases 0 fun p => G.point (b.head p)) (fun a c => ?_) (fun a => ?_) (G.point i)
  · rw [e, ← GF.add_eq_zero_iff.1 this, Static.Sketch.poly, GF.zero_add]
  · cases a using Fin.cases <;> cases c using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
    · exact fun _ => trivial
    · exact fun e => (point_ne_zero hn _ e.symm).elim
    · exact fun e => (point_ne_zero hn _ e).elim
    · exact fun e => congrArg _ (head_inj hn nd en _ _ e)
  · cases a using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
    · rw [Static.Sketch.poly_zero, z0, GF.add_zero]
    · rw [zp, Static.Sketch.poly, GF.zero_add, GF.add_self]

end Faest.Shamir.Batch
