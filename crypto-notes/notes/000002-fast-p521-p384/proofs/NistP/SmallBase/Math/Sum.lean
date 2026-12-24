import NistP.SmallBase.Math.Level
/-! # Lists of points: parts, rescaling, negation -/
namespace NistP.SmallBase
open Finset

variable {K : Type} [Field K] [DecidableEq K] {a b : K}

theorem Holds.take {F : K} {f : ℕ → Pt a b} {n ps} (h : Holds F f n ps) {k : ℕ} (hk : k ≤ n) : Holds F f k (ps.take k) :=
  ⟨by simp [h.1, hk], fun i hi => by simpa using h.2 i _⟩

theorem Holds.drop {F : K} {f : ℕ → Pt a b} {n ps} (h : Holds F f n ps) (k : ℕ) : Holds F (fun i => f (k + i)) (n - k) (ps.drop k) :=
  ⟨by simp [h.1], fun i hi => by simpa using h.2 (k + i) _⟩

theorem Over.raise {F D : K} {P : Pt a b} {p} (h : Over F P p) : Over (F * D) P ((ringOps K).raise p (D ^ 2, D ^ 3)) := by
  obtain ⟨x, y, h, rfl⟩ := h
  exact ⟨x, y, h, by simp only [Ops.raise, ringOps, Prod.mk.injEq]; constructor <;> ring⟩

theorem Over.neg {F : K} {P : Pt a b} {p} (h : Over F P p) : Over F (-P) ((ringOps K).neg p) := by
  obtain ⟨x, y, h, rfl⟩ := h
  exact ⟨x, -y, h.neg, by simp [Ops.neg, ringOps]⟩

theorem holds_one {F : K} {P : Pt a b} {p} : Holds F (fun _ => P) 1 [p] ↔ Over F P p :=
  ⟨fun h => h.2 0 (by simp), fun h => ⟨rfl, fun i hi => by simpa using h⟩⟩

end NistP.SmallBase
