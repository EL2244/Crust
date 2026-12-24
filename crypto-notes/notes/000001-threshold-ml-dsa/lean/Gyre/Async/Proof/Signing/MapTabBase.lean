import Gyre.Async.Proof.Signing.Check
import Gyre.Async.Proof.Signing.MapDef
import Gyre.Async.Statement.Game.Calls
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Classical
variable {L : Type} [Field L] [Algebra Fq L] {σ : State ℕ (V L)}

def InRange : Val → V L → Prop
  | .a _, d => ∃ a : Fq, d = algebraMap Fq (V L) a
  | .mask _, d => ∃ a : L, d = algebraMap L (V L) a
  | .share _, d => ∃ w : Fin 1280 → Fq, d = vec w
  | .opn _, d => ∃ w : Fin 3584 → Fq, d = vec w
theorem vec_smul {m : ℕ} (k : Fq) (w : Fin m → Fq) : k • (vec w : V L) = vec (k • w) := by
  funext c
  simp only [vec, nth, Pi.smul_apply]
  split_ifs <;> simp [Algebra.smul_def]
theorem vec_sub {m : ℕ} (w w' : Fin m → Fq) : (vec w - vec w' : V L) = vec (w - w') := by
  funext c
  simp only [vec, nth, Pi.sub_apply]
  split_ifs <;> simp
theorem vec_zero {m : ℕ} : (vec (0 : Fin m → Fq) : V L) = 0 := by
  funext c
  simp only [vec, nth]
  split_ifs <;> simp
theorem InRange.smul {v : Val} {d : V L} (h : InRange v d) (k : Fq) : InRange v (k • d) := by
  cases v with
  | a r => obtain ⟨x, rfl⟩ := h; exact ⟨k * x, by rw [map_mul, Algebra.smul_def]⟩
  | mask n => obtain ⟨x, rfl⟩ := h; exact ⟨k • x, by funext c; simp⟩
  | share c => obtain ⟨x, rfl⟩ := h; exact ⟨_, vec_smul k x⟩
  | opn c => obtain ⟨x, rfl⟩ := h; exact ⟨_, vec_smul k x⟩
theorem InRange.zero (v : Val) : InRange v (0 : V L) := by
  cases v with
  | a r => exact ⟨0, by simp⟩
  | mask n => exact ⟨0, by simp⟩
  | share c => exact ⟨0, vec_zero.symm⟩
  | opn c => exact ⟨0, vec_zero.symm⟩
theorem draw_raw (p : Setup L) {v : Val} {d : V L} (h : InRange v d) (o : V L) :
    p.draw (o + rawOf (.point v) d) (.point v) = p.draw o (.point v) + d := by
  cases v with
  | a r =>
    obtain ⟨x, rfl⟩ := h
    have : algebraMap Fq (V L) (p.sc ((o + algebraMap Fq (V L) x) 0)) = algebraMap Fq (V L) (p.sc (o 0)) + algebraMap Fq (V L) x := by
      rw [Pi.add_apply, map_add, map_add, Pi.algebraMap_apply, sc_alg]
    exact this
  | mask n =>
    obtain ⟨x, rfl⟩ := h
    have : (diag ((o + Pi.single 0 (algebraMap L (V L) x 0) : V L) 0) : V L) = diag (o 0) + algebraMap L (V L) x := by
      rw [Pi.add_apply, Pi.single_eq_same, diag, diag, map_add]; rfl
    exact this
  | share c =>
    obtain ⟨w, rfl⟩ := h
    have : (vec fun c : Fin 1280 => p.sc (nth (o + vec w) c) : V L) = (vec fun c : Fin 1280 => p.sc (nth o c)) + vec w := by
      funext c
      by_cases hc : c.1 < 1280
      · simp [vec, nth, hc, c.2, sc_alg]
      · simp [vec, nth, hc]
    exact this
  | opn c =>
    obtain ⟨w, rfl⟩ := h
    have : (vec fun c => p.sc ((o + vec w : V L) c) : V L) = (vec fun c => p.sc (o c)) + vec w := by
      funext c
      simp [vec, nth, c.2, sc_alg]
    exact this

omit [Field L] [Algebra Fq L] in
theorem held_of_heldOf {s D} (h : heldOf σ s = some D) : σ.Had (.held (.deal s 1 D)) := by
  unfold heldOf at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec
end Gyre.Async.Base
