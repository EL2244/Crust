import Refine.RimeEarned.Proof.Tri
import Refine.RimeEarned.Proof.Bits
import Refine.Mldsa.Proof.Ntt
/-! # Turned polynomials, and small facts on files -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics
namespace Files
theorem q_val : mldsa.ring.Q.val = 8380417 := Mldsa.Q_val
theorem dim_val : file.DIM = 512#usize := by unfold file.DIM; rfl
theorem planes_val : file.PLANES = 192#usize := by unfold file.PLANES; rfl
theorem rq_at (a : Poly) {f : ℕ} (h : f < 256) : (rq a)[f]! = ((a.val[f]!).val : Fq) := by
  rw [getElem!_pos _ f h, rq, Vector.getElem_ofFn]
theorem column (h : IsGroup gx g) {r : ℕ} (hr : r < g.ρ.k) : Red gx.a1.val[r]! ∧ rq gx.a1.val[r]! = intt (g.A[r]!)[1]! :=
  ⟨h.matrix.2.2.1.2 r hr, by rw [← Mldsa.vq_getElem _ _ r hr, h.matrix.2.2.2, Vector.getElem_map, getElem!_pos g.A r hr]⟩
end Files
open Files
theorem Files.turned_spec (a : Poly) (ha : Red a) (e i : Usize) (he : e.val < 512) (hi : i.val < 256) :
    file.turned a e i ⦃ r => r.val < q ∧ (r.val : Fq) = RimeCapped.Group.rot (rq a) e.val i.val ⦄ := by
  have := usize_big
  have hq : q = 8380417 := rfl
  have := q_val
  unfold file.turned RimeCapped.Group.rot
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨f, ef⟩
  have ef' : (i.val + 512 - e.val) % 512 = f.val := by omega
  simp only [ef']
  split
  · next c =>
    have c : f.val < 256 := by scalar_tac
    refine spec_mono (array_index a f c) fun r hr => ⟨hr ▸ ha _ c, ?_⟩
    rw [if_pos c, rq_at a c, hr]
  · next c =>
    have c : ¬ f.val < 256 := by scalar_tac
    step as ⟨i3, e3⟩
    step with array_index a i3 (by simp; omega) as ⟨i4, e4⟩
    have b4 : i4.val < q := e4 ▸ ha _ (by omega)
    step as ⟨i5, e5⟩
    step as ⟨r, er⟩
    refine ⟨by rw [er, this]; exact Nat.mod_lt _ (by norm_num), ?_⟩
    rw [if_neg c, ← e3, rq_at a (by omega), ← e4, er, e5, this, ← hq, ZMod.natCast_mod, Nat.cast_sub b4.le, ZMod.natCast_self, zero_sub]
theorem Files.centred_range (F : File) (g b base p) : -2 ^ 19 ≤ F.centred g b base p ∧ F.centred g b base p < 2 ^ 19 := by
  simp only [File.centred, RimeCappedLevers.File.centre, sgn]; omega
theorem Files.v0_range (F : File) (p) : -2 ^ 23 ≤ F.v0 p ∧ F.v0 p < 2 ^ 23 := by
  simp only [RimeCappedLevers.File.v0, sgn]; omega
end Refine.RimeEarned
