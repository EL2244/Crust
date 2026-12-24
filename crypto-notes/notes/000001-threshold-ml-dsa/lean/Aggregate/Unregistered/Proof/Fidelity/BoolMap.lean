import Aggregate.Circuit.Proof.Fidelity.BoolMap
import Aggregate.Unregistered.Statement.Inner.Bool

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Inner Aggregate.Iop.Inner.Bool8
open Aggregate.Iop.Inner.Any (top bs)

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E] {φ : R →ₐ[K] E}
  {B : Bool8 K E} {y : R}

theorem map_top (r : ℕ → R) : φ (top r) = top fun k => φ (r k) := by simp only [top, map_prod]

theorem map_eh (r p : ℕ → R) : φ (Any.eh r p) = Any.eh (fun k => φ (r k)) fun k => φ (p k) := by
  simp only [Any.eh, map_prod, map_add, map_one]

theorem map_bs (r p : ℕ → R) : φ (bs r p) = bs (fun k => φ (r k)) fun k => φ (p k) := by
  simp only [bs, map_add, map_mul, map_one, map_eh, map_top]

theorem map_sampleWeight (q p : ℕ → R) : φ (Any.sampleWeight (B.pull y) q p) =
    Any.sampleWeight B (fun k => φ (q k)) fun k => φ (p k) := by
  simp only [Any.sampleWeight, pull, map_mul, map_prod, map_add, map_one, map_pow, AlgHom.commutes, map_eqPt]

section
variable (hy : φ y = B.Y)
include hy

theorem map_rr (D : Drawn R) (p : ℕ → R) :
    φ (Any.rr (B.pull y) D p) = Any.rr B (D.map φ) fun k => φ (p k) := by
  simp only [Any.rr, map_add, map_mul, map_sum, map_pulled, map_cr, map_eqv, map_wb0 hy, map_wo hy, map_wb1,
    map_eh]
  rfl

theorem map_kr (D : Drawn R) : φ (Any.kr (B.pull y) D) = Any.kr B (D.map φ) := by
  simp only [Any.kr, map_mul, map_sum, map_eqv, map_wo hy, apply_ite φ, map_zero]
  rfl

theorem map_wrow (D : Drawn R) (tl U : ℕ) (t0 : ℕ → ℕ) (x : Fin 2) (zc : ℕ → R) :
    φ (Any.wrow (B.pull y) D tl U t0 x zc) = Any.wrow B (D.map φ) tl U t0 x fun k => φ (zc k) := by
  simp only [Any.wrow, apply_ite φ, map_add, map_mul, map_sum, map_pulled, map_cr, map_eqv, map_wb0 hy,
    map_zk hy, map_wb1, map_g, map_one]
  rfl

end

structure Same (D D' : Drawn E) : Prop where
  lag : ∀ k < 64, D.lag k = D'.lag k
  al : ∀ k < 5, D.al k = D'.al k
  rt : ∀ k < 12, D.rt k = D'.rt k
  zt : ∀ k < 12, D.zt k = D'.zt k
  zy : ∀ k < 5, D.zy k = D'.zy k

theorem Same.old {D D' : Drawn E} (h : Same D D') : D.Same D' :=
  ⟨h.lag, h.al, fun k hk => h.rt k (by omega), fun k hk => h.zt k (by omega), h.zy⟩

theorem top_congr {r r' : ℕ → E} (h : ∀ k < 12, r k = r' k) : top r = top r' :=
  prod_congr rfl fun k hk => h k (mem_Ico.1 hk).2

theorem eh_congr {r r' : ℕ → E} (h : ∀ k < 12, r k = r' k) (p : ℕ → E) : Any.eh r p = Any.eh r' p :=
  prod_congr rfl fun k hk => by rw [h k (mem_Ico.1 hk).2]

theorem bs_congr {r r' : ℕ → E} (h : ∀ k < 12, r k = r' k) (p : ℕ → E) : bs r p = bs r' p := by
  rw [bs, bs, eh_congr h, top_congr h, h 7 (by norm_num)]

section
variable {D D' : Drawn E} (h : Same D D')
include h

theorem rr_congr (p : ℕ → E) : Any.rr B D p = Any.rr B D' p := by
  have hs : ∀ k < 6, drop 17 p k = drop 17 p k := fun _ _ => rfl
  simp only [Any.rr, pulled_congr h.old _ _ hs, cr_congr h.old hs, B.wb1_congr h.old, h.al 4 (by norm_num),
    eqv_ext (n := 7) fun k hk => h.rt k (by omega), eqv_ext (n := 7) fun k hk => h.zt k (by omega), eh_congr h.rt,
    eh_congr h.zt]

theorem kr_congr : Any.kr B D = Any.kr B D' := by
  simp only [Any.kr, h.al 4 (by norm_num), eqv_ext (n := 7) fun k hk => h.rt k (by omega)]
  refine congrArg _ (sum_congr rfl fun u _ => sum_congr rfl fun j _ => congrArg _ ?_)
  exact sum_congr rfl fun b hb => by rw [h.lag b (mem_range.1 hb)]

theorem wrow_congr {tl : ℕ} (htl : tl ≤ 12) (U : ℕ) (t0 : ℕ → ℕ) (x : Fin 2) (q : ℕ → E) :
    Any.wrow B D tl U t0 x q = Any.wrow B D' tl U t0 x q := by
  have hs : ∀ k < 6, q k = q k := fun _ _ => rfl
  simp only [Any.wrow, pulled_congr h.old _ _ hs, cr_congr h.old hs, B.wb1_congr h.old, h.al 0 (by norm_num),
    h.al 1 (by norm_num), h.al 2 (by norm_num), h.al 3 (by norm_num), h.al 4 (by norm_num),
    eqv_ext (n := tl) fun k hk => h.rt k (by omega), eqv_ext (n := tl) fun k hk => h.zt k (by omega), eqv_ext h.zy]

end

theorem sampleWeight_congr {q q' : ℕ → E} (hq : ∀ k < 17, q k = q' k) (p : ℕ → E) :
    Any.sampleWeight B q p = Any.sampleWeight B q' p := by
  rw [Any.sampleWeight, Any.sampleWeight, eqPt_congr hq fun _ _ => rfl]

end Aggregate.Iop.Fidelity.BoolHalf.Any
