import Aggregate.Circuit.Proof.Fidelity.GadgetTab
import Aggregate.Inner.Statement.BoolHalf

open Finset Polynomial

namespace Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]

def Bool8.pull (B : Bool8 K E) (y : R) : Bool8 K R :=
  ⟨B.x, B.A, B.t₁, B.t₂, B.t₃, y, B.s, B.c, B.msg⟩

def Drawn.map (φ : R →ₐ[K] E) (D : Drawn R) : Drawn E :=
  ⟨fun k => φ (D.lag k), fun k => φ (D.al k), fun k => φ (D.rt k), fun k => φ (D.zt k),
    fun k => φ (D.zy k)⟩

variable (φ : R →ₐ[K] E)

theorem map_eqv (n : ℕ) (p : ℕ → R) (j : ℕ) : φ (eqv n p j) = eqv n (fun k => φ (p k)) j := by
  simp only [eqv, map_prod, apply_ite φ, map_add, map_one]

theorem map_eqPt (n : ℕ) (a b : ℕ → R) :
    φ (eqPt n a b) = eqPt n (fun k => φ (a k)) fun k => φ (b k) := by
  simp only [eqPt, map_prod, map_add, map_one]

theorem map_msgAt (w : ℕ → BitVec 64) (zc : ℕ → R) :
    φ (msgAt w zc) = msgAt w fun k => φ (zc k) := by
  simp only [msgAt, map_sum, map_mul, apply_ite φ, map_eqv, map_zero, map_add, map_one]
  rfl

theorem map_point {m : ℕ} (v : Fin m → R) (k : ℕ) : φ (point v k) = point (fun i => φ (v i)) k := by
  unfold point; split_ifs <;> simp

theorem map_basis (s : Finset ℕ) (v : ℕ → R) (i : ℕ) (z : R) :
    φ ((Lagrange.basis s v i).eval z) = (Lagrange.basis s (fun k => φ (v k)) i).eval (φ z) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X,
    map_prod, map_mul, map_inv₀, map_sub]

namespace Bool8
variable (B : Bool8 K E) (y : R)

theorem map_f8 (v : ℕ) : φ ((B.pull y).f8 v) = B.f8 v := by
  simp only [f8, pull, map_sum, apply_ite φ, map_pow, AlgHom.commutes, map_zero]

theorem map_tw (v : ℕ) : φ ((B.pull y).tw v) = B.tw v := φ.commutes _

theorem map_g (k : ℕ) : φ ((B.pull y).g k) = B.g k := by
  simp only [g, pull, map_pow, AlgHom.commutes]

theorem map_d (k : ℕ) : φ ((B.pull y).d k) = B.d k := by
  simp only [d, map_div₀, map_mul, map_g]

theorem map_r0 : φ (B.pull y).r0 = B.r0 := φ.commutes _

theorem map_lag (z : R) (i : ℕ) : φ ((B.pull y).lag z i) = B.lag (φ z) i := by
  simp only [lag, map_basis, map_f8]

theorem map_skip (gs : Fin 63 → R) (z : R) :
    φ ((B.pull y).skip gs z) = B.skip (fun i => φ (gs i)) (φ z) := by
  simp only [skip, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, map_sum, map_mul,
    map_basis, map_f8, apply_ite φ, map_zero, map_point]

theorem map_sampleWeight (q p : ℕ → R) :
    φ ((B.pull y).sampleWeight q p) = B.sampleWeight (fun k => φ (q k)) fun k => φ (p k) := by
  simp only [sampleWeight, pull, map_mul, map_prod, map_add, map_one, map_pow, AlgHom.commutes,
    map_eqPt]

theorem map_cr (D : Drawn R) (a : ℕ → R) (n : ℕ) :
    φ (cr D a n) = cr (D.map φ) (fun k => φ (a k)) n := by
  simp only [cr, map_sum, map_mul, map_eqv, Drawn.map]

theorem map_wb1 (D : Drawn R) (i : ℕ) : φ ((B.pull y).wb1 D i) = B.wb1 (D.map φ) i := by
  have h : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  simp only [wb1, map_mul, map_eqv, map_d, Drawn.map]
  generalize i % 5 = k at h ⊢
  interval_cases k <;> simp

theorem map_pulled (D : Drawn R) (wb a w : ℕ → R) : φ (pulled D wb a w) =
    pulled (D.map φ) (fun k => φ (wb k)) (fun k => φ (a k)) fun k => φ (w k) := by
  simp only [pulled, map_sum, map_mul, map_add, map_cr]

variable {φ B y} (hy : φ y = B.Y)
include hy

theorem map_zk (v : ℕ) : φ ((B.pull y).zk v) = B.zk v := by
  simp only [zk, apply_ite φ, map_add, map_mul, map_tw, map_f8, map_zero]
  simp only [pull, hy, AlgHom.commutes]

theorem map_wb0 (i : ℕ) : φ ((B.pull y).wb0 i) = B.wb0 i := by
  simp only [wb0, map_mul, map_add, map_zk hy, map_g, apply_ite φ, map_pow, map_d, map_zero]

theorem map_wo (i : ℕ) : φ ((B.pull y).wo i) = B.wo i := by
  simp only [wo, map_mul, map_zk hy, map_g]

theorem map_rr (D : Drawn R) (p : ℕ → R) :
    φ ((B.pull y).rr D p) = B.rr (D.map φ) fun k => φ (p k) := by
  simp only [rr, map_add, map_mul, map_sum, map_pulled, map_cr, map_eqv, map_wb0 hy, map_wo hy,
    map_wb1]
  rfl

theorem map_kr (D : Drawn R) : φ ((B.pull y).kr D) = B.kr (D.map φ) := by
  simp only [kr, map_mul, map_sum, map_eqv, map_wo hy, apply_ite φ, map_zero]
  rfl

theorem map_wrow (D : Drawn R) (zc : ℕ → R) :
    φ ((B.pull y).wrow D zc) = B.wrow (D.map φ) fun k => φ (zc k) := by
  simp only [wrow, map_add, map_mul, map_sum, map_pulled, map_cr, map_eqv, map_wb0 hy, map_zk hy,
    map_wb1, map_g, map_one]
  rfl

end Bool8

structure Drawn.Same (D D' : Drawn E) : Prop where
  lag : ∀ k < 64, D.lag k = D'.lag k
  al : ∀ k < 5, D.al k = D'.al k
  rt : ∀ k < 8, D.rt k = D'.rt k
  zt : ∀ k < 8, D.zt k = D'.zt k
  zy : ∀ k < 5, D.zy k = D'.zy k

theorem eqv_ext {n : ℕ} {p q : ℕ → E} (h : ∀ k < n, p k = q k) : eqv n p = eqv n q :=
  funext fun i => Fidelity.eqv_congr h i

theorem eqv_drop {n a m : ℕ} {p q : ℕ → E} (h : ∀ k < m, p k = q k) (hm : a + n ≤ m) :
    eqv n (drop a p) = eqv n (drop a q) := eqv_ext fun k hk => h _ (by omega)

theorem eqPt_congr {n : ℕ} {a a' b b' : ℕ → E} (ha : ∀ k < n, a k = a' k)
    (hb : ∀ k < n, b k = b' k) : eqPt n a b = eqPt n a' b' :=
  prod_congr rfl fun k hk => by rw [ha k (mem_range.1 hk), hb k (mem_range.1 hk)]

theorem msgAt_congr (w : ℕ → BitVec 64) {q q' : ℕ → E} (h : ∀ k < 20, q k = q' k) :
    msgAt w q = msgAt w q' := by
  simp only [msgAt, eqv_drop (n := 13) (a := 7) h le_rfl, h 6 (by norm_num),
    eqv_ext (n := 6) fun k hk => h k (by omega)]

namespace Bool8
variable (B : Bool8 K E) {D D' : Drawn E} (h : D.Same D')
include h

theorem cr_congr {a a' : ℕ → E} (ha : ∀ k < 6, a k = a' k) : cr D a = cr D' a' :=
  funext fun n => sum_congr rfl fun b _ => by
    rw [eqv_ext ha, h.lag _ (Nat.mod_lt _ (by norm_num))]

theorem wb1_congr : B.wb1 D = B.wb1 D' := by
  funext i
  simp only [wb1, eqv_ext h.zy, h.al 0 (by norm_num), h.al 1 (by norm_num), h.al 2 (by norm_num),
    h.al 3 (by norm_num)]

theorem pulled_congr (wb w : ℕ → E) {a a' : ℕ → E} (ha : ∀ k < 6, a k = a' k) :
    pulled D wb a w = pulled D' wb a' w := by
  simp only [pulled, cr_congr h ha]

theorem rr_congr {p p' : ℕ → E} (hp : ∀ k < 19, p k = p' k) : B.rr D p = B.rr D' p' := by
  have hs : ∀ k < 6, drop 13 p k = drop 13 p' k := fun k hk => hp _ (by omega)
  simp only [rr, pulled_congr h _ _ hs, cr_congr h hs, B.wb1_congr h, h.al 4 (by norm_num),
    eqv_ext h.rt, eqv_ext h.zt, eqv_drop (n := 5) (a := 8) hp (by norm_num),
    eqv_ext (n := 8) fun k hk => hp k (by omega)]

theorem kr_congr : B.kr D = B.kr D' := by
  simp only [kr, h.al 4 (by norm_num), eqv_ext h.rt]
  refine congrArg _ (sum_congr rfl fun u _ => sum_congr rfl fun j _ => congrArg _ ?_)
  exact sum_congr rfl fun b hb => by rw [h.lag b (mem_range.1 hb)]

theorem wrow_congr {q q' : ℕ → E} (hq : ∀ k < 20, q k = q' k) : B.wrow D q = B.wrow D' q' := by
  have hs : ∀ k < 6, q k = q' k := fun k hk => hq _ (by omega)
  have hi : ∀ k < 13, drop 7 q k = drop 7 q' k := fun k hk => hq _ (by omega)
  simp only [wrow, pulled_congr h _ _ hs, cr_congr h hs, B.wb1_congr h, h.al 0 (by norm_num),
    h.al 1 (by norm_num), h.al 2 (by norm_num), h.al 3 (by norm_num), h.al 4 (by norm_num),
    eqv_ext h.rt, eqv_ext h.zt, eqv_ext h.zy, hq 6 (by norm_num),
    eqv_drop (n := 4) (a := 3) hi (by norm_num), eqv_drop (n := 6) (a := 7) hi (by norm_num),
    eqv_drop (n := 8) (a := 5) hi (by norm_num), eqv_ext (n := 3) fun k hk => hi k (by omega),
    eqv_ext (n := 5) fun k hk => hi k (by omega)]

omit h in
theorem sampleWeight_congr {q q' p p' : ℕ → E} (hq : ∀ k < 13, q k = q' k)
    (hp : ∀ k < 19, p k = p' k) : B.sampleWeight q p = B.sampleWeight q' p' := by
  rw [sampleWeight, sampleWeight, eqPt_congr hq fun k hk => hp k (by omega)]
  exact congrArg (· * _) (prod_congr rfl fun k hk => by rw [hp _ (by have := mem_range.1 hk; omega)])

end Bool8

end Aggregate.Iop.Inner
