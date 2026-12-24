import Model.Smooth.Ideal
import Model.Smooth.Mean1
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp Sm.MeanAux
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo Noise.avgVec

open Sig.Assemble (Rq ofInts toq matVec)

/-- Polynomial i of a flat vector, modulo q (specs/moulin-signing.md, section 1: coefficient i of polynomial j stands at
place 256j + i). -/
def polyQ (v : Nat → Int) (i : Nat) : Rq := ofInts fun j => v (256 * i + j)
/-- Ā ȳ = A y + y' modulo q, as a flat vector of 2,048 coefficients. -/
def phi (A : Nat → Nat → Rq) (y : Nat → Int) : Nat → Fq := fun m =>
  if m < 2048 then (matVec A (polyQ y) (m / 256) + polyQ y (7 + m / 256)).coeff (m % 256) else 0
def matOf (v : Nat → Nat) : Nat → Nat → Rq := fun r l => ofInts fun j => v (256 * (7 * r + l) + j)
/-- The variances, part by part. -/
def tv (t₁ t₂ : ℝ) : Nat → ℝ := fun i => if i < 1792 then t₁ else t₂

open Classical in
noncomputable def zeroSet (y : Nat → Int) : Nat → Nat := fun k =>
  if k < 256 ∧ ∀ j, j < 7 → ev k (blk 256 j y) = 0 then 1 else 0

namespace MeanAux

theorem coeff_sub (a b : Rq) (j : Nat) : (a - b).coeff j = a.coeff j - b.coeff j := rfl
theorem coeff_zero (j : Nat) : (0 : Rq).coeff j = 0 := NP.zero_f _

theorem polyQ_sub (y z : Nat → Int) (i : Nat) : polyQ (fun n => y n - z n) i = polyQ y i - polyQ z i :=
  NP.ext_coeff (fun j hj => by
    rw [coeff_sub]
    unfold polyQ ofInts
    rw [NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj]
    exact Ring.intCast_sub _ _)

theorem phi_zero_iff (A : Nat → Nat → Rq) (y : Nat → Int) :
    (phi A y = fun _ => 0) ↔ ∀ i, i < 8 → matVec A (polyQ y) i + polyQ y (7 + i) = 0 := by
  constructor
  · intro h i hi
    apply NP.ext_coeff; intro j hj
    have := congrFun h (256 * i + j)
    unfold phi at this
    rw [if_pos (by omega), show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this
    rw [this, coeff_zero]
  · intro h
    funext m
    unfold phi
    split
    · rw [h _ (by omega), coeff_zero]
    · rfl

theorem ev_blk (k j : Nat) (y : Nat → Int) : ev k (blk 256 j y) = NP.slot Stock.ζ k (polyQ y j) := by
  unfold ev polyQ
  rw [Assemble.ofInts_congr (f := blk 256 j y) (g := fun i => y (256 * j + i)) (fun i hi => by rw [blk_lt j y hi])]

theorem zeroSet_iff (y : Nat → Int) {k : Nat} (hk : k < 256) :
    zeroSet y k = 1 ↔ ∀ l, l < 7 → NP.slot Stock.ζ k (polyQ y l) = 0 := by
  unfold zeroSet
  split
  · next h => exact ⟨fun _ l hl => by rw [← ev_blk]; exact h.2 l hl, fun _ => rfl⟩
  · next h => exact ⟨fun e => absurd e (by decide), fun e => absurd ⟨hk, fun l hl => by rw [ev_blk]; exact e l hl⟩ h⟩

theorem zeroSet_sub (y : Nat → Int) : IsSub (zeroSet y) := by
  refine ⟨fun i hi => ?_, fun i _ => ?_⟩
  · unfold zeroSet; rw [if_neg (fun h => by omega)]
  · unfold zeroSet; split <;> decide

theorem zeta_ord (m : Nat) (h0 : 0 < m) (h1 : m < 256) : Stock.ζ ^ (2 * m) ≠ 1 := by
  have all : ∀ m, m < 256 → 0 < m → (ZP.ofNat (powMod (ZP.val Stock.ζ) (2 * m) 8380417) : Fq) ≠ 1 := by
    decide +kernel
  rw [ZP.pow_eq_powMod]; exact all m h1 h0
theorem ne256 : (256 : Fq) ≠ 0 := by decide +kernel

def rowOf (u : Nat → Nat) (l : Nat) : Rq := ofInts fun j => u (256 * l + j)
def RowOK (y : Nat → Int) (i : Nat) (u : Nat → Nat) : Prop :=
  sumTo 7 (fun l => rowOf u l * polyQ y l) + polyQ y (7 + i) = 0
def toRow (W : Nat → Fq) (n : Nat) : Nat :=
  if n < 1792 then ((NP.interp Stock.ζ fun k => W (7 * k + n / 256)).coeff (n % 256)).val else 0

theorem rowOf_toRow (W : Nat → Fq) {l : Nat} (hl : l < 7) :
    rowOf (toRow W) l = NP.interp Stock.ζ fun k => W (7 * k + l) :=
  NP.ext_coeff (fun j hj => by
    unfold rowOf ofInts
    rw [NP.coeff_ofCoeffs _ hj]
    unfold toRow
    dsimp only
    rw [if_pos (by omega), show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
    exact ZP.intCast_val _)

theorem slot_toRow (W : Nat → Fq) {l k : Nat} (hl : l < 7) (hk : k < 256) :
    NP.slot Stock.ζ k (rowOf (toRow W) l) = W (7 * k + l) := by
  rw [rowOf_toRow W hl]
  exact NP.slot_interp Stock.ζ_pow_256 zeta_ord ne256 _ hk

theorem toRow_mem (W : Nat → Fq) : Supp 1792 (toRow W) ∧ Noise.InRange 𝐪ₙ 1792 (toRow W) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · unfold toRow; rw [if_neg (by omega)]
  · unfold toRow; rw [if_pos hi]; exact ZP.val_lt _

theorem toRow_inj {W W' : Nat → Fq} (h : Supp 1792 W) (h' : Supp 1792 W') (e : toRow W = toRow W') : W = W' := by
  refine h.ext h' (fun n hn => ?_)
  have a := slot_toRow W (l := n % 7) (k := n / 7) (by omega) (by omega)
  have b := slot_toRow W' (l := n % 7) (k := n / 7) (by omega) (by omega)
  rw [show 7 * (n / 7) + n % 7 = n by omega] at a b
  rw [← a, ← b, e]

theorem toRow_surj {u : Nat → Nat} (h : Supp 1792 u) (hr : Noise.InRange 𝐪ₙ 1792 u) :
    ∃ W : Nat → Fq, Supp 1792 W ∧ toRow W = u := by
  refine ⟨cut 1792 (fun n => NP.slot Stock.ζ (n / 7) (rowOf u (n % 7))), supp_cut _ _, ?_⟩
  refine (toRow_mem _).1.ext h (fun n hn => ?_)
  have e : rowOf (toRow (cut 1792 (fun n => NP.slot Stock.ζ (n / 7) (rowOf u (n % 7))))) (n / 256)
      = rowOf u (n / 256) :=
    NP.ext_slot Stock.ζ_pow_256 zeta_ord ne256 (fun k hk => by
      rw [slot_toRow _ (by omega) hk, cut_lt _ (by omega), show (7 * k + n / 256) / 7 = k by omega,
        show (7 * k + n / 256) % 7 = n / 256 by omega])
  have e2 := congrArg (fun a => Assemble.coef a (n % 256)) e
  have r1 := (toRow_mem (cut 1792 (fun n => NP.slot Stock.ζ (n / 7) (rowOf u (n % 7))))).2 n hn
  have r2 := hr n hn
  generalize toRow _ = u' at *
  unfold rowOf at e2
  have e3 : ((u' (256 * (n / 256) + n % 256) : Nat) : Int) % 𝐪 = ((u (256 * (n / 256) + n % 256) : Nat) : Int) % 𝐪 :=
    (Assemble.coef_ofInts _ (Nat.mod_lt n (by decide))).symm.trans
      (e2.trans (Assemble.coef_ofInts _ (Nat.mod_lt n (by decide))))
  rw [show 256 * (n / 256) + n % 256 = n by omega] at e3
  omega

theorem row_iff (y : Nat → Int) (i : Nat) (W : Nat → Fq) :
    RowOK y i (toRow W) ↔ ∀ k, k < 256 →
      sumTo 7 (fun l => blk 7 k W l * NP.slot Stock.ζ k (polyQ y l)) + NP.slot Stock.ζ k (polyQ y (7 + i)) = 0 := by
  have hs : ∀ k, k < 256 → NP.slot Stock.ζ k (sumTo 7 (fun l => rowOf (toRow W) l * polyQ y l) + polyQ y (7 + i))
      = sumTo 7 (fun l => blk 7 k W l * NP.slot Stock.ζ k (polyQ y l)) + NP.slot Stock.ζ k (polyQ y (7 + i)) := by
    intro k hk
    have H := NP.isHom_slot Stock.ζ_pow_256 k
    rw [H.map_add, H.map_sumTo]
    congr 1
    exact sumTo_congr (fun l hl => by rw [H.map_mul, slot_toRow W hl hk, blk_lt k W hl])
  unfold RowOK
  constructor
  · intro h k hk
    rw [← hs k hk, h]; exact (NP.isHom_slot Stock.ζ_pow_256 k).map_zero
  · intro h
    exact NP.ext_slot Stock.ζ_pow_256 zeta_ord ne256 (fun k hk => by
      rw [hs k hk, h k hk]; exact (NP.isHom_slot Stock.ζ_pow_256 k).map_zero.symm)

theorem pow_split (Q : ℝ) (a b c d n : Nat) (h : n = a * b * c + d) : Q ^ n = ((Q ^ a) ^ b) ^ c * Q ^ d := by
  subst h; rw [Semiring.pow_add, Noise.pow_mul', Noise.pow_mul']
theorem pow_pow (Q : ℝ) (a b n : Nat) (h : n = a * b) : Q ^ n = (Q ^ a) ^ b := by
  subst h; rw [Noise.pow_mul']

open Classical in
theorem row_count (y : Nat → Int) (i : Nat) :
    HasSum (fun u : Nat → Nat => Supp 1792 u ∧ Noise.InRange 𝐪ₙ 1792 u) (fun u => (iv (RowOK y i u) : ℝ))
      (((𝐪ₙ : ℝ) ^ 6) ^ 256 * ((𝐪ₙ : ℝ) ^ ones 256 (zeroSet y) * iv (InI (zeroSet y) (blk 256 (7 + i) y)))) := by
  have h1 := hasSum_blocks (α := Fq) 256 7 (S := fun _ => All)
    (F := fun k x => (iv (sumTo 7 (fun l => x l * NP.slot Stock.ζ k (polyQ y l))
      + NP.slot Stock.ζ k (polyQ y (7 + i)) = 0) : ℝ))
    (s := fun k => (𝐪ₙ : ℝ) ^ 6 * (if zeroSet y k = 1 then (𝐪ₙ : ℝ) * iv (NP.slot Stock.ζ k (polyQ y (7 + i)) = 0) else 1))
    (fun k hk => slot_count _ _ _ (zeroSet_iff y hk))
  have e1 : prodTo 256 (fun k => if zeroSet y k = 1 then (𝐪ₙ : ℝ) * iv (NP.slot Stock.ζ k (polyQ y (7 + i)) = 0) else 1)
      = (𝐪ₙ : ℝ) ^ ones 256 (zeroSet y) * iv (InI (zeroSet y) (blk 256 (7 + i) y)) :=
    prod_ones 256 (zeroSet y) (zeroSet_sub y).2 (𝐪ₙ : ℝ)
      ⟨fun h k hk hz => (ev_blk k (7 + i) y).symm.trans (h k hk hz), fun h k hk hz => (ev_blk k (7 + i) y).trans (h k hk hz)⟩
  rw [prodTo_mul, prodTo_const, e1] at h1
  refine (hasSum_bij (S := fun u : Nat → Nat => Supp 1792 u ∧ Noise.InRange 𝐪ₙ 1792 u)
    (f := fun u => (iv (RowOK y i u) : ℝ)) (T := Supp 1792) toRow (fun W _ => toRow_mem W)
    (fun W W' h h' e => toRow_inj h h' e) (fun u hu => toRow_surj hu.1 hu.2)).1 ?_
  refine h1.congr (fun W => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => trivial⟩⟩) (fun W _ => ?_)
  exact iv_all 256 (row_iff y i W)

theorem matOf_row (v : Nat → Nat) (y : Nat → Int) (i : Nat) :
    matVec (matOf v) (polyQ y) i = sumTo 7 (fun l => rowOf (blk 1792 i v) l * polyQ y l) := by
  unfold matVec
  refine sumTo_congr (fun l hl => ?_)
  have : matOf v i l = rowOf (blk 1792 i v) l := Assemble.ofInts_congr (fun j hj => by
    rw [blk_lt i v (show 256 * l + j < 1792 by omega), show 1792 * i + (256 * l + j) = 256 * (7 * i + l) + j by omega])
  rw [this]

end MeanAux

theorem phi_hom (A : Nat → Nat → Rq) : Hom 2048 (phi A) := by
  refine ⟨fun y m hm => ?_, fun y z => ?_⟩
  · unfold phi; rw [if_neg (by omega)]
  · funext m
    unfold phi
    split
    · have e : matVec A (polyQ fun i => y i - z i) (m / 256)
          = matVec A (polyQ y) (m / 256) - matVec A (polyQ z) (m / 256) := by
        unfold matVec
        rw [← sumTo_sub]
        exact sumTo_congr (fun l _ => by rw [polyQ_sub]; grind)
      rw [e, polyQ_sub, ← coeff_sub]
      congr 1; grind
    · grind

open Classical in
theorem share_kernel (y : Nat → Int) :
    (𝐪ₙ : ℝ) ^ 2048 * Noise.avgVec 𝐪ₙ 14336 (fun v => (iv (phi (matOf v) y = fun _ => 0) : ℝ))
      = prodTo 8 (fun i => (𝐪ₙ : ℝ) ^ ones 256 (zeroSet y) * iv (InI (zeroSet y) (blk 256 (7 + i) y))) := by
  have h1 := hasSum_avgVec (N := 𝐪ₙ) (by decide) 14336
    (F := fun v => (iv (phi (matOf v) y = fun _ => 0) : ℝ)) (fun _ _ => iv_nn _)
  have h2 := hasSum_blocks (α := Nat) 8 1792 (S := fun _ => Noise.InRange 𝐪ₙ 1792)
    (F := fun i u => (iv (RowOK y i u) : ℝ)) (fun i _ => row_count y i)
  have h3 := h2.congr (S' := fun U : Nat → Nat => Supp 14336 U ∧ Noise.InRange 𝐪ₙ 14336 U)
    (g := fun v => (iv (phi (matOf v) y = fun _ => 0) : ℝ))
    (fun U => ⟨fun h => ⟨h.1, fun n hn => by
        have := h.2 (n / 1792) (by omega) (n % 1792) (by omega)
        rwa [blk_lt _ U (by omega), show 1792 * (n / 1792) + n % 1792 = n by omega] at this⟩,
      fun h => ⟨h.1, fun j hj i hi => by rw [blk_lt j U hi]; exact h.2 _ (by omega)⟩⟩)
    (fun v _ => iv_all 8 (by
      rw [phi_zero_iff]
      exact ⟨fun h i hi => by have := h i hi; rw [matOf_row] at this; exact this,
        fun h i hi => by rw [matOf_row]; exact h i hi⟩))
  have e := h1.unique h3
  rw [prodTo_mul, prodTo_const, pow_split _ 6 256 8 2048 14336 rfl] at e
  have hq : (0 : ℝ) < (((𝐪ₙ : ℝ) ^ 6) ^ 256) ^ 8 :=
    Noise.pow_pos' (Noise.pow_pos' (Noise.pow_pos' (Noise.cast_pos (by decide)) _) _) _
  exact cancel hq e

end Sm
