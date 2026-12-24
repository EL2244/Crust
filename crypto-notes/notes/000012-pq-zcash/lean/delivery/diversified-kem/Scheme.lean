/- Addr, Enc, Dec over an abstract coefficient ring, abstract oracles; good coins are accepted. -/
import Code
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
namespace DiversifiedKem
open Finset

abbrev Zq := ZMod (2 ^ 32)
abbrev P := Fin 256 → ℤ

theorem cast_eq (a b : ℤ) : (a : Zq) = (b : Zq) ↔ (a - b) % 2 ^ 32 = 0 := by
  rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]
  have : ((2 ^ 32 : ℕ) : ℤ) = 2 ^ 32 := by norm_num
  rw [this]; omega

section
variable {R : Type} [CommRing R] (co : R ≃+ (Fin 256 → Zq))

def ofZ (p : P) : R := co.symm (fun i => (p i : Zq))
def toZ (x : R) : P := fun i => ((co x i).val : ℤ)
def RdR (B : ℕ) (x : R) (t : P) : P := fun i => Rd B (toZ co x i) (t i)
def LfR (B : ℕ) (b t : P) : R := ofZ co (fun i => Lf B (b i) (t i))
/-- the rounding error D/2 - ((y + t) mod D), half included -/
def eps (B : ℕ) (x : R) (t : P) : R :=
  ofZ co (fun i => 2 ^ (31 - B) - (toZ co x i + t i) % 2 ^ (32 - B))

theorem co_ofZ (p : P) (i) : co (ofZ co p) i = (p i : Zq) := by simp [ofZ]
theorem cast_toZ (x : R) (i) : ((toZ co x i : ℤ) : Zq) = co x i := by
  unfold toZ; rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem lf_rd (B : ℕ) (hB : B = 11 ∨ B = 12) (x : R) (t : P) :
    LfR co B (RdR co B x t) t = x + eps co B x t := by
  apply co.injective; funext i
  rw [map_add, Pi.add_apply, LfR, eps, co_ofZ, co_ofZ, ← cast_toZ co x i, ← Int.cast_add, cast_eq]
  unfold RdR Rd Lf
  rcases hB with rfl | rfl <;> norm_num only <;> omega

theorem lf_v (x : R) (t c : P) :
    LfR co 5 (fun i => (RdR co 5 x t i + 16 * c i) % 32) t
      = ofZ co (fun i => 2 ^ 31 * c i) + (x + eps co 5 x t) := by
  apply co.injective; funext i
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, LfR, eps, co_ofZ, co_ofZ, co_ofZ,
    ← cast_toZ co x i, ← Int.cast_add, ← Int.cast_add, cast_eq]
  unfold RdR Rd Lf
  norm_num only; omega
end

abbrev W := BitVec 256
abbrev Ix := BitVec 128
abbrev Seed := ℕ → Bool

/-- oracles composed with their samplers: arbitrary functions -/
structure Ora (R : Type) where
  Tu : Fin 4 → P
  Tv : P
  S : W → Fin 4 → R
  F : W → Ix → W
  X : Ix → W → (Fin 4 → Fin 4 → R) × (Fin 4 → P)
  E : W → Ix → W → Fin 4 → R
  H : (Fin 4 → P) → W
  Gc : Seed → W → Ix → W → W → (Fin 4 → R) × (Fin 4 → R) × R
  M : Seed → W → Ix
  K : Seed → W → Ix → W → W → Option W → W

structure Address where
  d : Ix
  g : W
  b : Fin 4 → P
structure Ct where
  u : Fin 4 → P
  v : P
  x : Ix

variable {R : Type} [CommRing R] (co : R ≃+ (Fin 256 → Zq)) (O : Ora R)

def Addr (dk : W) (d : Ix) : Address :=
  let g := O.F dk d
  let At := O.X d g
  ⟨d, g, fun j => RdR co 12 (∑ k, At.1 j k * O.S dk k + O.E dk d g j) (At.2 j)⟩

def Enc (a : Address) (mu : Seed) (ad : W) (cx : Option W) : Ct × W :=
  let At := O.X a.d a.g
  let h := O.H a.b
  let G := O.Gc mu ad a.d a.g h
  (⟨fun k => RdR co 11 (∑ j, G.1 j * At.1 j k + G.2.1 k) (O.Tu k),
    fun i => (RdR co 5 (∑ j, G.1 j * LfR co 12 (a.b j) (At.2 j) + G.2.2) O.Tv i
      + 16 * bit (C mu 6 i)) % 32,
    a.d ^^^ O.M mu ad⟩, O.K mu ad a.d a.g h cx)

def zR (dk : W) (c : Ct) : R := LfR co 5 c.v O.Tv - ∑ k, LfR co 11 (c.u k) (O.Tu k) * O.S dk k
def zI (dk : W) (c : Ct) (i : ℕ) : ℤ := if h : i < 256 then cen (toZ co (zR co O dk c) ⟨i, h⟩) else 0

open Classical in
/-- cx is a function of d (constant if fixed) -/
noncomputable def Dec (dk : W) (c : Ct) (ad : W) (cx : Ix → Option W) : Option (Ix × Seed × W) :=
  let mu := (dec 6 (fun i => inp (zI co O dk c i))).1
  let d := c.x ^^^ O.M mu ad
  let e := Enc co O (Addr co O dk d) mu ad (cx d)
  if e.1 = c then some (d, mu, e.2) else none

/-- the noise, a function of key, index and coins G = (r, e1, e2) only -/
def xi (dk : W) (d : Ix) (G : (Fin 4 → R) × (Fin 4 → R) × R) : R :=
  let g := O.F dk d
  let At := O.X d g
  let s := O.S dk
  let e := O.E dk d g
  ∑ j, G.1 j * (e j + eps co 12 (∑ k, At.1 j k * s k + e j) (At.2 j))
    - ∑ k, (G.2.1 k + eps co 11 (∑ j, G.1 j * At.1 j k + G.2.1 k) (O.Tu k)) * s k
    + G.2.2 + eps co 5 (∑ j, G.1 j * LfR co 12 ((Addr co O dk d).b j) (At.2 j) + G.2.2) O.Tv

def coins (dk : W) (d : Ix) (mu : Seed) (ad : W) :=
  O.Gc mu ad d (O.F dk d) (O.H (Addr co O dk d).b)

theorem ring_id (A : Fin 4 → Fin 4 → R) (r s e eb e1 eu : Fin 4 → R) (m e2 ev : R) :
    m + (∑ j, r j * (∑ k, A j k * s k + e j + eb j) + e2 + ev)
      - ∑ k, (∑ j, r j * A j k + e1 k + eu k) * s k
    = m + (∑ j, r j * (e j + eb j) - ∑ k, (e1 k + eu k) * s k + e2 + ev) := by
  simp only [Fin.sum_univ_four]; ring

/-- z = (q/2) C(mu) + xi -/
theorem z_eq (dk : W) (d : Ix) (mu : Seed) (ad : W) (cx : Option W) :
    zR co O dk (Enc co O (Addr co O dk d) mu ad cx).1
      = ofZ co (fun i => 2 ^ 31 * bit (C mu 6 i)) + xi co O dk d (coins co O dk d mu ad) := by
  simp only [zR, Enc, xi, coins]
  rw [lf_v co _ _ (fun i => bit (C mu 6 i))]
  simp only [Addr, lf_rd co 11 (Or.inl rfl), lf_rd co 12 (Or.inr rfl)]
  exact ring_id _ _ _ _ _ _ _ _ _ _

/-- good coins: Dec accepts and returns index, seed and key -/
theorem good_accepts (dk : W) (d : Ix) (mu : Seed) (ad : W) (cx : Ix → Option W)
    (hmu : ∀ j, 247 ≤ j → mu j = false) (N : ℕ → ℤ)
    (hlift : ∀ i : Fin 256, (N i : Zq) = co (xi co O dk d (coins co O dk d mu ad)) i)
    (hN : Small4 256 (2 ^ 32 - 2 ^ 12) N) :
    Dec co O dk (Enc co O (Addr co O dk d) mu ad (cx d)).1 ad cx
      = some (d, mu, (Enc co O (Addr co O dk d) mu ad (cx d)).2) := by
  have hm : (dec 6 (fun i => inp (zI co O dk (Enc co O (Addr co O dk d) mu ad (cx d)).1 i))).1 = mu := by
    funext j
    rw [dec_noise mu 6 _ N _ hN j, pos6]
    · split_ifs with h
      · rfl
      · exact (hmu j (by omega)).symm
    · intro i hi
      rw [len6] at hi
      unfold zI
      rw [dif_pos hi]
      obtain ⟨a, b, c⟩ := cen_spec (toZ co (zR co O dk (Enc co O (Addr co O dk d) mu ad (cx d)).1) ⟨i, hi⟩)
      refine ⟨a, b, ?_⟩
      rw [← cast_eq] at c ⊢
      rw [c, cast_toZ, z_eq, map_add, Pi.add_apply, co_ofZ, ← hlift, Int.cast_add]
  have hx : (Enc co O (Addr co O dk d) mu ad (cx d)).1.x ^^^ O.M mu ad = d := by
    show d ^^^ O.M mu ad ^^^ O.M mu ad = d
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  simp only [Dec, hm, hx, if_true]

/-! The ring Z_q[X]/(X^256 + 1) with the monomial basis. -/
open Polynomial
instance : Fact (1 < 2 ^ 32) := ⟨by norm_num⟩
noncomputable def phi (n : ℕ) : Zq[X] := X ^ n + Polynomial.C 1
theorem phi_monic {n : ℕ} (hn : n ≠ 0) : (phi n).Monic := monic_X_pow_add_C _ hn
theorem phi_deg (n : ℕ) : (phi n).natDegree = n := natDegree_X_pow_add_C
noncomputable def bas {n : ℕ} (hn : n ≠ 0) : Module.Basis (Fin n) Zq (AdjoinRoot (phi n)) :=
  (AdjoinRoot.powerBasis' (phi_monic hn)).basis.reindex (finCongr (phi_deg n))
noncomputable def con {n : ℕ} (hn : n ≠ 0) : AdjoinRoot (phi n) ≃+ (Fin n → Zq) :=
  (bas hn).equivFun.toAddEquiv
theorem con_symm {n : ℕ} (hn : n ≠ 0) (p : Fin n → Zq) :
    (con hn).symm p = ∑ i, p i • AdjoinRoot.root (phi n) ^ (i : ℕ) := by
  show (bas hn).equivFun.symm p = _
  rw [Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (Module.Basis.reindex_apply _ _ _).trans (PowerBasis.basis_eq_pow _ _)
abbrev Rq := AdjoinRoot (phi 256)
noncomputable def coq : Rq ≃+ (Fin 256 → Zq) := con (n := 256) (by norm_num)
/-- coq reads coefficients: it inverts p ↦ ∑ p_i X^i -/
theorem coq_symm (p : Fin 256 → Zq) :
    coq.symm p = ∑ i, p i • AdjoinRoot.root (phi 256) ^ (i : ℕ) := con_symm (n := 256) _ p

theorem good_accepts_Rq (O : Ora Rq) (dk : W) (d : Ix) (mu : Seed) (ad : W) (cx : Ix → Option W)
    (hmu : ∀ j, 247 ≤ j → mu j = false) (N : ℕ → ℤ)
    (hlift : ∀ i : Fin 256, (N i : Zq) = coq (xi coq O dk d (coins coq O dk d mu ad)) i)
    (hN : Small4 256 (2 ^ 32 - 2 ^ 12) N) :
    Dec coq O dk (Enc coq O (Addr coq O dk d) mu ad (cx d)).1 ad cx
      = some (d, mu, (Enc coq O (Addr coq O dk d) mu ad (cx d)).2) :=
  good_accepts coq O dk d mu ad cx hmu N hlift hN

#print axioms z_eq
#print axioms good_accepts
#print axioms coq_symm
#print axioms good_accepts_Rq
end DiversifiedKem
