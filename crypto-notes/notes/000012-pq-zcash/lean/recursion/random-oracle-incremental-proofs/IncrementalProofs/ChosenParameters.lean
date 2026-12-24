import IncrementalProofs.BatchFragment
import IncrementalProofs.ShearsOnBlocks
import IncrementalProofs.NandSteps
/-! The system with the chosen parameters meets Sys.Hyp at ε = 2^-k. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs

def parE (k lam l : ℕ) := k * 2 ^ lam + 4 * k ^ 2 * l
/-- Del = 2^parLg = least power of 2 ≥ 2Le -/
def parLg (k lam l : ℕ) := Nat.clog 2 (2 * 2 ^ lam * parE k lam l)
/-- a* = (parA+1) lam = least positive multiple of lam with 2^floor(a*/2) ≥ (e+1)^2 -/
noncomputable def parA (k lam l : ℕ) := sInf {A | (parE k lam l + 1) ^ 2 ≤ 2 ^ ((A+1) * lam / 2)}
def parD (k lam l : ℕ) := l * lam * Nat.log 2 (4*k) ^ 2

theorem parA_spec (k l : ℕ) {lam : ℕ} (h : 1 ≤ lam) :
    (parE k lam l + 1) ^ 2 ≤ 2 ^ ((parA k lam l + 1) * lam / 2) := by
  refine Nat.sInf_mem (s := {A | (parE k lam l + 1) ^ 2 ≤ 2 ^ ((A+1) * lam / 2)})
    ⟨2 * (parE k lam l + 1) ^ 2, le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  have := Nat.mul_le_mul_left (2 * (parE k lam l + 1) ^ 2 + 1) h
  omega

def numI (lam : ℕ) : Blk lam ≃ Fin (2 ^ lam) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv
theorem num_sum : ∀ {m : ℕ} (t : Fin m → Bool), num t = ∑ i, (if t i then 1 else 0) * 2 ^ (i : ℕ)
  | 0, _ => rfl
  | m+1, t => by
      rw [num, num_sum, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
      congr 1; exact Finset.sum_congr rfl fun i _ => by
        by_cases h : t i.succ = true <;> simp [h, pow_succ, mul_comm]
theorem numI_eq {lam : ℕ} (d : Blk lam) : (numI lam d : ℕ) = num d := by
  rw [num_sum, numI, Equiv.trans_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((finTwoEquiv.symm (d i) : Fin 2) : ℕ) * _ = _
  cases d i <;> rfl

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K] [CharP K 2] {n s : ℕ}

noncomputable def sysI (k lam l : ℕ) (g : ℕ → K) (C : Circ n s) : Sys K (Fin s → K) (Fin s → K) where
  lam := lam
  L := 2 ^ lam
  A := parA k lam l
  lgD := parLg k lam l
  e := parE k lam l
  e0 := k * 2 ^ lam
  δ := 4 * k ^ 2
  l := l
  dx := dxI (4*k)
  D := parD k lam l
  ε := (1/2) ^ k
  num := numI lam
  g := g
  F := C.FK
  qt := C.qt
  KC _ := (Fin (4*k) → K) × (Fin (4*k) → K)
  kfin _ := inferInstance
  kne _ := inferInstance
  kap := kapI g
  kapx := kapxI g
  kinvx := kinvxI g
  HC := Fin (4*k) → K
  hfin := inferInstance
  hne := inferInstance
  hh := hhI g _
  hx := hxI g _

/-- K of characteristic 2, g_1..g_m independent over GF(2), |K| ≥ 2^k (D+Del+2) -/
theorem sysI_hyp {k lam l : ℕ} (hk : 6 ≤ k) (hlam : 1 ≤ lam) {g : ℕ → K}
    (hg : LinearIndependent (ZMod 2) (fun i : Fin (l * lam) => g i))
    (hK : 2 ^ k * (parD k lam l + 2 ^ parLg k lam l + 2) ≤ Fintype.card K) (C : Circ n s) :
    (sysI k lam l g C).Hyp where
  hL := Nat.pow_le_pow_right (n := 2) (by norm_num) hlam
  hDel := Nat.le_pow_clog (by norm_num) _
  he := le_rfl
  hlg := by
    refine Nat.clog_le_of_le_pow (le_trans ?_ ((parA_spec k l hlam).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _))))
    have : 2 * 2 ^ lam ≤ parE k lam l := (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
    nlinarith
  hD := by
    show l * lam * (dxI (4*k) + 1) ≤ parD k lam l
    rw [dxI_eq (by omega)]; rfl
  hε' := by
    show ((parD k lam l + 2 ^ parLg k lam l + 2 : ℕ) : ℝ) / _ ≤ (1/2) ^ k
    rw [one_div_pow, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity), one_mul,
      mul_comm]
    exact_mod_cast hK
  hα := fun m hm => (ang_injective (li_le hg (by
    rw [bits_eq]; exact Nat.mul_le_mul_right _ hm))).comp (eB Bool lam m).injective
  q0 := C.qt_zero
  q1 := C.qt_one
  q2 := C.qt_quad
  shear1 := fun m hA hm E hE => first_shear_inst hk hg (Nat.mul_le_mul_right _ hm) hA (parA_spec k l hlam) E hE
  shear2 := fun hA E hE => second_shear_inst (by omega) hg (Nat.mul_le_mul_right _ hA) E hE

/-- such a field and basis exist for every M > 0 with 2^M ≥ max(2^m, N), N = 2^k (D+Del+2) -/
theorem field_exists {m M N : ℕ} (hM : M ≠ 0) (h1 : m ≤ M) (h2 : N ≤ 2 ^ M) [Fintype (GaloisField 2 M)] :
    ∃ g : ℕ → GaloisField 2 M, LinearIndependent (ZMod 2) (fun i : Fin m => g i) ∧
      N ≤ Fintype.card (GaloisField 2 M) := by
  have b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 M) (GaloisField.finrank 2 hM)
  refine ⟨fun i => if h : i < M then b ⟨i, h⟩ else 0, ?_, ?_⟩
  · have := b.linearIndependent.comp (Fin.castLE h1) (Fin.castLE_injective h1)
    convert this using 2 with i
    exact dif_pos (lt_of_lt_of_le i.2 h1)
  · rwa [← Nat.card_eq_fintype_card, GaloisField.card 2 M hM]

#print axioms sysI_hyp
#print axioms field_exists
#print axioms numI_eq
end IncrementalProofs
