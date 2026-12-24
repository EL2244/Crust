import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import BlakeMatrices.FieldsComputable
open Polynomial
namespace TowerField
section gen
variable {R : Type*} [CommRing R] (x : R)
def io (a : K) : R := ∑ i ∈ Finset.range 64, if a.getLsbD i then x ^ i else 0
variable (h2 : (2 : R) = 0) (hx : x ^ 64 = x ^ 4 + x ^ 3 + x + 1)
theorem io_zero : io x 0#64 = 0 := by simp [io]
theorem io_one : io x 1#64 = 1 := by simp [io, Finset.sum_range_succ]
theorem io_two : io x 2#64 = x := by simp [io, Finset.sum_range_succ]
theorem io_1b : io x 0x1b#64 = x ^ 4 + x ^ 3 + x + 1 := by simp [io, Finset.sum_range_succ]; ring
include h2 in
theorem io_xor (a b : K) : io x (a ^^^ b) = io x a + io x b := by
  unfold io; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
  linear_combination (-(x ^ i)) * h2
include h2 hx in
theorem io_xt (a : K) : io x (xt a) = x * io x a := by
  unfold xt; rw [io_xor x h2]
  have e : io x (a <<< 1) = x * ∑ i ∈ Finset.range 63, if a.getLsbD i then x ^ i else 0 := by
    unfold io; rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [BitVec.getLsbD_shiftLeft]
    rw [if_neg (by simp), add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i + 1 < 64 := by have := Finset.mem_range.1 hi; omega
    simp only [this, show ¬ i + 1 < 1 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel]
    split <;> ring
  rw [e]; conv_rhs => unfold io; rw [Finset.sum_range_succ]
  rw [mul_add]; congr 1
  split
  · rw [io_1b, ← hx]; ring
  · rw [io_zero]; ring
include h2 hx in
theorem io_go (b : K) (n) : ∀ a i, io x (go b n a i) = io x a * ∑ j ∈ Finset.range n, if b.getLsbD (i + j) then x ^ j else 0 := by
  induction n with
  | zero => intro a i; simp [go, io_zero]
  | succ n ih =>
    intro a i
    rw [go, io_xor x h2, ih, io_xt x h2 hx, Finset.sum_range_succ', mul_add, add_comm, mul_comm x, mul_assoc, Finset.mul_sum]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i + 1 + j = i + (j + 1) by omega]; split <;> ring
    · rw [Nat.add_zero]; split <;> simp [io_zero]
include h2 hx in
theorem io_mul (a b : K) : io x (kmul a b) = io x a * io x b := by
  unfold kmul; rw [io_go x h2 hx]; simp [io]
include h2 hx in
theorem io_ksq (n) : ∀ a, io x (ksq n a) = io x a ^ 2 ^ n := by
  induction n with
  | zero => intro a; simp [ksq]
  | succ n ih => intro a; rw [ksq, ih, io_mul x h2 hx, ← sq, ← pow_mul, pow_succ']
end gen
theorem cert64 : ksq 64 2#64 = 2#64 := by decide +kernel
theorem cert32 : ksq 32 2#64 ^^^ 2#64 ≠ 0#64 ∧ kmul (ksq 32 2#64 ^^^ 2#64) 0x53cad161bf5a89c7#64 = 1#64 := by decide +kernel

noncomputable def fK : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1
theorem fK_deg : fK.natDegree = 64 := by unfold fK; compute_degree!
theorem fK_monic : fK.Monic := by unfold fK; monicity!
theorem two_adj (g : (ZMod 2)[X]) : (2 : AdjoinRoot g) = 0 := by
  have : (2 : AdjoinRoot g) = AdjoinRoot.of g 2 := by rw [map_ofNat]
  rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]
theorem root_adj (g : (ZMod 2)[X]) (h : g ∣ fK) : let x := AdjoinRoot.root g; x ^ 64 = x ^ 4 + x ^ 3 + x + 1 := by
  intro x
  have := AdjoinRoot.mk_eq_zero.2 h
  simp only [fK, map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
  linear_combination this - (x ^ 4 + x ^ 3 + x + 1) * two_adj g
theorem frob64 (g : (ZMod 2)[X]) (h : g ∣ fK) : AdjoinRoot.root g ^ 2 ^ 64 = AdjoinRoot.root g := by
  have := io_ksq _ (two_adj g) (root_adj g h) 64 2#64
  rw [cert64, io_two] at this; exact this.symm
theorem fK_irr : Irreducible fK := by
  obtain ⟨g, gi, gd⟩ := exists_irreducible_of_natDegree_pos (f := fK) (by rw [fK_deg]; norm_num)
  have card : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have d64 : g.natDegree ∣ 64 := by
    apply gi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rw [card, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, frob64 g gd, sub_self]
  have n32 : ¬ g.natDegree ∣ 32 := by
    rw [gi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, card, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
    intro h
    haveI : Fact (Irreducible g) := ⟨gi⟩
    have := congrArg (io (AdjoinRoot.root g)) cert32.2
    rw [io_mul _ (two_adj g) (root_adj g gd), io_xor _ (two_adj g), io_ksq _ (two_adj g) (root_adj g gd), io_two, io_one, sub_eq_zero.1 h, ← two_mul, two_adj, zero_mul, zero_mul] at this
    exact zero_ne_one this
  have e : g.natDegree = 64 := by
    have : ∀ d ∈ Finset.range 65, d ∣ 64 → ¬ d ∣ 32 → d = 64 := by decide
    exact this _ (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) d64))) d64 n32
  exact (associated_of_dvd_of_natDegree_le gd fK_monic.ne_zero (by rw [e, fK_deg])).irreducible gi
instance : Fact (Irreducible fK) := ⟨fK_irr⟩
/-- the field K -/
abbrev KK := AdjoinRoot fK
noncomputable def iK (a : K) : KK := io (AdjoinRoot.root fK) a
theorem k2 : (2 : KK) = 0 := two_adj _
theorem iK_xor (a b) : iK (a ^^^ b) = iK a + iK b := io_xor _ k2 a b
theorem iK_mul (a b) : iK (kmul a b) = iK a * iK b := io_mul _ k2 (root_adj fK dvd_rfl) a b
theorem iK_zero : iK 0#64 = 0 := io_zero _
theorem iK_one : iK 1#64 = 1 := io_one _
theorem iK_eq_zero (a) : iK a = 0 ↔ a = 0#64 := by
  refine ⟨fun h => ?_, fun h => h ▸ iK_zero⟩
  have c : ∀ i, (io (X : (ZMod 2)[X]) a).coeff i = if a.getLsbD i then 1 else 0 := by
    intro i; unfold io; rw [finset_sum_coeff, Finset.sum_eq_single i]
    · split <;> simp
    · intro j _ hj; split <;> simp [coeff_X_pow, hj.symm]
    · intro hi; rw [BitVec.getLsbD_of_ge _ _ (by simpa using hi)]; simp
  have m : AdjoinRoot.mk fK (io X a) = iK a := by
    unfold iK io; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split <;> simp
  have d : (io (X : (ZMod 2)[X]) a).natDegree < fK.natDegree := by
    rw [fK_deg]; apply Nat.lt_succ_of_le; rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi; rw [c, BitVec.getLsbD_of_ge _ _ (by omega)]; simp
  have z : io (X : (ZMod 2)[X]) a = 0 := by
    by_contra n; exact AdjoinRoot.mk_ne_zero_of_natDegree_lt fK_monic n d (m.trans h)
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have := c i; rw [z] at this
  cases hb : a.getLsbD i
  · simp
  · simp [hb] at this
theorem iK_inj : Function.Injective iK := by
  intro a b h; rw [← BitVec.xor_eq_zero_iff, ← iK_eq_zero, iK_xor, h, ← two_mul, k2, zero_mul]
instance : CharP KK 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero k2
theorem K_frob (a : KK) : a ^ 2 ^ 64 = a := by
  have : iterateFrobenius KK 2 64 = RingHom.id KK := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · rw [iterateFrobenius_def]; exact frob64 fK dvd_rfl
  rw [← iterateFrobenius_def, this]; rfl
noncomputable def fF : KK[X] := X ^ 3 + X + 1
theorem fF_deg : fF.natDegree = 3 := by unfold fF; compute_degree!
theorem fF_monic : fF.Monic := by unfold fF; monicity!
theorem fF_irr : Irreducible fF := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [fF_deg]; decide)
  intro y h
  have h : y ^ 3 + y + 1 = 0 := by simpa [fF] using h
  have h7 : y ^ 7 = 1 := by linear_combination (y ^ 4 + y ^ 2 + y + 1) * h - (y^5 + y^4 + y^3 + y^2 + y + 1) * k2
  have f := K_frob y
  rw [show 2 ^ 64 = 7 * 2635249153387078802 + 2 by norm_num, pow_add, pow_mul, h7, one_pow, one_mul] at f
  have : (1 : KK) = 0 := by linear_combination h - (y + 1) * f - y * k2
  exact one_ne_zero this
instance : Fact (Irreducible fF) := ⟨fF_irr⟩
/-- the field F -/
abbrev FF := AdjoinRoot fF
noncomputable def yF : FF := AdjoinRoot.root fF
noncomputable def oF : KK →+* FF := AdjoinRoot.of fF
noncomputable def iF (a : T) : FF := oF (iK a.c0) + oF (iK a.c1) * yF + oF (iK a.c2) * yF ^ 2
theorem f2 : (2 : FF) = 0 := by rw [← map_ofNat oF 2, k2, map_zero]
theorem yF3 : yF ^ 3 + yF + 1 = 0 := by
  have := AdjoinRoot.mk_self (f := fF)
  conv at this => lhs; arg 2; unfold fF
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
  exact this
theorem iF_add (a b) : iF (fadd a b) = iF a + iF b := by simp only [iF, fadd, iK_xor, map_add]; ring
theorem iF_mul (a b) : iF (fmul a b) = iF a * iF b := by
  simp only [iF, fmul, iK_xor, iK_mul, map_add, map_mul]
  generalize oF (iK a.c0) = a0; generalize oF (iK a.c1) = a1; generalize oF (iK a.c2) = a2
  generalize oF (iK b.c0) = b0; generalize oF (iK b.c1) = b1; generalize oF (iK b.c2) = b2
  linear_combination (a1*b2 + a2*b1 + a2*b2*yF) * yF3 - ((a1*b2 + a2*b1) * yF^3 + a2*b2*yF^4) * f2
theorem iF_zero : iF T.zero = 0 := by simp [iF, T.zero, iK_zero]
theorem iF_eq_zero (a) : iF a = 0 ↔ a = T.zero := by
  refine ⟨fun h => ?_, fun h => h ▸ iF_zero⟩
  let p : KK[X] := C (iK a.c0) + C (iK a.c1) * X + C (iK a.c2) * X ^ 2
  have m : AdjoinRoot.mk fF p = iF a := by simp [p, iF, oF, yF]
  have d : p.natDegree < fF.natDegree := by
    rw [fF_deg]; apply Nat.lt_succ_of_le; simp only [p]; compute_degree
  have z : p = 0 := by
    by_contra n; exact AdjoinRoot.mk_ne_zero_of_natDegree_lt fF_monic n d (m.trans h)
  have c0 := congrArg (coeff · 0) z
  have c1 := congrArg (coeff · 1) z
  have c2 := congrArg (coeff · 2) z
  simp [p, coeff_X, coeff_C, iK_eq_zero] at c0 c1 c2
  exact T.ext c0 c1 c2
theorem iF_inj : Function.Injective iF := by
  intro a b h
  have : fadd a b = T.zero := by rw [← iF_eq_zero, iF_add, h, ← two_mul, f2, zero_mul]
  simp only [fadd, T.zero, T.mk.injEq, BitVec.xor_eq_zero_iff] at this
  exact T.ext this.1 this.2.1 this.2.2
theorem kmul_comm (a b) : kmul a b = kmul b a := iK_inj (by rw [iK_mul, iK_mul, mul_comm])
theorem kmul_assoc (a b c) : kmul (kmul a b) c = kmul a (kmul b c) := iK_inj (by simp only [iK_mul, mul_assoc])
@[simp] theorem kmul_zero (a) : kmul a 0#64 = 0#64 := iK_inj (by rw [iK_mul, iK_zero, mul_zero])
@[simp] theorem zero_kmul (a) : kmul 0#64 a = 0#64 := iK_inj (by rw [iK_mul, iK_zero, zero_mul])
@[simp] theorem kmul_one (a) : kmul a 1#64 = a := iK_inj (by rw [iK_mul, iK_one, mul_one])
@[simp] theorem one_kmul (a) : kmul 1#64 a = a := iK_inj (by rw [iK_mul, iK_one, one_mul])
theorem kmul_xor (a b c) : kmul a (b ^^^ c) = kmul a b ^^^ kmul a c := iK_inj (by simp only [iK_mul, iK_xor, mul_add])
theorem kmul_eq_zero (a b) : kmul a b = 0#64 ↔ a = 0#64 ∨ b = 0#64 := by rw [← iK_eq_zero, iK_mul, mul_eq_zero, iK_eq_zero, iK_eq_zero]
theorem kmul_idem (a) : kmul a a = a ↔ a = 0#64 ∨ a = 1#64 := by
  rw [← BitVec.xor_eq_zero_iff (x := a) (y := 1#64), ← kmul_eq_zero, kmul_xor, kmul_one, BitVec.xor_eq_zero_iff]
theorem fmul_eq_zero (a b) : fmul a b = T.zero ↔ a = T.zero ∨ b = T.zero := by rw [← iF_eq_zero, iF_mul, mul_eq_zero, iF_eq_zero, iF_eq_zero]
end TowerField
#print axioms TowerField.fmul_eq_zero
#print axioms TowerField.iF_inj
