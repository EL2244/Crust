import Faest.Proof.IdealInjCore
import Faest.Proof.MuPrpIdeal
import Faest.Proof.SufWalk2
/-! The theorem `IdealInj`. -/
namespace Faest.Ideal.Inj
open Prog hiding pure bind
open Ctx

theorem ivAdd_ivAdd (iv : BitVec 128) (t j t' j' : Nat) :
    ivAdd (ivAdd iv t j) t' j' = ivAdd iv (t + t') (j + j') := by
  have a (x : BitVec 32) (y : BitVec 64) (z : BitVec 32) :
      (x ++ y ++ z).extractLsb' 96 32 = x ∧ (x ++ y ++ z).extractLsb' 32 64 = y ∧ (x ++ y ++ z).extractLsb' 0 32 = z := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;> simp [← BitVec.getLsbD_eq_getElem] <;> grind
  simp only [ivAdd]
  rw [(a _ _ _).1, (a _ _ _).2.1, (a _ _ _).2.2, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]

theorem ivAdd_wrap (iv : BitVec 128) : ivAdd iv 0 (2 ^ 32) = iv := by
  simp only [ivAdd, show BitVec.ofNat 32 (2 ^ 32) = 0#32 from rfl, BitVec.add_zero]
  ext i hi
  simp [← BitVec.getLsbD_eq_getElem]
  grind

def counter (b : Nat) (hb : b ≤ 4) : Win 128 where
  win X := (List.range b).map (ivAdd X 0)
  bases x := (List.range b).map fun j => ivAdd x 0 (2 ^ 32 - j)
  b := b
  T := 2 ^ 118
  nodup X := List.pairwise_map.2 (List.nodup_range.imp_of_mem fun h h' hne e => hne
    (pi_ivAdd_inj X (by omega) (by simp at h; omega) (by omega) (by simp at h'; omega) e).2)
  len X := by simp
  blen x := by simp
  mem X x h := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    refine List.mem_map.2 ⟨j, hj, ?_⟩
    have := List.mem_range.1 hj
    rw [ivAdd_ivAdd, show j + (2 ^ 32 - j) = 2 ^ 32 by omega]
    exact ivAdd_wrap X
  T_pos := by omega
  lt := by omega

theorem val_of_prg {C : Ctx} {b hb} (E : C.Ciph) {m : Nat} (hm : m = 128 * b) (iv t k) :
    val (counter b hb) E k (ivAdd iv t 0) =
      (List.range b).map fun j => ((C.withE E).prg k iv t m).extractLsb' (128 * j) 128 := by
  simp only [val, counter, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', prg,
    suf_getLsbD_joinBlocks _ _ (by omega), show (128 * j + i) / 128 = j by omega, show (128 * j + i) % 128 = i by omega]
  simp [ivAdd_ivAdd, hi]

theorem inj_le {C : Ctx} {b hb} (hm : C.P.ncom = 128 * b)
    (B : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com))) {p : Nat} (hB : B.Calls p) :
    icm (fun E => (C.withE E).advInj (B.given E)) ≤ p * p / 2 * (b * pi0 (counter b hb)) +
      p / (2 ^ 118 : Nat) * (p / (2 ^ 118 : Nat) * (2 ^ 128 * pi0 (counter b hb))) +
      C.P.L * (2 ^ C.P.lam * pi0 (counter b hb)) := by
  have h1 := run_bound (W := counter b hb) (S := C.O) lazyRO hB []
  have h2 := lazy_eq (S := C.O) lazyRO B [] WF.nil fun r E =>
    wp (C.hash .H4 (C.zH4 r.1.1 r.1.2.1) 128) r.2 fun iv => ind (r.1.2.2.length ≤ C.P.L ∧ ∃ iy ∈ r.1.2.2, iy.1 < C.P.tau ∧
      ∃ k k' : C.Key, k ≠ k' ∧ (C.withE E).prg k iv.1 (iy.1 + C.P.L - 1) C.P.ncom = iy.2 ∧
        (C.withE E).prg k' iv.1 (iy.1 + C.P.L - 1) C.P.ncom = iy.2)
  rw [cexp_nil] at h2
  refine Rat.le_trans (Std.le_of_eq (Eq.trans (congrArg icm (funext fun E => ?_)) h2))
    (Rat.le_trans ?_ (Rat.add_le_add_right.2 h1))
  · unfold advInj
    rw [probROM_eq]
    simp only [bind_eq, pure_eq, wp_bind, wp_pure, decide_eq_true_eq]
    rfl
  · rw [← expect_const (B.simulate _ _) (_ * _), ← expect_add]
    refine expect_mono_on (all_withLazy _ B _ WF.nil) fun r hr => ?_
    simp only [wp]
    rw [cexp_expect]
    refine expect_le _ fun iv => ?_
    have N : (0 : Rat) ≤ 2 ^ C.P.lam * pi0 (counter b hb) := Rat.mul_nonneg (Rat.pow_nonneg (by decide)) pi0_nonneg
    by_cases hl : r.1.2.2.length ≤ C.P.L
    · refine Rat.le_trans (final_le hr.1 (r.1.2.2.map fun iy => (ivAdd iv.1 (iy.1 + C.P.L - 1) 0,
        (List.range b).map fun j => iy.2.extractLsb' (128 * j) 128)) ?_) (Rat.add_le_add_left.2 ?_)
      · rintro E ⟨-, iy, h, -, k, k', h0, h1, h2⟩
        exact ⟨_, List.mem_map_of_mem h, k, k', h0, by rw [val_of_prg E hm, h1], by rw [val_of_prg E hm, h2]⟩
      · rw [List.length_map]
        exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hl) N
    · refine cexp_le hr.1 fun E _ _ => ?_
      rw [ind_false fun h => hl h.1]
      exact Rat.add_nonneg (cexp_nonneg fun _ => ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg N)

theorem free_le {C : Ctx} {b hb} (hm : 2 * C.P.lam = 128 * b)
    (B : C.Adv C.O (List (Block × BitVec (2 * C.P.lam)))) {p : Nat} (hB : B.Calls p) :
    C.injFree B ≤ p * p / 2 * (b * pi0 (counter b hb)) +
      p / (2 ^ 118 : Nat) * (p / (2 ^ 118 : Nat) * (2 ^ 128 * pi0 (counter b hb))) +
      C.P.L * (2 ^ C.P.lam * pi0 (counter b hb)) := by
  have h1 := run_bound (W := counter b hb) (S := C.O) lazyRO hB []
  have h2 := lazy_eq (S := C.O) lazyRO B [] WF.nil fun r E => ind (r.1.length ≤ C.P.L ∧ ∃ xy ∈ r.1,
    ∃ k k' : C.Key, k ≠ k' ∧ (C.withE E).prg k xy.1 0 _ = xy.2 ∧ (C.withE E).prg k' xy.1 0 _ = xy.2)
  rw [cexp_nil] at h2
  unfold injFree
  refine Rat.le_trans (Std.le_of_eq (Eq.trans (congrArg icm (funext fun E => ?_)) h2))
    (Rat.le_trans ?_ (Rat.add_le_add_right.2 h1))
  · rw [probROM_eq]
    simp only [wp_bind, wp_pure, decide_eq_true_eq]
    rfl
  · rw [← expect_const (B.simulate _ _) (_ * _), ← expect_add]
    refine expect_mono_on (all_withLazy _ B _ WF.nil) fun r hr => ?_
    have N : (0 : Rat) ≤ 2 ^ C.P.lam * pi0 (counter b hb) := Rat.mul_nonneg (Rat.pow_nonneg (by decide)) pi0_nonneg
    by_cases hl : r.1.length ≤ C.P.L
    · refine Rat.le_trans (final_le hr.1 (r.1.map fun xy => (ivAdd xy.1 0 0,
        (List.range b).map fun j => xy.2.extractLsb' (128 * j) 128)) ?_) (Rat.add_le_add_left.2 ?_)
      · rintro E ⟨-, iy, h, k, k', h0, h1, h2⟩
        exact ⟨_, List.mem_map_of_mem h, k, k', h0, by rw [val_of_prg E hm, h1], by rw [val_of_prg E hm, h2]⟩
      · rw [List.length_map]
        exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hl) N
    · refine cexp_le hr.1 fun E _ _ => ?_
      rw [ind_false fun h => hl h.1]
      exact Rat.add_nonneg (cexp_nonneg fun _ => ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg N)

theorem numbers {π N b L p : Rat} (hp : 0 ≤ p * p) (hL : 0 ≤ L)
    (h1 : π * (b / 2 + 2 ^ 128 / (2 ^ 118 : Nat) / (2 ^ 118 : Nat)) ≤ 1.01 * (b / (2 * N * N))) (h2 : N * π ≤ 1.01 / N) :
    p * p / 2 * (b * π) + p / (2 ^ 118 : Nat) * (p / (2 ^ 118 : Nat) * (2 ^ 128 * π)) + L * (N * π) ≤
      1.01 * (b * p * p / (2 * N * N) + L / N) := by
  have a := Rat.mul_le_mul_of_nonneg_left h1 hp
  have b := Rat.mul_le_mul_of_nonneg_left h2 hL
  generalize ((2 ^ 118 : Nat) : Rat) = T at *
  generalize (2 : Rat) ^ 128 = M at *
  simp only [Rat.div_def] at *
  generalize (2 * N * N)⁻¹ = u at *
  grind

end Faest.Ideal.Inj

namespace Faest
open Ideal.Inj

theorem idealInj : IdealInj := by
  intro s T sk p
  have hb : Ctx.nblk (2 * s.params.lam) ≤ 4 := by clear T; cases s <;> decide
  have hm : 2 * s.params.lam = 128 * Ctx.nblk (2 * s.params.lam) := by clear hb T; cases s <;> decide
  have num := numbers (π := pi0 (counter _ hb)) (N := 2 ^ s.params.lam) (b := Ctx.nblk (2 * s.params.lam))
    (L := s.params.L) (p := p) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg
    (by simp only [pi0, counter]; clear hm hb T; cases s <;> decide +kernel)
    (by simp only [pi0, counter]; clear hm hb T; cases s <;> decide +kernel)
  refine ⟨fun B hB => Rat.le_trans (free_le (hb := hb) hm B hB) num, fun hem B hB =>
    Rat.le_trans (inj_le (hb := hb) ?_ B hB) num⟩
  show s.params.ncom = _
  rw [Params.ncom, ite_eq_left (show s.params.em = true from hem)]
  exact hm

end Faest
