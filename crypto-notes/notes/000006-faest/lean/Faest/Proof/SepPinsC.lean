import Faest.Proof.SepPinsB
import Faest.Proof.SepHitKeys
import Faest.Components
/-! The range of the statements, the members of the class, and the numbers. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal

theorem brkRange : BrkRange := fun s T b => by
  refine ⟨fun P h a ha => h s T b _ _ _ a ?_ ?_, ⟨(constraintsExact s T b).2, fun pk k hk =>
    ((constraintsExact s T b).1 pk _).2 ⟨k, hk, rfl⟩, fun pk V w => ⟨?_, ((constraintsDegree s T b pk).2.2 V w)⟩⟩,
    fun x k => ?_, fun _ _ _ _ h => (nomatch h), fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  · change a ∈ [1, s.sepBits, 64, s.params.lam - 1] at ha
    revert a; clear h T; cases s <;> decide
  · change a ∈ [1, s.sepBits, 64, s.params.lam - 1] at ha
    show a < s.params.lam
    revert a; clear h T; cases s <;> decide
  · rw [consAt, List.length_map, (constraintsDegree s T b pk).1, (constraintsDegree s T b pk).1]
  · exact (BitVec.setWidth_setWidth_of_le _ s.paramsOK.ell_ge).trans (BitVec.setWidth_eq _)

theorem brkValues : BrkValues := fun s T b o e c a _ ha => by
  have hg := (good s T b).withF o e c
  change a < (Ctx.P { faest s T b with owf := o, ext := e, cons := c }).lam at ha
  generalize ({ faest s T b with owf := o, ext := e, cons := c } : Ctx) = C at hg ha
  have p (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  refine ⟨?_, ?_, fun t => ⟨?_, ?_⟩, fun _ _ _ _ _ _ _ _ => ?_⟩
  · have e1 := avg_none (fun x => C.weak a x = true) C.P.tau
    have e2 : avg (fun x : C.Key => ind (C.weak a x = true)) = 1 / 2 ^ a := avg_low (Nat.le_of_lt ha)
    have e3 : avg (fun x : Block => ind (C.aligned x = true)) = 1 / 2 ^ C.g := avg_low (g_le hg)
    have e4 (iv) (ks : Vector C.Key C.P.tau) : ind ((C.aligned iv && ks.toList.any (C.weak a)) = true) =
        ind (C.aligned iv = true) * (1 - ind (∀ x ∈ ks.toList, ¬C.weak a x = true)) := by
      rw [← ind_not, ← ind_and]; exact ind_congr (by simp [-Vector.any_toList])
    simp only [prob_eq, expect_bind, expect_bits, expect_pure, (isUnif_bits _).vec _ _, e4, avg_mul_left, Prp.avg_not, e1, e2,
      avg_mul_right, e3, p1]
    simp only [Rat.div_def]; grind
  · have e : (2 : Rat) ^ C.P.lam = 2 ^ a * 2 ^ (C.P.lam - a) := by rw [← Swap.pow_add']; congr 1; omega
    have h1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (p (C.P.lam - a)))
    rw [prpBrk, Nat.min_eq_right (by omega), e]
    simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, Rat.div_def, Rat.inv_mul_rev]
    grind
  · refine div_le_div_right' (Rat.le_of_lt (p _)) ?_
    have : ((min t (2 ^ (C.P.lam - a)) : Nat) : Rat) ≤ t := Rat.natCast_le_natCast.2 (Nat.min_le_left _ _)
    grind
  · rw [epsBrk, Rat.div_mul_cancel (Rat.ne_of_gt (p _))]; grind
  · have : C.epsBrk a 0 = 0 := by simp [epsBrk, Rat.div_def]
    simp only [others, this, Rat.mul_zero, Rat.add_zero, Nat.mul_zero]

namespace Terms
variable {C : Ctx} {X S : Sig} {α : Type}

def pad (n : Nat) (v : α) : C.RAdv X S α :=
  (again (S := (S.plus X).cipher C.P.lam 128) (.inr ⟨true, 0, 0⟩) n).bind fun _ => .pure v

theorem pad_uses (n t) (v : α) : (pad (C := C) (X := X) (S := S) n v).Uses t ↔ n ≤ t :=
  (Pins.atMost_pad _ (0 : Block) _ n t v).trans ⟨fun h => h rfl, fun h _ => h⟩

def inImage (C : Ctx) (pk : PK C.P) : Bool := (allBits _).any (C.validKey pk)

noncomputable def red (C : Ctx) (n : Nat) : C.Reduction where
  prp _ := [guess, pad n false]
  ow _ := [fun pk => .pure (C.findKey pk), fun _ => pad n 0]
  prg _ := [fun pk => .pure (inImage C pk), fun _ => pad n false]
  inj _ := [pad n (0, 0, [])]
  Y := bits _

theorem ow_one (D : C.Law X) : D.ow (fun pk => .pure (C.findKey pk)) = 1 := by
  have : C.advOW (fun pk => .pure (C.findKey pk)) = 1 := by
    simp only [advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure]
    rw [← expect_const (C.keyGen (S := Sig.empty)) 1]
    refine expect_congr_on keyGen_valid fun kp h => ind_true ?_
    have hex : ∃ k, C.validKey kp.2 k = true := ⟨_, h⟩
    unfold findKey; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  exact (mean_const D fun _ => C.advOW fun pk => .pure (C.findKey pk)).trans (this ▸ expect_const _ _)

theorem image_le (h2 : 2 ≤ C.P.lam) (hn : C.P.lam ≤ C.P.ny) :
    C.prgProb (bits _) false (fun pk => .pure (inImage C pk)) ≤ 3 / 4 := by
  simp only [prgProb, Bool.false_eq_true, ite_false, prob_eq, expect_bind, expect_bits, expect_pure]
  refine avg_le fun x => ?_
  have hp : 2 ^ C.P.lam = 4 * 2 ^ (C.P.lam - 2) := by
    rw [show C.P.lam = 2 + (C.P.lam - 2) by omega, Nat.pow_add]; simp
  refine Rat.le_trans (avg_ind_le_length ((List.range (3 * 2 ^ (C.P.lam - 2))).map fun j =>
    C.owf x (.ofNat _ (4 * (j / 3) + j % 3))) fun y hy => ?_) ?_
  · obtain ⟨k, -, hk⟩ := List.any_eq_true.1 hy
    simp only [validKey, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', BitVec.getLsbD] at hk
    have h3 : k.toNat % 4 < 3 := by
      have := hk.1
      rw [Nat.testBit_zero, Nat.testBit_succ, Nat.testBit_zero] at this
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
      omega
    have := k.isLt
    refine List.mem_map.2 ⟨3 * (k.toNat / 4) + k.toNat % 4, List.mem_range.2 (by omega), ?_⟩
    rw [show 4 * ((3 * (k.toNat / 4) + k.toNat % 4) / 3) + (3 * (k.toNat / 4) + k.toNat % 4) % 3 = k.toNat by omega,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hk.2
  · rw [List.length_map, List.length_range, card_bitVec]
    have h4 : 4 * 2 ^ (C.P.lam - 2) ≤ 2 ^ C.P.ny := hp ▸ Nat.pow_le_pow_right (by decide) hn
    have h5 : ((3 * 2 ^ (C.P.lam - 2) : Nat) : Rat) ≤ 3 / 4 * (2 ^ C.P.ny : Nat) := by
      have := Rat.natCast_le_natCast.2 h4
      simp only [Rat.natCast_mul, Rat.natCast_ofNat] at this ⊢; grind
    have h6 : (0 : Rat) < (2 ^ C.P.ny : Nat) := Rat.natCast_pos.2 (Nat.two_pow_pos _)
    refine Rat.le_trans (div_le_div_right' (Rat.le_of_lt h6) h5) ?_
    rw [Rat.mul_div_cancel (Rat.ne_of_gt h6)]; exact Rat.le_refl

theorem prg_ge (h2 : 2 ≤ C.P.lam) (hn : C.P.lam ≤ C.P.ny) (D : C.Law X) :
    1 / 4 ≤ D.prg (bits _) 0 fun pk => .pure (inImage C pk) := by
  have e (r) : D.mean (fun E x => C.prgProb (bits _) r fun pk =>
      Prog.inWorld (.pure (inImage C pk) : C.RAdv X Sig.empty Bool) E x) = C.prgProb (bits _) r fun pk => .pure (inImage C pk) :=
    (mean_const D fun _ => C.prgProb (bits _) r fun pk => .pure (inImage C pk)).trans (expect_const _ _)
  have h1 : C.prgProb (bits _) true (fun pk => .pure (inImage C pk)) = 1 := by
    rw [prgProb, ite_eq_left rfl, prob_eq, expect_bind, ← expect_const (C.keyGen (S := Sig.empty)) 1]
    exact expect_congr_on keyGen_valid fun kp h => ind_true (List.any_eq_true.2 ⟨kp.1, mem_allBits _, h⟩)
  have := image_le h2 hn
  simp only [Law.prg, e, h1]; grind

theorem prp_ge (D : C.Law X) : 1 ≤ 2 ^ (C.P.lam + 1) * D.prp 0 guess := by
  have p : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have h3 : D.prpReal guess - D.prpIdeal guess ≤ D.prp 0 guess := by unfold Law.prp; grind
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (guess_gain D) h3) (c := 2 ^ C.P.lam * 2) (by grind)
  have h5 : (2 : Rat) ^ C.P.lam * 2 * (1 / 2 ^ C.P.lam * (1 - 1 / 2 ^ 128)) = 2 * (1 - 1 / 2 ^ 128) := by
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
    simp only [Rat.div_def, Rat.one_mul]; grind
  rw [Rat.pow_succ]
  exact Rat.le_trans (by decide +kernel) (h5 ▸ h4)

end Terms
open Terms

theorem termsInClass : TermsInClass := fun s T b t c hc _ => by
  have h2 : 2 ≤ (faest s T b).P.lam := show 2 ≤ s.params.lam by cases s <;> decide
  have hn : (faest s T b).P.lam ≤ (faest s T b).P.ny := show s.params.lam ≤ s.params.ny by cases s <;> decide
  generalize faest s T b = C at *
  have hT : c.T = t + 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  have u {X S α} (v : α) : (pad (C := C) (X := X) (S := S) (t + 1) v).Uses (t + 1) := (pad_uses ..).2 (Nat.le_refl _)
  have u' {X S α} (v : α) : ¬(pad (C := C) (X := X) (S := S) (t + 1) v).Uses t := fun h => by
    have := (pad_uses ..).1 h; omega
  refine ⟨red C (t + 1), fun det Q qs t' X D A _ => ⟨?_, ?_, ?_, ?_, fun m m₀ m₁ m₃ _ _ _ _ h h₀ h₁ _ => ?_⟩,
    fun X A pk => ⟨⟨_, .tail _ (.head _), u' _⟩, ⟨_, .tail _ (.head _), u' _⟩, ⟨_, .tail _ (.head _), u' _⟩, _, .head _, u' _⟩⟩
  · simp only [red, hT, List.forall_mem_cons]
    exact ⟨fun _ => ⟨Nat.le_add_left .., fun _ => trivial⟩, u _, nofun⟩
  · simp only [red, hT, List.forall_mem_cons]; exact ⟨fun _ => trivial, fun _ => u _, nofun⟩
  · simp only [red, hT, List.forall_mem_cons]; exact ⟨fun _ => trivial, fun _ => u _, nofun⟩
  · simp only [red, hT, List.forall_mem_cons]; exact ⟨u _, nofun⟩
  · refine Rat.le_trans (euf_le_one D det A) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp only [Rat.zero_mul, ite_self, Rat.add_zero, Rat.zero_add]
    · exact Rat.le_trans (prp_ge D) (Rat.mul_le_mul_of_nonneg_left (h _ (.head _)) (Rat.pow_nonneg (by decide)))
    · have := h₀ _ (.head _)
      rw [ow_one] at this; grind
    · have := Rat.le_trans (prg_ge h2 hn D) (h₁ _ (.head _)); grind

end Faest.Sep
