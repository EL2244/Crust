import Faest.Proof.IdealGsEqual
import Faest.Proof.IdealGsEven
import Faest.Proof.IdealGsMany
/-! The theorem `IdealUnguessable`. -/
namespace Faest.Ideal.Gs
open Prog hiding pure bind

theorem union {α β : Type} [Enum β] (p : Prog Sig.empty α) {P : α → β → Prop} {ε : Rat}
    (h : ∀ b, p.expect (fun a => ind (P a b)) ≤ ε) : p.expect (fun a => ind (∃ b, P a b)) ≤ card β * ε := by
  refine Rat.le_trans (expect_mono p (g := fun a => lsum Enum.elems fun b => ind (P a b)) fun a =>
    Rat.le_trans (ind_mono fun ⟨b, hb⟩ => ⟨b, Enum.complete b, hb⟩) (ind_exists_le _ _)) ?_
  rw [expect_lsum]
  exact lsum_le_length_mul fun b _ => h b

theorem add2 {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind

def Fails (C : Ctx) (K : Nat) : Prop :=
  ((∃ α : BitVec 17, ∃ iv r r', Equal C iv (α.toNat + 1) r r') ∨ ∃ iv sd, Heavy C iv sd) ∨
    (∃ α : BitVec 17, ∃ iv r, Even C iv (α.toNat + 1) r) ∨ ∃ iv sd, Many C iv K sd

theorem outside {C : Ctx} {K : Nat} (h : ¬Fails C K) (a : BitVec 17) (iv c) :
    ((bits C.P.lam).bind fun r => .pure (C.corrOutside (a.toNat + 1) r iv == c)).prob ≤ K / 2 ^ C.P.lam := by
  have heavy (sd) : ¬Heavy C iv sd := fun x => h (.inl (.inr ⟨iv, sd, x⟩))
  rw [prob_eq, expect_bind, expect_bits]
  show avg (fun r => ind ((C.corrOutside (a.toNat + 1) r iv == c) = true)) ≤ _
  rw [avg_ind_countP, card_bitVec, Rat.natCast_pow]
  refine div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.natCast_le_natCast.2 ?_)
  by_cases h0 : ∃ r, C.corrOutside (a.toNat + 1) r iv = c
  case neg =>
    rw [List.countP_eq_zero.2 fun r _ hr => h0 ⟨r, by simpa using hr⟩]; exact Nat.zero_le _
  obtain ⟨r₀, h0⟩ := h0
  obtain ⟨sd, hsd⟩ : ∃ sd, (seedsOut C iv (a.toNat + 1) r₀).count sd % 2 ≠ 0 :=
    Classical.not_forall.1 fun x => h (.inr (.inl ⟨a, iv, r₀, heavy, x⟩))
  refine Nat.le_trans (List.countP_mono_left fun r _ hr => ?_)
    (Nat.le_of_not_lt fun x => h (.inr (.inr ⟨iv, sd, heavy sd, x⟩)))
  have e : (seedsOut C iv (a.toNat + 1) r).count sd % 2 = (seedsOut C iv (a.toNat + 1) r₀).count sd % 2 :=
    Classical.byContradiction fun x => h (.inl (.inl ⟨a, iv, r, r₀, (eq_of_beq hr).trans h0.symm, sd, x⟩))
  have m : sd ∈ seedsOut C iv (a.toNat + 1) r := List.count_pos_iff.1 (by omega)
  exact decide_eq_true ((List.filter_sublist.map _).subset m)

theorem unguessable {C : Ctx} {K : Nat} (hP : Ctx.ParamsOK C.P) (hL : 2 * C.P.L - 1 ≤ 2 ^ 17) (h : ¬Fails C K) :
    C.Unguessable (K / 2 ^ C.P.lam) ∧ ∀ α > 0, ∀ iv c,
      ((bits C.P.lam).bind fun r => .pure (C.corrOutside α r iv == c)).prob ≤ K / 2 ^ C.P.lam := by
  have first : C.Unguessable (K / 2 ^ C.P.lam) := fun iv c => by
    have := outside h (BitVec.allOnes 17) iv c
    simp only [Eq.corr_all hP (show 2 * C.P.L - 1 ≤ (BitVec.allOnes 17).toNat + 1 from hL)] at this
    exact this
  refine ⟨first, fun α hα iv c => ?_⟩
  by_cases hb : α ≤ 2 ^ 17
  · have := outside h (BitVec.ofNat 17 (α - 1)) iv c
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hα] at this
  · simp only [Eq.corr_all hP (show 2 * C.P.L - 1 ≤ α by omega)]
    exact first iv c

theorem numbers (s : ParamSet) :
    let N : Rat := (2 ^ 128 : Nat)
    let K : Rat := (2 ^ s.params.lam : Nat)
    let ε : Rat := N * (K * (1 / 2 ^ (2 * s.params.lam + 130)))
    let A : Rat := (2 ^ 17 : Nat)
    A * (N * (K * (K * (2 / 2 ^ s.params.ell)))) + ε + (A * (N * (K * (1 / 2 ^ (2 * s.params.lam + 147)))) + ε) ≤
      1 / 2 ^ s.params.lam ∧ 2 * s.params.L - 1 ≤ 2 ^ 17 ∧
    (most s : Rat) = if !s.params.em then (2 : Rat) ^ 20 - 1 else if s = .em128f then (2 : Rat) ^ 12 - 1 else (2 : Rat) ^ 14 - 1 := by
  dsimp only
  cases s <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Faest.Ideal.Gs

namespace Faest
open Prog Ideal Ideal.Gs

open Classical in
theorem idealUnguessable : IdealUnguessable := fun s T b => by
  refine ⟨fun E => decide (Fails ((faest s T b).withE E) (most s)), ?_, fun E hE => ?_⟩
  · have a := union _ fun α : BitVec 17 => union _ fun iv => union _ fun r => union _ fun r' =>
      equal_bound s T b iv (α.toNat + 1) r r'
    have c := union _ fun iv => union _ fun r => heavy_bound s T b iv r
    have d := union _ fun α : BitVec 17 => union _ fun iv => union _ fun r => even_bound s T b iv (Nat.succ_pos α.toNat) r
    have e := union _ fun iv => union _ fun r => many_bound s T b iv r
    simp only [card_bitVec] at a c d e
    refine Rat.le_trans ?_ (Rat.le_trans (add2 (add2 a c) (add2 d e)) (numbers s).1)
    rw [← expect_add, ← expect_add, ← expect_add]
    refine expect_mono _ fun E => ?_
    rw [ind_bool, decide_eq_true_eq]
    exact Rat.le_trans (ind_or_le _ _) (add2 (ind_or_le _ _) (ind_or_le _ _))
  · have := unguessable (C := (faest s T b).withE E) s.paramsOK (numbers s).2.1 (of_decide_eq_false hE)
    rw [(numbers s).2.2] at this
    exact this

end Faest
