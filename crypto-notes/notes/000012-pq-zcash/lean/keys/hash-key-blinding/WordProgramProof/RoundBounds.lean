import WordProgramProof.WordProgramInstance
/-! The numbers: every round of the instance errs at most 2^-(128 + x). -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open ReferenceVerifier GeneratorTree IP
attribute [local irreducible] instFintypeQ
variable {π : FamilyFormats.Par} {s : Sh} {P : Prog}
theorem Sh.w_le (h : 1 < s.w) : s.w ≤ 2 ^ s.LR := by rw [LR, if_neg (by omega)]; have := @Nat.lt_log2_self (s.w - 1); omega
attribute [local irreducible] Nat.descFactorial Nat.factorial in
theorem Sh.el (o : s.ok P = true) : (P.NP = 8 ∧ 1 < s.w ∧ s.w ≤ 5 ∧ 1 + 2 * s.LR ≤ s.m ∧ P.NW / 2 ≤ s.w * s.m ∧ 62 + 2 * s.LR ≤ s.NS ∧ s.K0 + s.r ≤ 128 ∧ s.r < 16 ∧ 0 < s.t ∧ s.t ≤ 56 ∧ s.d ≤ 16 ∧ s.t * 2 ^ s.d ≤ 2 ^ 16 ∧ s.gq ≤ 64 ∧ 3 ≤ s.hd ∧ 4 ≤ s.x ∧ s.x ≤ 12) ∧
    s.K0 + 3 * s.r + 1 ≤ s.As ∧ (s.w + 2) ^ (s.r + 1) * (s.t * 2 ^ s.d).descFactorial (s.K0 + 2 * s.r + 1) * (s.K0 + s.r).factorial * 2 ^ (128 + s.x) ≤
    (2 ^ 128) ^ (s.r + 1) * (s.As - (s.r + 1)).descFactorial (s.K0 + s.r) * (s.K0 + 2 * s.r + 1).factorial ∧ (s.As - 1) ^ s.t * 2 ^ (128 + s.x) ≤ (s.t * 2 ^ s.d) ^ s.t * 2 ^ s.gq :=
  (Bool.and_eq_true_iff.1 o).imp of_decide_eq_true of_decide_eq_true
theorem n8 : (cA π).n = 8 := rfl
theorem nS : (cS π).n = 10 * (π.J + 1) := rfl
attribute [local irreducible] cA cS Sh.ok Coin.rd Draw
theorem F0_ok (p : P.ok = true) (o : s.ok P = true) (x) : (F0 π s P x).OK (1 / 2 ^ (128 + s.x)) where
  e0 := by positivity
  ch g l := (cA π).one (by rw [n8]; omega) (by have := (Sh.el o).1; omega) (by positivity) (Coin.dd g _ (by simp))
  cta := (cA π).draw (g := 3 + s.x) (π := fun w (i : Fin 8) => w (if i.1 < 6 then i else 13 - i)) (fun i : Fin 8 => if i.1 < 6 then i else 13 - i) (Equiv.refl _) (fun _ => rfl) (by decide) (by rw [n8]; decide) (by have := (Sh.el o).1; omega) (by positivity) (Coin.dd 3 _ (by norm_num))
  fr y := by rw [← card_Q]; exact FiniteField.pow_card y
  ind d e b z := by
    have t : ∀ i < 64, Q.of (2 ^ 64) * Q.of (2 ^ i) = Q.of (2 ^ (64 + i)) := by decide +kernel
    have u : (1 + Q.of (2 ^ 64)) * tHi = Q.of (2 ^ 64) := by decide +kernel
    obtain ⟨y, k⟩ := bit_surj fun i => if i.1 < 64 then d i = 1 else e (i - 64) = 1
    replace k : ∀ i < 64, toK (y.bit i) = d i ∧ toK (y.bit (64 + i)) = e i := fun i l => by
      rw [show y.bit i = _ from congrFun k ⟨i, by omega⟩, show y.bit (64 + i) = _ from congrFun k ⟨64 + i, by omega⟩]
      obtain ⟨a | a, c | c⟩ := b i <;> simp [toK, a, c, l]
    have : y = 0 := by
      rw [← Q.apl_id y, KL.apl_eq, sum_range_add _ 64 64, sum_congr rfl fun i m => congrArg (_ * ·) (k i (mem_range.mp m)).1,
        sum_congr rfl fun i m => show Q.of (2 ^ (64 + i)) * toK (y.bit (64 + i)) = Q.of (2 ^ 64) * (Q.of (2 ^ i) * e i) by rw [(k i (mem_range.mp m)).2, ← t i (mem_range.mp m), mul_assoc], ← mul_sum]
      simp only [F0] at z
      linear_combination (1 + Q.of (2 ^ 64)) * z + (∑ l ∈ range 64, Q.of (2 ^ l) * d l - ∑ l ∈ range 64, Q.of (2 ^ l) * e l) * u
    subst this
    exact fun l m => have z : ∀ i, (toK ((0 : Q).bit i) : Q) = 0 := fun i => by rw [show (0 : Q).bit i = false from BitVec.getLsbD_zero]; rfl
      ⟨(k l m).1.symm.trans (z _), (k l m).2.symm.trans (z _)⟩
  P := p
  num := have o := Sh.el o; ⟨rfl, Sh.w_le o.1.2.1, o.1.2.2.2.1, o.1.2.2.2.2.1, o.1.2.2.2.2.2.1⟩
theorem C0_ok (J : π.J = 63) (o : s.ok P = true) (x) : (C0 π s x).OK (1 / 2 ^ (128 + s.x)) := by
  obtain ⟨⟨-, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, -⟩, b1, b2, b3⟩ := Sh.el o
  have y : 0 < s.t * 2 ^ s.d := Nat.mul_pos a2 (by positivity)
  refine ⟨by positivity, fun x y e => Fin.ext (om_inj cantorQ 16 (by omega) _ (x.2.trans_le a5) _ (y.2.trans_le a5) e), XP_mon, b1, Nat.succ_pos _, ?_, ((s.As - 1 : ℕ) / (s.t * 2 ^ s.d : ℕ)) ^ s.t, fun I hI => ?_,
    (cA π).draw (g := s.gq) (π := fun w (i : Fin 7) => w (1 + i)) (fun i : Fin 7 => 1 + i.1) (Equiv.refl _) (fun _ => rfl) (by decide) (by rw [n8]; decide) (by omega) (by positivity) ?_⟩
  · dsimp only [C0]
    rw [← funext (rd0 (cS π) fun w (j : Fin (s.r + 1)) => (w (2 * j), w (2 * j + 1)))]
    refine (cS π).draw (fun i : Fin (s.r + 1) × Fin 2 => 2 * i.1.1 + i.2.1) ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => piFinTwoEquiv fun _ => Q)) (fun _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ e => by simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢; omega) (fun i => by rw [nS]; omega) (by omega) (by positivity) ?_
    rw [card_Q]; refine CellTableRel.seed_le (Nat.two_pow_pos _) (Nat.choose_pos (by omega)) (Nat.le_of_mul_le_mul_right (c := (s.K0 + s.r).factorial * (s.K0 + 2 * s.r + 1).factorial) ?_ (by positivity))
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at b2
    exact (le_of_eq (by ring)).trans (b2.trans (le_of_eq (by ring)))
  · have := q_strata (show 1 < s.As by unfold Sh.K0 at b1; omega) (fun _ : Unit => s.t) (fun _ => 2 ^ s.d) (fun _ => rfl) y (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv.injective) I hI
    let E : (Fin s.t × Fin s.d → Bool) → Unit → Fin s.t → Fin (2 ^ s.d) := fun x _ j => ⟨Nat.ofBits fun i => x (j, i), Nat.ofBits_lt_two_pow _⟩
    have bi : Function.Bijective E := ⟨fun x y z => funext fun ⟨j, i⟩ => by simpa [E] using congrArg (fun v => (v () j).1.testBit i) z,
      fun v => ⟨fun x => (v () x.1).1.testBit x.2, funext fun _ => funext fun j => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v () j).2))⟩⟩
    rw [Fintype.sum_unique, ← pr_equiv (Equiv.ofBijective E bi), ← unif_bits (fun x => (Fin.ofNat 7 (x.1 / 8), ⟨16 * (x.1 % 8) + x.2, by omega⟩))] at this
    · exact (pr_mono fun w z _ j => z j).trans this
    · rintro ⟨j, i⟩ ⟨j', i'⟩ z
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at z ⊢; omega
  · rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (2 ^ s.gq : ℝ)]; exact_mod_cast b3
/-- soundness at the built tables -/
theorem wp_safe (J : π.J = 63) (p : P.ok = true) (o : s.ok P = true) (x u) : IOP.Safe (1 / 2 ^ (128 + s.x)) (fun T z => P.Holds ((F0 π s P x).wit ((C0 π s x).ex T z)) fun n => x (4 + n))
    (.coin 0 fun c => (C0 π s x).V (F0 π s P x).front ((C0 π s x).seed c)) [u] := Fr.sound (F0_ok p o x) (C0_ok J o x) ⟨rfl, rfl⟩ u
#print axioms wp_safe
end TowerProofs.SlotPrograms
