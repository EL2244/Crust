import ExactSeeds.Prep.Statement.KeyProgram
import ExactSeeds.Proof.LinesBits
/-! # The public tests and the test of ties in key generation can pass and can fail -/
noncomputable section
namespace ExactSeeds.Prep.Key.Tests
open Classical Finset Function KeyBatch Lines Key.Design
open Common (Fq q)
open Prep.Design (bits)
open ExactSeeds.Proof (num_congr num_bit)
open scoped BigOperators

variable {D : Design}

/-! ## The public tests -/

/-- With fewer than 2,816 lines modulo `p`, the test after the first stage of folds refuses all public values. -/
theorem few_refused (h : D.g * 5 < 2816) (y : D.Order) (e) : ¬ (program y).test D.times.high e := fun t =>
  absurd ((t.2 rfl).2.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))) h.not_ge
/-- With enough cubes and lines, some replies pass the test after each round, on the public values through this round. -/
theorem enough_passed (hT : D.times.Ok) (hc : 10 * D.g ≤ D.c) (hg : 2816 ≤ D.g * 5) (y : D.Order) :
    ∃ e, ∀ ρ, (program y).test ρ ((program y).pub ((program y).before (ρ + 1) e)) := by
  let e : D.setting.Replies := fun
    | .cube _ => D.toQ 1 | .opens _ => (1 : Bit)
    | .enter _ | .node _ | .square _ | .diff _ | .seed .. | .image _ => 0
  let o (ρ : ℕ) := D.decode ((program y).pub ((program y).before (ρ + 1) e))
  have cube {ρ} (h : 2 ≤ ρ) (l) : (o ρ).cube l = 1 :=
    (congrArg D.toQ.symm (if_pos (Nat.lt_succ_of_le h))).trans (D.toQ.symm_apply_apply 1)
  have top (i) : (o D.times.high).top i ≠ none := by
    have : (bits 4 fun k => (program y).pub ((program y).before (D.times.high + 1) e) (.opens (i, .inl k))) ≠ 0 :=
      (congrArg (bits 4) (funext fun k => if_pos (Nat.lt_succ_self _))).trans_ne
        (by decide : bits 4 (fun _ : Fin 4 => (1 : Bit)) ≠ 0)
    simp only [o, decode]
    rw [if_neg this]
    exact Option.some_ne_none _
  have late : 2 ≤ D.times.high := (hT.2.1.trans (hT.2.2.1.trans (hT.1 .wide).2.2)).le
  refine ⟨e, fun ρ => ⟨fun h l => ?_, fun h => h ▸ ⟨hc.trans_eq ?_, hg.trans_eq ?_⟩⟩⟩
  · rw [cube h.ge, root, one_pow, one_pow]
  · rw [filter_true_of_mem fun l _ => (cube late l).trans_ne (by decide), card_univ, Fintype.card_fin]
  · rw [filter_true_of_mem fun i _ => top i, card_univ, Fintype.card_fin]

/-! ## The test of ties -/

theorem two_pow_ne (F : Family) (i : ℕ) : (2 : D.base.Res (D.mod F)) ^ i ≠ 0 := fun h => by
  cases F
  · have e := congrArg D.toQ.symm h
    rw [map_pow, map_ofNat, map_zero] at e
    have : Fact (1 < q) := ⟨by decide⟩
    exact ((IsUnit.of_mul_eq_one (4190209 : Fq) (by decide)).pow i).ne_zero e
  · have e := congrArg D.toP.symm h
    rw [map_pow, map_ofNat, map_zero] at e
    exact ((IsUnit.of_mul_eq_one (511 : Fp) (by decide)).pow i).ne_zero e
theorem val_lt (F : Family) (a : D.base.Res (D.mod F)) : a.val < 2 ^ width F := by
  refine (ZMod.val_lt a).trans_le ?_
  cases F
  · exact ((ZMod.card _).symm.trans ((Fintype.card_congr D.toQ.toEquiv).symm.trans (ZMod.card _))).trans_le (by decide)
  · exact ((ZMod.card _).symm.trans ((Fintype.card_congr D.toP.toEquiv).symm.trans (ZMod.card _))).trans_le (by decide)
theorem width_le (F : Family) : width F ≤ 23 := by cases F <;> decide
/-- Numbers that differ in one bit differ by a power of two. -/
theorem bits_flip {w : ℕ} {a b : Fin 23 → Bit} {i : Fin 23} (hi : i.val < w) (ne : a i ≠ b i) (eq : ∀ k, k ≠ i → a k = b k) :
    bits w a = bits w b + 2 ^ i.val ∨ bits w b = bits w a + 2 ^ i.val := by
  have rest : ∑ k ∈ (range w).erase i, (if h : k < 23 then a ⟨k, h⟩ else 0).val * 2 ^ k =
      ∑ k ∈ (range w).erase i, (if h : k < 23 then b ⟨k, h⟩ else 0).val * 2 ^ k := sum_congr rfl fun k hk => by
    split_ifs with h
    exacts [by rw [eq _ fun e => (mem_erase.1 hk).1 (congrArg Fin.val e)], rfl]
  simp only [bits, num]
  rw [← add_sum_erase _ _ (mem_range.2 hi), ← add_sum_erase _ _ (mem_range.2 hi), rest, dif_pos i.2, dif_pos i.2]
  rcases (by decide : ∀ u v : Bit, u ≠ v → (u.val = 1 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 1)) _ _ ne with h | h
  · exact .inl (by rw [h.1, h.2]; omega)
  · exact .inr (by rw [h.1, h.2]; omega)
variable (π : D.Picker) {P : D.setting.Program} (t : D.setting.Sets → Option D.setting.Stream) (r : ℕ) (o : Early D.c D.g)
/-- **True bits pass.** For all known streams, rounds and openings, some replies meet the test of ties. -/
theorem true_bits : ∃ e, π.link.Ties P t e r o := by
  rcases hy : π.get P with _ | y
  · exact ⟨0, fun y h => by simp [hy] at h⟩
  let v (x : Col D.n D.ι) := sign x.1 * part t (y.dealer x.2.2) (·.1.1 x) + shift o.diff x
  let e : D.setting.Replies := fun
    | .enter x => bit (v x.1).val x.2 - part t (y.dealer x.1.2.2) (·.2 (.enter x))
    | .cube _ | .opens _ | .node _ | .square _ | .diff _ | .seed .. | .image _ => 0
  refine ⟨e, fun y' h x _ _ _ => ?_⟩
  cases Option.some.inj (hy.symm.trans h)
  have : bits (width x.1) (fun i : Fin 23 => e (.enter (x, i)) + part t (y.dealer x.2.2) (·.2 (.enter (x, i)))) = (v x).val := by
    rw [← Nat.mod_eq_of_lt (val_lt x.1 (v x)), ← num_bit]
    exact num_congr fun i hi => (dif_pos (hi.trans_le (width_le _))).trans (sub_add_cancel ..)
  rw [slip, this, ZMod.natCast_zmod_val]
  exact sub_self _
variable {t r o} in
/-- **A false bit fails.** Take a column in use with a dealer in `C⁺`, after the round of its inputs. If replies meet the test of
ties, all replies that differ from them in exactly one entered bit of this column fail it. -/
theorem false_bit {y : D.Order} (hy : π.get P = some y) {x : Col D.n D.ι} (late : D.times.enter x.1 ≤ r) (used : D.Used x)
    (plus : y.dealer x.2.2 ∈ D.base.plus.1) {i : Fin 23} (hi : i.val < width x.1) {e e' : D.setting.Replies}
    (ne : e' (.enter (x, i)) ≠ e (.enter (x, i))) (eq : ∀ k, k ≠ i → e' (.enter (x, k)) = e (.enter (x, k)))
    (h : π.link.Ties P t e r o) : ¬ π.link.Ties P t e' r o := fun h' => by
  have a := (h y hy x late used plus).trans (h' y hy x late used plus).symm
  rw [slip, slip, sub_left_inj] at a
  rcases bits_flip (a := fun k => e' (.enter (x, k)) + part t (y.dealer x.2.2) (·.2 (.enter (x, k))))
    (b := fun k => e (.enter (x, k)) + part t (y.dealer x.2.2) (·.2 (.enter (x, k)))) hi (fun z => ne (add_right_cancel z))
    (fun k hk => by rw [eq k hk]) with b | b <;> rw [b] at a <;> push_cast at a
  exacts [two_pow_ne x.1 i (left_eq_add.1 a), two_pow_ne x.1 i (left_eq_add.1 a.symm)]
end ExactSeeds.Prep.Key.Tests
