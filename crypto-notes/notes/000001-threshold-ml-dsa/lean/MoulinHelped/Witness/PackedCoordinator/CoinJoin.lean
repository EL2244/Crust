import MoulinHelped.Proof.Packed.StopAlgAll
import MoulinHelped.Witness.PackedCoordinator.CoinReplies
import MoulinHelped.Witness.PackedCoordinator.CoinTools
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Coin
open Classical Finset MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.Halt
open MoulinHelped.Packed.CoordinatorWitness.Show
variable {G : Setup} {t : Task G}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem spikeQ_fst (u : Kq) (k : ℕ) : (spikeQ t u k).1 = 0 := rfl
theorem spikeP_snd (m : ℕ) (u : Kp) (k : ℕ) : (spikeP t m u k).2 = 0 := rfl
theorem vals4_zero (c : Fin 8) : Check.coords (0 : Kp) c = 0 := by simp [map_zero]

theorem not_unlucky {V V' : Dealt} (h : ¬ Unlucky t V) (hp : V' false = V false) (h4 : ch t V' true 8 ≠ 0)
    (h12 : ∀ e ∈ Icc 1 (plan t).k2, ch t V' true 24 ≠ (e : Kp)) : ¬ Unlucky t V' := by
  rintro (⟨g, hg, s, hs, h0⟩ | h4' | ⟨e, he, h12'⟩)
  · exact h (.inl ⟨g, hg, s, hs, by rw [← hp]; exact h0⟩)
  · exact h4 h4'
  · exact h12 e he h12'
theorem lucky_parts {V : Dealt} (h : ¬ Unlucky t V) : ch t V true 8 ≠ 0 ∧ ∀ e ∈ Icc 1 (plan t).k2, ch t V true 24 ≠ (e : Kp) :=
  ⟨fun h4 => h (.inr (.inl h4)), fun e he h12 => h (.inr (.inr ⟨e, he, h12⟩))⟩

theorem card_lt_F4 {n : ℕ} (h : n ≤ 2 ^ 23) : n < Fintype.card Kp := by
  rw [card_F4]
  have : 2 ^ 23 < Moulin.P ^ 8 := by norm_num [Moulin.P]
  omega
theorem P_same (n : ℕ) (u : Kp) (c : Fin 8) : (spikeP t n u (top t true + n + c)).1 = Check.coords u c := spikeP_at n u c
theorem P_other (m n : ℕ) (u : Kp) (c : Fin 8) (h : m + 8 ≤ n ∨ n + 8 ≤ m) : (spikeP t m u (top t true + n + c)).1 = 0 :=
  spikeP_off u (by have := c.2; omega)

def xOf (t : Task G) (r : ℕ → Broadcast G) (δ : Party G → ℕ → Pair) (U : Table G) : Bool → Party G → Vals :=
  fun b j => points t j (Wit.oOf t r U δ j) b

theorem test3M {r : ℕ → Broadcast G} (hr : FieldsOk t r) (U : Table G) (δ : Party G → ℕ → Pair) (i : Party G) (Δ : Vals) :
    Test t (γM t r U δ i Δ) 3 := by
  have ha : ((γM t r U δ i Δ) 3).audited = (r 3).audited := buildM_audited U 17 3
  exact test_three.2 (by rw [ha]; exact hr.2.1)

section Join
variable (F : StopFacts) (holds : HoldsShift) (replies : RepliesShift) (ht : Ok t) {shift : Vals →ₗ[Twin] Table G}
  (hs : KeptShift t shift) {r : ℕ → Broadcast G} (hr : FieldsOk t r) (δ : Party G → ℕ → Pair) (i : Party G) (Δ : Vals)

include F holds ht hs hr in
theorem xs_shift (U : Table G) {w : ℕ} {E : Vals} (he : Hidden t w E) :
    ∀ b, ∀ j ∈ dealtTo t b, j ∉ G.corrupt → xOf t r δ (U + shift E) b j = Halt.moved t (xOf t r δ U) E b j :=
  fun b j hj _ => holds G t shift ht hs (stopValues F).2.1 r U δ w E hr he b j hj

include F holds ht hs hr in
theorem values_shift (U : Table G) {w : ℕ} {E : Vals} (he : Hidden t w E) :
    values t (xOf t r δ (U + shift E)) = values t (Halt.moved t (xOf t r δ U) E) :=
  values_congr (xs_shift F holds ht hs hr δ U he)

include F replies ht hs hr in
theorem replies_shift (pass : PassesM) (hi : i ∈ t.parties) (htie : TieMove t Δ) (U : Table G) {w : ℕ} {E : Vals}
    (he : Hidden t w E) (hw : w < 3) (hU : ¬ Unlucky t (values t (xOf t r δ U))) :
    ∀ n ≤ 11 + 2 * w, γM t r (U + shift E) δ i Δ n = γM t r U δ i Δ n := fun n hn => by
  have hp : Stop.place w = 2 * w := if_pos hw
  exact replies G t shift ht hs (stopValues F).2.1 r U δ i Δ w E hr he
    (((pass G t ht r U δ i Δ hr htie hi hU).2.2).mono (by omega)) n (by omega)

include F ht hr in
theorem count_at (U : Table G) : #(bad0 t (xOf t r δ U) (γM t r U δ i Δ)) ≤ 2 ^ 22 * Fintype.card Kp ∧
    #(Bad1 t (upTo t (γM t r U δ i Δ) 1) (values t (xOf t r δ U))) ≤ 2 * (plan t).k1 - 2 ∧
    #(Bad2 t (upTo t (γM t r U δ i Δ) 2) (values t (xOf t r δ U))) ≤ 2 * (plan t).k2 ∧ #(badQ t (xOf t r δ U)) ≤ 2 ^ 18 :=
  ((stopValues F).2.2.2.2 _ t ht).1 (xOf t r δ U) (γM t r U δ i Δ) (test3M hr U δ i Δ)

include F holds replies ht hs hr in
theorem coin0_good (pass : PassesM) (hi : i ∈ t.parties) (htie : TieMove t Δ) (U : Table G) {E : Vals} (he : Hidden t 0 E)
    (hU : ¬ Unlucky t (values t (xOf t r δ U))) {a b : Kp} (h0 : ∀ c : Fin 8, (E (top t true + 0 + c)).1 = Check.coords a c)
    (h4 : ∀ c : Fin 8, (E (top t true + 8 + c)).1 = Check.coords b c)
    (hbad : (ch t (values t (xOf t r δ U)) true 0 + a, ch t (values t (xOf t r δ U)) true 8 + b) ∉
      bad0 t (xOf t r δ U) (γM t r U δ i Δ)) :
    ¬ Halt.Bad t (xOf t r δ (U + shift E)) (γM t r (U + shift E) δ i Δ) 0 := by
  rw [(stopValues F).2.2.1 G t ht _ _ _ _ 0 (xs_shift F holds ht hs hr δ U he)
    (fun n hn => replies_shift F replies ht hs hr δ i Δ pass hi htie U he (by norm_num) hU n (by simp [Stop.place] at hn; omega))]
  have B := bad_moved F ht (x := xOf t r δ U) (test3M hr U δ i Δ) he
  simp only [Halt.Bad]
  rw [B.1, ch_moved ht 0 h0, ch_moved ht 8 h4]
  exact hbad

include F holds replies ht hs hr in
theorem coinQ_good (pass : PassesM) (hi : i ∈ t.parties) (htie : TieMove t Δ) (U : Table G) {E : Vals} (he : Hidden t 0 E)
    (hU : ¬ Unlucky t (values t (xOf t r δ U))) {a : Kq} (hq : ∀ c : Fin 16, (E (2816 * t.candidates + t.macCount.2 + 16 + c)).2 = coordsq a c)
    (hbad : coinQ t (xOf t r δ U) + a ∉ badQ t (xOf t r δ U)) :
    ¬ Halt.Bad t (xOf t r δ (U + shift E)) (γM t r (U + shift E) δ i Δ) 3 := by
  rw [(stopValues F).2.2.1 G t ht _ _ _ _ 3 (xs_shift F holds ht hs hr δ U he)
    (fun n hn => replies_shift F replies ht hs hr δ i Δ pass hi htie U he (by norm_num) hU n (by simp [Stop.place] at hn; omega))]
  have B := bad_moved F ht (x := xOf t r δ U) (test3M hr U δ i Δ) he
  show ¬ coinQ t (Halt.moved t (xOf t r δ U) E) ∈ badQ t (Halt.moved t (xOf t r δ U) E)
  rw [B.2.2.2, coinQ_shift ht hq]
  exact hbad

include F holds replies ht hs hr in
theorem coin1_good (pass : PassesM) (hi : i ∈ t.parties) (htie : TieMove t Δ) (U : Table G) {E : Vals} (he : Hidden t 1 E)
    (hU : ¬ Unlucky t (values t (xOf t r δ U))) {a : Kp} (h8 : ∀ c : Fin 8, (E (top t true + 16 + c)).1 = Check.coords a c)
    (hbad : ch t (values t (xOf t r δ U)) true 16 + a ∉ Bad1 t (upTo t (γM t r U δ i Δ) 1) (values t (xOf t r δ U))) :
    ¬ Halt.Bad t (xOf t r δ (U + shift E)) (γM t r (U + shift E) δ i Δ) 1 := by
  rw [(stopValues F).2.2.1 G t ht _ _ _ _ 1 (xs_shift F holds ht hs hr δ U he)
    (fun n hn => replies_shift F replies ht hs hr δ i Δ pass hi htie U he (by norm_num) hU n (by simp [Stop.place] at hn; omega))]
  have B := bad_moved F ht (x := xOf t r δ U) (test3M hr U δ i Δ) he
  simp only [Halt.Bad]
  rw [B.2.1, ch_moved ht 16 h8]
  exact hbad

include F holds replies ht hs hr in
theorem coin2_good (pass : PassesM) (hi : i ∈ t.parties) (htie : TieMove t Δ) (U : Table G) {E : Vals} (he : Hidden t 2 E)
    (hU : ¬ Unlucky t (values t (xOf t r δ U))) {a : Kp} (h12 : ∀ c : Fin 8, (E (top t true + 24 + c)).1 = Check.coords a c)
    (hbad : ch t (values t (xOf t r δ U)) true 24 + a ∉ Bad2 t (upTo t (γM t r U δ i Δ) 2) (values t (xOf t r δ U))) :
    ¬ Halt.Bad t (xOf t r δ (U + shift E)) (γM t r (U + shift E) δ i Δ) 2 := by
  rw [(stopValues F).2.2.1 G t ht _ _ _ _ 2 (xs_shift F holds ht hs hr δ U he)
    (fun n hn => replies_shift F replies ht hs hr δ i Δ pass hi htie U he (by norm_num) hU n (by simp [Stop.place] at hn; omega))]
  have B := bad_moved F ht (x := xOf t r δ U) (test3M hr U δ i Δ) he
  simp only [Halt.Bad]
  rw [B.2.2.1, ch_moved ht 24 h12]
  exact hbad
end Join
end MoulinHelped.Packed.CoordinatorWitness.Coin
