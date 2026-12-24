import MoulinHelped.Live.Attempt
import MoulinHelped.Live.Proof.TableSize
/-! # The pick of a fresh attempt meets new points

Under a good matrix the commitment of an attempt is, given its nonce, at most a factor near 1 as likely to lie in any
set as a uniform vector. So the 16 points of its pick are new at a table of Q points but with chance Q 2^-5360 times
that factor, and the 16 seeds of its challenges are new and differ but with chance (16 Q + 256) 2^-384. -/
open MoulinMajority MoulinMajority.Live
open Common Shared.Gauss.Numbers MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup}

theorem image_split (A : Mat) (C : Both Fq) (u ρ : Pair) :
    A.app (C + (modq (u + ρ).1, modq (u + ρ).2)).1 + (C + (modq (u + ρ).1, modq (u + ρ).2)).2 =
      Common.image A u + (A.app C.1 + C.2 + Common.image A ρ) := by
  have m {n : ℕ} (a b : Vec n ℤ) : modq (a + b) = modq a + modq b := funext fun _ => Int.cast_add _ _
  have ad (a b : Vec 5 Fq) : A.app (a + b) = A.app a + A.app b := by
    funext c; simp only [Mat.app, ringMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [Prod.fst_add, Prod.snd_add, m, ad, Common.image]
  generalize A.app C.1 = a, A.app (modq u.1) = b, A.app (modq ρ.1) = c, modq u.2 = d, modq ρ.2 = e, C.2 = f
  abel
theorem image_law {A : Mat} (good : Chain.Good .c32 A) (π : Past G) (row : π.t.row = Class.c32.row) (x : Pair)
    (E : Vec 6 Fq → ℝ≥0∞) {c : ℝ≥0∞} (h : ∀ W, mean (unif (Vec 6 Fq)) (fun w => E (w + W)) ≤ c) :
    mean π.t.blurred (fun δ => E (A.app (π.y x δ).1 + (π.y x δ).2)) ≤ .ofReal Chain.dithered * c := by
  rw [Task.blurred, mean_bind']
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  refine mean_le _ fun e _ => ?_
  let ρ := e - π.others; let a := both π.o - unlift Class.c32.row ρ
  have form (d : Pair) : rounded π.t (fun g => flat (modP x) g - π.o g) (d + e - π.others) =
      d + residue Class.c32.row (modP x - a) d + ρ := by
    have b : both (fun g => flat (modP x) g - π.o g) = modP x - both π.o := by
      conv_rhs => rw [← both_flat (modP x)]
      rfl
    rw [rounded, b, add_sub_assoc, Round.residue_shift', row, add_right_comm]
  have := Dither.exact_try x a good 0 fun _ y => E (Common.image A y + (A.app π.C.1 + π.C.2 + Common.image A ρ))
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · rw [row]
    refine mean_congr _ fun d _ => ?_
    simp only [Past.y, form, image_split]
  · gcongr
    refine mean_le _ fun e' _ => le_trans (mean_mono _ fun w _ => mean_le _ fun y hy => ?_) (h (A.app π.C.1 + π.C.2 + Common.image A ρ))
    rw [Chain.Dither.image_back, by_contra fun n => hy (Chain.Dither.blur_off n)]

theorem mean_chance {α : Type} (p : PMF α) (E : α → Prop) : mean p (fun a => ind (E a)) = chance p E := by
  rw [chance, PMF.toOuterMeasure_apply, mean]
  exact tsum_congr fun a => by by_cases h : E a <;> simp [ind, h, Set.indicator]
theorem asked_finite {T : Tab Ora.Ans} {Q : ℕ} (h : T.size ≤ Q) : {y : Bytes | T (.h y) ≠ none}.encard ≤ Q :=
  (Function.Embedding.encard_le ⟨fun y : {y : Bytes | T (.h y) ≠ none} => (⟨.h y.1, y.2⟩ : {z | T z ≠ none}),
    fun a b e => Subtype.ext (Ora.h.inj (congrArg Subtype.val e))⟩).trans h
theorem points_new {A : Mat} (good : Chain.Good .c32 A) (π : Past G) (row : π.t.row = Class.c32.row) (x : Pair) (r mu)
    {T : Tab Ora.Ans} {Q : ℕ} (hT : T.size ≤ Q) :
    mean π.t.blurred (fun δ => if NewAt r A mu (digitsOf A (π.y x δ)) T then 0 else 1) ≤
      .ofReal Chain.dithered * (Q * .ofReal Chain.eCell) := by
  have fin := Set.finite_of_encard_le_coe (asked_finite hT)
  have card : #fin.toFinset ≤ Q := by
    have := asked_finite hT
    rwa [Set.Finite.encard_eq_coe_toFinset_card fin, Nat.cast_le] at this
  refine image_law good π row x (fun w => if NewAt r A mu (enc' 14 w) T then 0 else 1) fun W => ?_
  calc _ ≤ mean (unif (Vec 6 Fq)) fun w => ∑ y ∈ fin.toFinset, ind (∃ j, points r A mu (enc' 14 (w + W)) j = y) :=
        mean_mono _ fun w _ => by
          split_ifs with n
          · exact zero_le
          · obtain ⟨j, hj⟩ := not_forall.1 fun all => n ⟨Chain.Dither.points_injective good.2 r mu _, all⟩
            exact le_trans (le_of_eq (if_pos ⟨j, rfl⟩).symm) (single_le_sum (f := fun y => ind (∃ j, points r A mu (enc' 14 (w + W)) j = y))
              (fun _ _ => zero_le) (fin.mem_toFinset.2 hj))
    _ ≤ ∑ y ∈ fin.toFinset, .ofReal Chain.eCell := by
        rw [mean_sum]
        exact sum_le_sum fun y _ => (mean_chance _ _).trans_le (Cell.cells r A mu W y)
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr

theorem fillH_off : ∀ (n : ℕ) (T : Tab Ora.Ans) (y : Fin n → Bytes) (o : Fin n → Out) (x : Bytes), (∀ j, y j ≠ x) →
    fillH n T y o (.h x) = T (.h x)
  | 0, _, _, _, _, _ => rfl
  | n + 1, T, y, o, x, h => by
    rw [fillH, fillH_off n _ _ _ x fun j => h j.succ, update_of_ne fun e => h 0 (Ora.h.inj e).symm]
theorem seeds_new (r A mu wt) {T : Tab Ora.Ans} {Q : ℕ} (hT : T.size ≤ Q) :
    mean (each 16 fun _ => (unif Out : PMF Out)) (fun o => if Clash r A mu wt T o then 1 else 0) ≤ (16 * Q + 256) / 2 ^ 384 := by
  have one (j : Fin 16) (S : (Fin 16 → Out) → Set Bytes) (k : ℕ) (hk : ∀ o, (S o).encard ≤ k) (hS : ∀ o a, S (update o j a) = S o) :
      mean (each 16 fun _ => (unif Out : PMF Out)) (fun o => ind (take 48 (o j) ∈ S o)) ≤ k / 2 ^ 384 := by
    rw [mean_each_update _ j, mean_comm]
    refine mean_le _ fun o _ => ?_
    simp only [update_self, hS]
    exact mean_take_set 48 (by decide) _ k (hk o)
  calc _ ≤ mean (each 16 fun _ => (unif Out : PMF Out)) fun o => ∑ j, ind (take 48 (o j) ∈ {y : Bytes | T (.h y) ≠ none}) +
        ∑ j, ∑ i, ind (take 48 (o j) ∈ {y | i ≠ j ∧ y = take 48 (o i)}) := mean_mono _ fun o _ => by
        split_ifs with c
        · rcases c with c | ⟨j, c⟩
          · obtain ⟨j, i, e, ne⟩ := not_injective_iff.1 c
            refine le_add_left (le_trans ?_ (single_le_sum (f := fun j => ∑ i, ind (take 48 (o j) ∈ {y | i ≠ j ∧ y = take 48 (o i)}))
              (fun _ _ => zero_le) (mem_univ j)))
            exact le_trans (le_of_eq (if_pos ⟨ne.symm, e⟩).symm)
              (single_le_sum (f := fun i => ind (take 48 (o j) ∈ {y | i ≠ j ∧ y = take 48 (o i)})) (fun _ _ => zero_le) (mem_univ i))
          · rw [fillH_off _ _ _ _ _ fun i => Chain.Dither.point_ne_take r A mu wt i _] at c
            exact le_add_right (le_trans (le_of_eq (if_pos c).symm)
              (single_le_sum (f := fun j => ind (take 48 (o j) ∈ {y : Bytes | T (.h y) ≠ none})) (fun _ _ => zero_le) (mem_univ j)))
        · exact zero_le
    _ ≤ ∑ _j : Fin 16, (Q : ℝ≥0∞) / 2 ^ 384 + ∑ _j : Fin 16, ∑ _i : Fin 16, ((1 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
        rw [mean_add, mean_sum, mean_sum]
        refine add_le_add (sum_le_sum fun j _ => one j _ Q (fun _ => asked_finite hT) fun _ _ => rfl) (sum_le_sum fun j _ => ?_)
        rw [mean_sum]
        refine sum_le_sum fun i _ => one j (fun o => {y | i ≠ j ∧ y = take 48 (o i)}) 1 (fun o => ?_) fun o a => ?_
        · exact Set.encard_le_one_iff.2 fun a b ha hb => ha.2.trans hb.2.symm
        · ext y; exact and_congr_right fun ne => by rw [update_of_ne ne]
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, ENNReal.add_div, div_eq_mul_inv]
        push_cast; ring
end MoulinHelped.Live
