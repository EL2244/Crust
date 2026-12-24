import Gyre.Async.Proof.Arith.Wit1
import Gyre.Async.Proof.Circuit.PrepSlots
import Gyre.Async.Proof.Runs.AcceptTest
import Gyre.Async.Proof.Signing.SignsCore
open Gyre.Async.Circuit Common
noncomputable section
namespace Gyre.Async
open Gyre.Async.Arith Gyre.Async.Arith.Witness Finset Gyre.Async.JoinAccept Gyre.Async.JoinRun
variable {α : Type} {F : ℕ → Fq} {Q : α → Prop}

def GivesBits (F : ℕ → Fq) : Prop := ∀ u < 137077, F u = Base.Wit.pat u
def PrepVals (rd : Ready Fq) : Prop := (rd.xi = fun _ => ((4187936 : ℕ) : Fq)) ∧ rd.lam = fun _ => -284

theorem live_pairs {b : ℕ → Vec 6 Fq} : ∀ (n : ℕ) {u k : ℕ} {f : (ℕ → Vec 6 Fq) → Arith.Circ Fq (Option α)},
    (∀ m u', LiveWith F (f m) u' k Q) → LiveWith F (pairs b n >>= f) u (k + n) Q
  | 0, _, _, _, o => o _ _
  | n + 1, u, k, f, o => by
    rw [pairs, show k + (n + 1) = k + 1 + n by omega]
    simp only [bind_assoc, pure_bind]
    exact live_pairs n fun _ _ => .product fun _ _ => o _ _
theorem live_rounding {d u r4 : Vec 6 Fq} {ub b : ℕ → Vec 6 Fq} {v k : ℕ} {f : Vec 6 Fq → Arith.Circ Fq (Option α)}
    (o : ∀ z u', LiveWith F (f z) u' k Q) : LiveWith F (rounding d u r4 ub b >>= f) v (k + 24) Q := by
  unfold rounding
  simp only [bind_assoc, pure_bind]
  rw [show k + 24 = k + 14 + 7 + 3 by omega]
  refine .differ fun _ => .differ fun _ => .differ fun _ => live_pairs 7 fun _ _ => ?_
  rw [show k + 14 = k + 13 + 1 by omega]
  exact .product fun _ _ => .product fun _ _ => .product fun _ _ => .product fun _ _ => .product fun _ _ =>
    .product fun _ _ => .product fun _ _ => .product fun _ _ => .product fun _ _ => .product fun _ _ =>
    .product fun _ _ => .product fun _ _ => .product fun _ _ => .product fun _ _ => o _ _

attribute [local irreducible] pairs rounding in
set_option maxHeartbeats 2000000 in
theorem prepare_bits (A : Arith.Mat) (hF : GivesBits F) : LiveWith F (prepare (S := Fq) A) 0 28 PrepVals := by
  unfold prepare
  refine (?_ : (∀ {m n : ℕ} {p : Fin n → Prop}, (∀ i, p i) → m ≤ n →
    ∃ place, passing m p = some place ∧ ∀ i < n, place i = i) → _) passing_all
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
  intro pass all
  have hF0 : ∀ u < 137077, F u ≠ 0 := fun u hu => by
    rw [hF u hu, Base.Wit.pat]
    split_ifs <;> simp
  refine .fresh fun a ha => .fresh fun t ht => .fresh fun l _ => .multiply fun one h1 => ?_
  rw [Prep.append_open, sub_zero] at h1
  extract_lets square t2
  have haF : ∀ i : Fin 80453, a i = F i := fun i => by rw [ha]; simp
  have hs1 : ∀ i, square i = a i * a i := fun i => by simp only [square, h1, Fin.append_left, Pi.mul_apply]
  have ht2 : t2 = t * t := funext fun i => by simp [t2, h1]
  have hnz : ∀ i : Fin 80453, a i ≠ 0 := fun i => by rw [haF]; exact hF0 i (by have := i.isLt; omega)
  have ht1' : t = fun _ => 1 := funext fun i => by
    rw [ht]
    exact (hF _ (by have := i.isLt; omega)).trans (if_pos (.inr (by omega)))
  have hnt : ∀ i : Fin 5635, t i ≠ 0 := fun i => by rw [ht1']; exact one_ne_zero
  clear_value square t2
  clear h1
  obtain ⟨place, hp, hplace⟩ := all (m := 80450) (p := fun i => square i ≠ 0)
    (fun i => by rw [hs1]; exact mul_ne_zero (hnz i) (hnz i)) (by norm_num)
  rw [hp]
  dsimp -zeta only
  extract_lets b num ones ub u
  have hb : ∀ i < 80453, b i = bitF i := fun i hi => by
    have h0 := hnz ⟨i, hi⟩
    have hg : if bitN i = 1 then GivesOne (F i) else GivesZero (F i) := by
      rw [hF i (by omega), Base.Wit.pat]
      split_ifs with h1 h2 h2
      · simpa using givesOne_pos (k := 1) one_pos (by decide)
      · exact absurd (.inl h1) h2
      · omega
      · simpa using givesZero_neg (k := 1) one_pos (by decide)
    simp only [b, hplace i hi, nth, hi, dif_pos, hs1, smul_eq_mul, bitF]
    rw [haF ⟨i, hi⟩] at h0 ⊢
    rcases bitN_cases i with hc | hc <;> rw [hc] at hg ⊢ <;> simp only [if_true, zero_ne_one, if_false] at hg
    · have e : ((⟨i, hi⟩ : Fin 80453) : ℕ) = i := rfl
      rw [e] at h0 ⊢
      rw [hg.2, inv_mul_cancel₀ h0, one_add_one_eq_two, Nat.cast_one]
      exact inv_mul_cancel₀ (by decide)
    · have e : ((⟨i, hi⟩ : Fin 80453) : ℕ) = i := rfl
      rw [e] at h0 ⊢
      rw [hg.2, inv_neg, neg_mul, inv_mul_cancel₀ h0, add_neg_cancel, mul_zero, Nat.cast_zero]
  have hnum : ∀ i len, i + len ≤ 80453 → num i len = numF i len := fun i len h =>
    sum_congr rfl fun j hj => by have := mem_range.1 hj; rw [hb _ (by omega)]
  have hones : ∀ i len, i + len ≤ 80453 → ones i len = (onesN i len : Fq) := fun i len h => by
    simp only [ones, onesN, Nat.cast_sum]
    exact sum_congr rfl fun j hj => by have := mem_range.1 hj; rw [hb _ (by omega)]; rfl
  clear_value ones num b
  refine .fresh fun g hg => .fresh fun l' _ => .multiply fun two h2 => ?_
  rw [Prep.append_open, sub_zero] at h2
  extract_lets f cube
  have hf : f = (fun i : Fin 5660 => nth g (i / 2)) * fun i : Fin 5660 => ones (23 * (i / 2) + 13) 10 +
      if i.val % 2 = 0 then const 296 else const 941781 + (const 13 - ones (23 * (i / 2)) 13) :=
    funext fun i => by simp only [f, h2, Fin.append_left, smul_eq_mul, mul_one, Pi.sub_apply, sub_add_cancel]
  have hc3 : ∀ i, cube i = t i * (t i * t i) := fun i => by simp only [cube, h2, Fin.append_right, ht2, Pi.mul_apply]
  clear_value f cube
  clear h2
  obtain ⟨third, hp3, -⟩ := all (m := 5632) (p := fun i => cube i ≠ 0)
    (fun i => by rw [hc3]; exact mul_ne_zero (hnt i) (mul_ne_zero (hnt i) (hnt i))) (by norm_num)
  rw [hp3]
  dsimp -zeta only
  extract_lets trit coef lam lam'
  have htrit : ∀ i, trit i = 0 := fun i => by
    have e2 : t2 = t := by rw [ht2, ht1']; exact funext fun _ => one_mul (1 : Fq)
    have e3 : cube = t := funext fun i => by rw [hc3, ht1']; simp
    simp only [trit, e2, e3, ht1', nth]
    split_ifs <;> simp
  have hlam : lam = fun _ => -284 := funext fun c => by
    have := c.isLt
    simp only [lam, coef, htrit, hnum _ _ (show 65090 + 6 * c.val + 6 ≤ 80453 by omega), numF_cast, numN_late, const]
    simp
  refine .multiply fun test ht => ?_
  have hgF : ∀ s : Fin 2830, g s = F (91723 + s) := fun s => by rw [hg]
  have hcst : ∀ m : ℤ, (const m : Fq) = (m : Fq) := fun m => by simp only [const, zsmul_eq_mul, mul_one]
  have hf1 : ∀ i : Fin 5660, f i = nth g (i.val / 2) * ((onesN (23 * (i.val / 2) + 13) 10 : Fq) +
      if i.val % 2 = 0 then 296 else 941781 + (13 - (onesN (23 * (i.val / 2)) 13 : Fq))) := fun i => by
    have hi := i.isLt
    rw [hf, Pi.mul_apply, hones _ _ (by omega)]
    split_ifs
    · rw [hcst]; norm_num
    · rw [hones _ _ (by omega), hcst, hcst]; norm_num
  have ht1 : ∀ s : Fin 2830, test s = g s * ((onesN (23 * s.val + 13) 10 : Fq) + 296) *
      (g s * ((onesN (23 * s.val + 13) 10 : Fq) + (941781 + (13 - (onesN (23 * s.val) 13 : Fq))))) := fun s => by
    have hs := s.isLt
    have e0 : nth g (2 * s.val / 2) = g s := by rw [show 2 * s.val / 2 = s.val by omega, nth, dif_pos hs]
    have e1 : nth g ((2 * s.val + 1) / 2) = g s := by rw [show (2 * s.val + 1) / 2 = s.val by omega, nth, dif_pos hs]
    rw [ht, sub_zero, Pi.mul_apply, nth, nth, dif_pos (by omega), dif_pos (by omega), hf1, hf1,
      if_pos (by simp), if_neg (by simp), e0, e1, show (2 * s.val) / 2 = s.val by omega,
      show (2 * s.val + 1) / 2 = s.val by omega]
  obtain ⟨slot, hq, hslot⟩ := all (m := 2816) (p := fun s => ¬ IsSquare (test s))
    (fun s => by
      rw [ht1]
      have hsm := slots_same s.val s.isLt
      rw [hsm.1, hsm.2.1]
      refine not_square_slot ?_
      rw [hgF]
      exact hF0 _ (by have := s.isLt; omega)) (by norm_num)
  rw [hq]
  dsimp -zeta only
  extract_lets y b' r x
  exact .reveal fun _ _ => live_rounding (k := 0) fun _ _ => .pure ⟨funext fun c => by
    have := c.isLt
    show num (23 * slot c) 23 = _
    rw [hslot c (by omega), hnum _ _ (by omega), numF_cast, (slots_same c (by omega)).2.2], hlam⟩
end Gyre.Async
