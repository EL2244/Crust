import Rime.Proof.Lemmas.Sampler.SHaarBasic
import Rime.Proof.Lemmas.Sampler.SKSer1

open scoped BigOperators Nat
open Finset PowerSeries

namespace Rime.Lemmas.Sampler.S.K
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem brec_beq (a s X : ℕ) : (Bool.rec 0 X (Nat.beq a s) : ℕ) = if a = s then X else 0 := by
  cases h : Nat.beq a s
  · have : a ≠ s := fun e => by rw [e, Nat.beq_refl] at h; exact absurd h (by decide)
    show (0 : ℕ) = _
    simp [this]
  · have : a = s := Nat.eq_of_beq_eq_true h
    show X = _
    simp [this]

theorem fct_div_cast {N n : ℕ} (hn : n ≤ N) : ((Nat.div (fct N) (fct n) : ℕ) : ℝ) = (N ! : ℝ) / (n ! : ℝ) := by
  rw [fct_eq, fct_eq]
  exact Nat.cast_div (Nat.factorial_dvd_factorial hn) (by positivity)

theorem rep_pm {w k : ℕ} {p q : ℕ → ℕ} {f : PowerSeries ℝ} (h : ∀ n < k, coeff n f = (p n : ℝ) - q n) :
    Rep w k (psub w k (pack w p k) (pack w q k)) (sumTo p k + sumTo q k) f := by
  set G : PowerSeries ℝ := PowerSeries.mk fun n => (q n : ℝ)
  have h1 : Rep w k (pack w p k) (sumTo p k) (f + G) :=
    rep_pack fun n hn => by rw [map_add, h n hn, coeff_mk]; ring
  have h2 : Rep w k (pack w q k) (sumTo q k) G := rep_pack fun n _ => by rw [coeff_mk]
  exact (rep_sub h1 h2).congr (by ring)

theorem term_eq (e u v n : ℕ) (c : ℝ) :
    (-1 : ℝ) ^ e * c * ((u : ℝ) - v) ^ n =
      (if par e u v n = 0 then c * (adiff u v : ℝ) ^ n else 0) - (if par e u v n = 1 then c * (adiff u v : ℝ) ^ n else 0) := by
  have pm : ∀ k : ℕ, (-1 : ℝ) ^ k = (-1) ^ (k % 2) := fun k => neg_one_pow_eq_pow_mod_two k
  rcases le_or_gt v u with h | h
  · have hb : Nat.ble v u = true := Nat.ble_eq_true_of_le h
    have hpar : par e u v n = e % 2 := by unfold par; rw [hb]; rfl
    have had : (adiff u v : ℝ) = (u : ℝ) - v := by
      have : adiff u v = (u - v) + (v - u) := rfl
      rw [show (u - v) + (v - u) = u - v by omega] at this
      rw [this, Nat.cast_sub h]
    rw [hpar, had, pm e]
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
    · rw [h0, if_pos rfl, if_neg (by norm_num)]; ring
    · rw [h1, if_neg (by norm_num), if_pos rfl]; ring
  · have hb : Nat.ble v u = false := Bool.eq_false_iff.2 fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega)
    have hpar : par e u v n = (e + n) % 2 := by unfold par; rw [hb]; rfl
    have had : (adiff u v : ℝ) = -((u : ℝ) - v) := by
      have : adiff u v = (u - v) + (v - u) := rfl
      rw [show (u - v) + (v - u) = v - u by omega] at this
      rw [this, Nat.cast_sub h.le]; ring
    rw [hpar, had, neg_pow ((u : ℝ) - v) n]
    rcases Nat.mod_two_eq_zero_or_one (e + n) with h0 | h1
    · have he : (-1 : ℝ) ^ e = (-1) ^ n := by rw [pm e, pm n]; congr 1; omega
      rw [h0, if_pos rfl, if_neg (by norm_num), he]; ring
    · have he : (-1 : ℝ) ^ e = -(-1) ^ n := by
        rw [pm e, pm n]
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn
        · rw [hn, show e % 2 = 1 by omega]; norm_num
        · rw [hn, show e % 2 = 0 by omega]; norm_num
      rw [h1, if_neg (by norm_num), if_pos rfl, he]; ring

theorem sesD_cast (N K : ℕ) (c u e : ℕ → ℕ) (v s n : ℕ) (hn : n ≤ N) :
    (sesD N K c u e v s n : ℝ) = (N ! : ℝ) / (n ! : ℝ) *
      ∑ i ∈ range K, (if par (e i) (u i) v n = s then (c i : ℝ) * (adiff (u i) v : ℝ) ^ n else 0) := by
  have e1 : sesD N K c u e v s n = Nat.div (fct N) (fct n) * sumTo (fun i =>
      Bool.rec 0 (c i * adiff (u i) v ^ n) (Nat.beq (par (e i) (u i) v n) s)) K := rfl
  rw [e1, Nat.cast_mul, fct_div_cast hn, sumTo_eq, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [brec_beq]
  split_ifs <;> simp

theorem common_dvd (f : ℕ → ℕ) : ∀ k, ∀ i ∈ range k, common f k ∣ f i
  | k + 1, i, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 h) with h | rfl
    · exact (Nat.gcd_dvd_left _ _).trans (common_dvd f k i (mem_range.2 h))
    · exact Nat.gcd_dvd_right _ _

theorem horner_eq (g w : ℕ) (f : ℕ → ℕ) (k : ℕ) : horner g w f k = ∑ n ∈ range k, f n * (g * 2 ^ w) ^ n := by
  have h (b : Bool) (k a : ℕ) : Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun n r a => r (Bool.rec (Nat.add (Nat.shiftLeft (Nat.mul a g) w) (f n))
      (Nat.sub (Nat.add (Nat.mul a (Nat.succ (Nat.shiftLeft g w))) (f n)) a) b)) k a =
      a * (g * 2 ^ w) ^ k + ∑ n ∈ range k, f n * (g * 2 ^ w) ^ n := by
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      refine (ih _).trans ?_
      cases b
      · show ((a * g) <<< w + f k) * _ + _ = _
        rw [Nat.shiftLeft_eq, sum_range_succ]
        ring
      · show (a * (g <<< w + 1) + f k - a) * _ + _ = _
        rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_sub_cancel, Nat.shiftLeft_eq, sum_range_succ]
        ring
  exact (h _ k 0).trans (by rw [zero_mul, zero_add])

theorem sesV_mul (N K : ℕ) (c u e : ℕ → ℕ) (v : ℕ) (s : Bool) (n : ℕ) :
    sesV N K c u e v s n * common (fun i => adiff (u i) v) K ^ n = sesD N K c u e v s.toNat n := by
  have pick (e u : ℕ) : (Bool.rec (alike (alike (odd n) (odd e)) (!s)) (alike (odd e) s) (Nat.ble v u) : Bool) = Nat.beq (par e u v n) s.toNat := by
    unfold par odd
    cases Nat.ble v u
    · show _ = Nat.beq ((e + n) % 2) _
      rw [Nat.add_mod]
      show alike (alike (Nat.beq (n % 2) 1) (Nat.beq (e % 2) 1)) _ = _
      rcases Nat.mod_two_eq_zero_or_one e with a | a <;> rcases Nat.mod_two_eq_zero_or_one n with b | b <;> rw [a, b] <;> cases s <;> rfl
    · show alike (Nat.beq (e % 2) 1) _ = Nat.beq (e % 2) _
      rcases Nat.mod_two_eq_zero_or_one e with a | a <;> rw [a] <;> cases s <;> rfl
  unfold sesV sesD
  rw [sumTo_eq, sumTo_eq, Nat.mul_eq, Nat.mul_eq, mul_assoc, sum_mul]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  rw [pick, brec_beq, brec_beq]
  split_ifs
  · show c i * (adiff (u i) v / common (fun i => adiff (u i) v) K) ^ n * _ = c i * adiff (u i) v ^ n
    rw [mul_assoc, ← mul_pow, Nat.div_mul_cancel (common_dvd (fun i => adiff (u i) v) K i hi)]
  · exact zero_mul _

theorem ses_pack (w N K : ℕ) (c u e : ℕ → ℕ) (v : ℕ) (s : Bool) (k : ℕ) :
    horner (common (fun i => adiff (u i) v) K) w (sesV N K c u e v s) k = pack w (sesD N K c u e v s.toNat) k := by
  rw [horner_eq, pack_eq]
  refine sum_congr rfl fun n _ => ?_
  rw [← sesV_mul, mul_pow, pow_mul, mul_assoc]

theorem ses_sum (N K : ℕ) (c u e : ℕ → ℕ) (v : ℕ) (s : Bool) (k : ℕ) :
    horner (common (fun i => adiff (u i) v) K) 0 (sesV N K c u e v s) k = sumTo (sesD N K c u e v s.toNat) k := by
  rw [horner_eq, sumTo_eq, pow_zero, mul_one]
  exact sum_congr rfl fun n _ => sesV_mul ..

theorem rep_ses (w N K : ℕ) (c u e : ℕ → ℕ) (v : ℕ) :
    Rep w (N + 1) (ses w N K c u e v) (sesT N K c u e v)
      ((N ! : ℝ) • ∑ i ∈ range K, ((-1 : ℝ) ^ e i * c i) • eS ((u i : ℝ) - v)) := by
  rw [ses, sesT, ses_pack, ses_pack, ses_sum, ses_sum]
  refine rep_pm fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.1 hn
  rw [Bool.toNat_false, Bool.toNat_true, sesD_cast N K c u e v 0 n hn', sesD_cast N K c u e v 1 n hn', map_smul, map_sum, smul_eq_mul]
  simp only [map_smul, coeff_eS, smul_eq_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← term_eq]
  ring

theorem rep_ex (w N a : ℕ) : Rep w (N + 1) (exP w N a) (exT N a) ((N ! : ℝ) • eS a) := by
  refine rep_pack fun n hn => ?_
  have e1 : exD N a n = Nat.div (fct N) (fct n) * a ^ n := rfl
  rw [e1, Nat.cast_mul, fct_div_cast (Nat.lt_succ_iff.1 hn), map_smul, coeff_eS, smul_eq_mul]
  push_cast; ring

theorem evD_cast (g : ℕ → ℕ) (s n : ℕ) : (evD g s n : ℝ) = if n % 4 = 2 * s then (g (n / 2) : ℝ) else 0 := by
  have e1 : evD g s n = Bool.rec 0 (g (n / 2)) (Nat.beq (n % 4) (2 * s)) := rfl
  rw [e1, brec_beq]; split_ifs <;> simp

theorem rep_ev (w N : ℕ) (g : ℕ → ℕ) (f : PowerSeries ℝ)
    (h : ∀ n < N + 1, coeff n f = if n % 2 = 0 then (-1) ^ (n / 2) * (g (n / 2) : ℝ) else 0) :
    Rep w (N + 1) (evP w N g) (evT N g) f := by
  refine rep_pm fun n hn => ?_
  rw [h n hn, evD_cast, evD_cast]
  have h4 := Nat.mod_lt n (show 0 < 4 by norm_num)
  by_cases h0 : n % 4 = 0
  · have he : Even (n / 2) := Nat.even_iff.2 (by omega)
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), he.neg_one_pow]; ring
  · by_cases h2 : n % 4 = 2
    · have ho : Odd (n / 2) := Nat.odd_iff.2 (by omega)
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), ho.neg_one_pow]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

theorem rep_g (w N A : ℕ) : Rep w (N + 1) (evP w N (gG N A)) (evT N (gG N A)) (((2 ^ N * N ! : ℕ) : ℝ) • gS A) := by
  refine rep_ev w N _ _ fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.1 hn
  rw [map_smul, smul_eq_mul]
  unfold gS; rw [coeff_mk]
  split_ifs with h
  · set r := n / 2
    have hr : r ≤ N := by omega
    have e1 : gG N A r = A ^ r * 2 ^ (N - r) * Nat.div (fct N) (fct r) := rfl
    rw [e1, Nat.cast_mul, Nat.cast_mul, fct_div_cast hr]
    have e2 : (2 : ℝ) ^ N = 2 ^ (N - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]
    push_cast
    rw [e2, div_pow, neg_pow]
    field_simp
  · simp

theorem dG_cast (m : List ℕ) (hd : dOK m = true) (r : ℕ) : (dG (dI m) r : ℝ) = 2432902008176640000 * dR m r := by
  have h := of_decide_eq_true hd
  have e1 := List.getD_map (f := fun x : ℕ => (x : ℚ)) (l := dI m) (n := r) (d := 0)
  have e2 := List.getD_map (f := fun q : ℚ => q * 2432902008176640000) (l := dQ m) (n := r) (d := 0)
  simp only [Nat.cast_zero, zero_mul] at e1 e2
  have key : (((dI m).getD r 0 : ℕ) : ℚ) = (dQ m).getD r 0 * 2432902008176640000 := by
    rw [← e1, ← e2]; exact congrArg (fun L => L.getD r 0) h
  unfold dG dR
  have := congrArg (fun q : ℚ => (q : ℝ)) key
  push_cast at this
  rw [this]; ring

theorem rep_pr (w N : ℕ) (m : List ℕ) (hd : dOK m = true) :
    Rep w (N + 1) (evP w N (dG (dI m))) (evT N (dG (dI m))) ((2432902008176640000 : ℝ) • prS m) := by
  refine rep_ev w N _ _ fun n _ => ?_
  rw [map_smul, smul_eq_mul]
  unfold prS; rw [coeff_mk]
  split_ifs
  · rw [dG_cast m hd]; ring
  · simp

theorem lvC_eq (m : List ℕ) (l : ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) (k : ℕ) (hk : k ≤ ml m l) :
    lvC m l k = (ml m l).choose k := by
  have e1 : lvC m l k = dig 80 (cntP m l 1) k := rfl
  rw [e1, cnt_dig m l 1 hm (by norm_num), cnt_one m l k hk]

theorem lv_series (N : ℕ) (m : List ℕ) (l s : ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) :
    (N ! : ℝ) • ∑ i ∈ range (ml m l).succ, ((-1 : ℝ) ^ lvE s i * lvC m l i) • eS ((lvU l i : ℝ) - lvV m l) =
      ((2 ^ ml m l * N ! : ℕ) : ℝ) • ∑ k ∈ range (m.getD l 0 + 1),
        ((-1 : ℝ) ^ (s * k) * (((m.getD l 0).choose k : ℝ) / 2 ^ m.getD l 0)) •
          eS (2 ^ l * (2 * (k : ℝ) - (m.getD l 0 : ℝ))) := by
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ ml m l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [lvC_eq m l hm k hk', smul_smul, smul_smul]
  have e1 : ((lvU l k : ℕ) : ℝ) - (lvV m l : ℕ) = 2 ^ l * (2 * (k : ℝ) - (m.getD l 0 : ℝ)) := by
    have : lvU l k = 2 ^ (l + 1) * k := rfl
    have h2 : lvV m l = 2 ^ l * m.getD l 0 := rfl
    rw [this, h2]; push_cast; ring
  have e2 : lvE s k = s * k := rfl
  rw [e1, e2]
  congr 1
  unfold ml
  push_cast
  field_simp

theorem rep_cos (w N : ℕ) (m : List ℕ) (l : ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) :
    Rep w (N + 1) (lvP w N m l 0) (lvT N m l 0) (((2 ^ ml m l * N ! : ℕ) : ℝ) • cosS m l) := by
  refine (rep_ses w N _ _ _ _ _).congr ?_
  rw [lv_series N m l 0 hm]
  unfold cosS
  simp only [zero_mul, pow_zero, one_mul]

theorem rep_sin (w N : ℕ) (m : List ℕ) (l : ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) :
    Rep w (N + 1) (lvP w N m l 1) (lvT N m l 1) (((2 ^ ml m l * N ! : ℕ) : ℝ) • sinS m l) := by
  refine (rep_ses w N _ _ _ _ _).congr ?_
  rw [lv_series N m l 1 hm]
  unfold sinS
  simp only [one_mul]

end Rime.Lemmas.Sampler.S.K
