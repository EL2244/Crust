import MoulinTracked.Proof.Lines18.KernExp

open Finset

set_option exponentiation.threshold 500

namespace MoulinTracked.Proof.Lines18.Kern

variable {L : Lev} {α β : ℝ}

noncomputable def rowd (L : Lev) (a bb e i j : ℕ) : ℕ :=
  let v := quad (quad (cst L a bb e 0) (cst L a bb e 1) (cst L a bb e 2) i) (geo (cst L a bb e 3) (cst L a bb e 4) i)
    (cst L a bb e 5) j
  if j < L.J ∨ L.r0 + 4 * (2 * i + e) ≤ a * (2 * L.J + e) + bb * (2 * i + e) then cut v else cut (peak L a e i)

lemma row_eq (L : Lev) (a bb e i : ℕ) : row L a bb e i = ∑ j ∈ range (L.J + 1), rowd L a bb e i j * (2 ^ 224) ^ j := by
  unfold row
  simp only [force_eq, go_eq, cond_ble]
  refine sum_congr rfl fun j _ => ?_
  unfold rowd
  by_cases h1 : j < L.J
  · rw [if_pos h1, if_pos (Or.inl h1)]
  · rw [if_neg h1]
    by_cases h2 : L.r0 + 4 * (2 * i + e) ≤ a * (2 * L.J + e) + bb * (2 * i + e)
    · rw [if_pos (Or.inr h2), if_pos (by exact h2)]
    · rw [if_neg (show ¬ (j < L.J ∨ _) from fun h => h.elim h1 h2), if_neg (by exact h2)]

lemma rowd_le (L : Lev) (a bb e i j : ℕ) : rowd L a bb e i j ≤ 2 ^ 121 := by
  unfold rowd
  dsimp only
  split_ifs <;> exact cut_le _

lemma rowd_ge (h : LevOK L α β) {a bb e i j : ℕ} (a0 : 36 ≤ a) (a1 : a ≤ 44) (hb : bb ≤ 8) (he : e < 2)
    (hp : 2 * i + e ≤ 800) : Real.exp (fE α β a (bb - 4) (2 * i + e) (2 * j + e)) * 2 ^ 36 ≤ rowd L a bb e i (min j 23) := by
  have c := fun n hn => h.cst (show a < 45 by omega) (show bb < 9 by omega) he n hn
  have a0' : (36 : ℝ) ≤ a := by exact_mod_cast a0
  have a1' : (a : ℝ) ≤ 44 := by exact_mod_cast a1
  have b0' : (0 : ℝ) ≤ bb := Nat.cast_nonneg _
  have b1' : (bb : ℝ) ≤ 8 := by exact_mod_cast hb
  have p0 : (0 : ℝ) ≤ 2 * i + e := by positivity
  have p1 : (2 * i + e : ℝ) ≤ 800 := by exact_mod_cast hp
  have hαβ : α ≤ β := by nlinarith [h.fall, h.pos]
  have pk := fE_peak h.pos hαβ (show ((bb : ℝ) - 4) ^ 2 ≤ (a : ℝ) ^ 2 by nlinarith) (2 * i + e) (2 * j + e)
  have h55 : fE α β a (bb - 4) (2 * i + e) (2 * j + e) ≤ 55 := by
    have : (a * (2 * i + e) : ℝ) ^ 2 ≤ (44 * 800) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul a1' p1 p0 (by norm_num)) 2
    nlinarith [h.top, mul_le_mul_of_nonneg_left this h.pos]
  have hv : ∀ j : ℕ, UB (quad (quad (cst L a bb e 0) (cst L a bb e 1) (cst L a bb e 2) i)
      (geo (cst L a bb e 3) (cst L a bb e 4) i) (cst L a bb e 5) j) (fE α β a (bb - 4) (2 * i + e) (2 * j + e)) := fun j =>
    ((((c 0 (by omega)).quad (c 1 (by omega)) (c 2 (by omega)) i).quad ((c 3 (by omega)).geo (c 4 (by omega)) i)
      (c 5 (by omega)) j)).congr (by simp only [cM, fE]; push_cast; ring)
  unfold rowd
  dsimp only
  rw [h.J, h.r0]
  split_ifs with hc
  · rcases lt_or_ge j 23 with hj | hj
    · rw [min_eq_left hj.le]; exact cut_ge (hv j) le_rfl h55
    · rw [min_eq_right hj] at hc ⊢
      have hc' : (10 + 4 * (2 * i + e) : ℝ) ≤ a * (2 * 23 + e) + bb * (2 * i + e) := by
        exact_mod_cast hc.resolve_left (lt_irrefl _)
      have hj' : (23 : ℝ) ≤ j := by exact_mod_cast hj
      exact cut_ge (hv 23) (fE_fall h a0' (by linarith) (by linarith) p0 p1 (by push_cast; linarith)
        (by push_cast; linarith)) h55
  · have c4 := fun n hn => h.cst (bb := 4) (show a < 45 by omega) (by omega) he n hn
    exact cut_ge (((c4 6 (by omega)).quad (c4 7 (by omega)) (c4 8 (by omega)) i).congr
      (b := α * (a * (2 * i + e)) ^ 2) (by simp only [cM]; push_cast; ring)) pk h55

lemma seg_eq (L : Lev) (e i : ℕ) (l : List (ℕ × ℕ × ℕ)) : seg L e i l =
    ∑ j ∈ range (L.J + 1), (l.map fun x => x.1 * rowd L x.2.1 x.2.2 e i j).sum * (2 ^ 224) ^ j := by
  induction l with
  | nil => simp [seg]
  | cons x l ih =>
    have : seg L e i (x :: l) = seg L e i l + x.1 * row L x.2.1 x.2.2 e i := rfl
    rw [this, ih, row_eq, mul_sum, ← sum_add_distrib]
    generalize (2 ^ 224 : ℕ) = B
    exact sum_congr rfl fun j _ => by rw [List.map_cons, List.sum_cons]; ring

lemma pairs_ok : ∀ k < 5, ((pairs k).map Prod.fst).sum = 16 ∧ ∀ x ∈ pairs k, 36 ≤ x.2.1 ∧ x.2.1 ≤ 44 ∧ x.2.2 ≤ 8 := by
  decide

noncomputable def low (α β : ℝ) (k p q : ℕ) : ℝ :=
  ((pairs k).map fun x => (x.1 : ℝ) * Real.exp (fE α β x.2.1 (x.2.2 - 4) p q)).sum

structure TabOK (tb : List (List ℕ)) (α β : ℝ) : Prop where
  sh : ∀ p ≤ 800, ent tb p % 128 ≤ 81
  ge : ∀ p ≤ 800, ∀ q, q % 2 = p % 2 → ∀ k < 5, low α β k p q * 2 ^ 36 ≤ md (ent tb p) (24 * k + min (q / 2) 23)

theorem tabOK (h : LevOK L α β) {tb : List (List ℕ)} (ok : ∀ p ≤ 800, okAt L tb p = true) : TabOK tb α β := by
  have ok' : ∀ p ≤ 800, ent tb p % 128 ≤ 81 ∧ ∀ k < 5, ∀ j < 24,
      seg L (p % 2) (p / 2) (pairs k) >>> (224 * j) % 2 ^ 224 ≤ md (ent tb p) (24 * k + j) := fun p hp => by
    have := ok p hp
    unfold okAt at this
    rw [force_eq, force_eq, Bool.and_eq_true, allTo_iff] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, fun k hk j hj => Nat.le_of_ble_eq_true ((allTo_iff _ _).1 (this.2 k hk) j hj)⟩
  refine ⟨fun p hp => (ok' p hp).1, fun p hp q hq k hk => ?_⟩
  have h1 := (ok' p hp).2 k hk (min (q / 2) 23) (by omega)
  obtain ⟨s16, hr⟩ := pairs_ok k hk
  have hd : ∀ j, ((pairs k).map fun x => x.1 * rowd L x.2.1 x.2.2 (p % 2) (p / 2) j).sum ≤ 16 * 2 ^ 121 := fun j => by
    rw [← s16, ← List.sum_map_mul_right]
    exact List.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (rowd_le _ _ _ _ _ _)
  rw [seg_eq, h.J, Nat.shiftRight_eq_div_pow, pow_mul, digit_eq _ ((sum_le_card_nsmul _ _ _ fun j _ => hd j).trans_lt
    (by norm_num)) (by omega)] at h1
  refine le_trans ?_ (Nat.cast_le.2 h1)
  rw [low, ← List.sum_map_mul_right, Nat.cast_list_sum, List.map_map]
  refine List.sum_le_sum fun x hx => ?_
  have := rowd_ge h (hr x hx).1 (hr x hx).2.1 (hr x hx).2.2 (e := p % 2) (i := p / 2) (j := q / 2) (by omega) (by omega)
  have e1 : (2 * (p / 2 : ℕ) + (p % 2 : ℕ) : ℝ) = p := by exact_mod_cast Nat.div_add_mod p 2
  have e2 : (2 * (q / 2 : ℕ) + (p % 2 : ℕ) : ℝ) = q := by rw [← hq]; exact_mod_cast Nat.div_add_mod q 2
  rw [e1, e2] at this
  simp only [Function.comp, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

lemma allFrom_at {k : ℕ → Bool} {lo n : ℕ} (h : allTo (fun i => force (Nat.add lo i) k) n = true) {p : ℕ} (h1 : lo ≤ p)
    (h2 : p < lo + n) : k p = true := by
  have := (allTo_iff (fun i => force (Nat.add lo i) k) n).1 h (p - lo) (by omega)
  rwa [show Nat.add lo (p - lo) = p from Nat.add_sub_cancel' h1] at this
lemma okFrom_at {tb : List (List ℕ)} {lo n : ℕ} (h : okFrom L tb lo n = true) {p : ℕ} (h1 : lo ≤ p) (h2 : p < lo + n) :
    okAt L tb p = true := allFrom_at (k := okAt L tb) h h1 h2

lemma stacked_eq (d a : ℕ) : stacked d a = d + a <<< 224 := by
  rw [stacked, Nat.shiftLeft_eq, Nat.pow_eq]
  generalize 2 ^ 224 = B
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.mul_add]
  omega

lemma unp_eq (n x : ℕ) : unp n x = ∑ i ∈ range n, (x >>> (40 * i) % 2 ^ 40) * (2 ^ 224) ^ i := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : unp (n + 1) x = x % 2 ^ 40 + unp n (x >>> 40) <<< 224 := stacked_eq _ _
    rw [e, ih, sum_range_succ', Nat.shiftLeft_eq, sum_mul, add_comm]
    generalize (2 ^ 224 : ℕ) = B
    simp only [← Nat.shiftRight_add, pow_succ, mul_assoc, pow_zero, mul_one, mul_zero, Nat.shiftRight_zero, mul_add,
      add_comm 40]

lemma blk_eq (tb : List (List ℕ)) (p : ℕ) : blk tb p = ∑ n ∈ range 120, md (ent tb p) n * (2 ^ 224) ^ n := by
  have e : blk tb p = unp 120 (ent tb p >>> 7) <<< (ent tb p % 128) := rfl
  have e2 : ∀ n, md (ent tb p) n = (ent tb p >>> (7 + 40 * n) % 2 ^ 40) <<< (ent tb p % 128) := fun _ => rfl
  rw [e, unp_eq, Nat.shiftLeft_eq, sum_mul]
  generalize (2 ^ 224 : ℕ) = B
  exact sum_congr rfl fun n _ => by rw [e2, Nat.shiftLeft_eq, Nat.shiftRight_add]; ring

lemma md_le {x : ℕ} (h : x % 128 ≤ 81) (n : ℕ) : md x n ≤ 2 ^ 121 := by
  have e2 : md x n = (x >>> (7 + 40 * n) % 2 ^ 40) <<< (x % 128) := rfl
  rw [e2, Nat.shiftLeft_eq, show 121 = 40 + 81 from rfl, pow_add]
  exact Nat.mul_le_mul (Nat.mod_lt _ (by positivity)).le (Nat.pow_le_pow_right (by norm_num) h)

noncomputable def cf (tb : List (List ℕ)) (p q i : ℕ) : ℕ :=
  ∑ n ∈ range 120 with n + (23 - q / 2) = i, md (ent tb p) n

lemma cf_sum (tb : List (List ℕ)) (p q B : ℕ) :
    ∑ i ∈ range 143, cf tb p q i * B ^ i = (∑ n ∈ range 120, md (ent tb p) n * B ^ n) * B ^ (23 - q / 2) := by
  rw [sum_mul, ← sum_fiberwise_of_maps_to (s := range 120) (t := range 143) (g := fun n => n + (23 - q / 2))
    fun n hn => mem_range.2 (by have := mem_range.1 hn; omega)]
  refine sum_congr rfl fun i _ => ?_
  rw [cf, sum_mul]
  exact sum_congr rfl fun n hn => by rw [← (mem_filter.1 hn).2, pow_add, mul_assoc]

lemma blk_hist (tb : List (List ℕ)) (p q : ℕ) : blk tb p * hist q = ∑ i ∈ range 143, cf tb p q i * (2 ^ 224) ^ i := by
  have e : hist q = 1 <<< (224 * (23 - q / 2)) := rfl
  rw [cf_sum, blk_eq, e, Nat.shiftLeft_eq, one_mul, pow_mul]

noncomputable def sg2 {M : Type} [AddCommMonoid M] (l l' : List ℕ) (F : ℤ → ℤ → M) (x y : ℤ) : M :=
  sg l (fun p => sg l' (F p) y) x

lemma sg2_mul (l l' : List ℕ) (φ ψ : ℤ → ℕ) (x y : ℤ) : sg2 l l' (fun p q => φ p * ψ q) x y = sg l φ x * sg l' ψ y := by
  have e : ∀ p, sg l' (fun q => φ p * ψ q) y = φ p * sg l' ψ y := fun p => sg_map (AddMonoidHom.mulLeft (φ p)) l' ψ y
  simp only [sg2, e]
  exact sg_map (AddMonoidHom.mulRight (sg l' ψ y)) l φ x

lemma sg2_blk (tb : List (List ℕ)) (l l' : List ℕ) (x y : ℤ) :
    sg l (fun p => blk tb p.natAbs) x * sg l' (fun q => hist q.natAbs) y =
      ∑ i ∈ range 143, sg2 l l' (fun p q => cf tb p.natAbs q.natAbs i) x y * (2 ^ 224) ^ i := by
  rw [← sg2_mul]
  simp only [blk_hist, sg2, sg_sum]
  generalize (2 ^ 224 : ℕ) = B
  refine sum_congr rfl fun i _ => ?_
  have e : ∀ p : ℤ, sg l' (fun q => cf tb p.natAbs q.natAbs i * B ^ i) y = sg l' (fun q => cf tb p.natAbs q.natAbs i) y * B ^ i :=
    fun p => sg_map (AddMonoidHom.mulRight (B ^ i)) l' _ y
  simp only [e]
  exact sg_map (AddMonoidHom.mulRight (B ^ i)) l _ x

variable {tb : List (List ℕ)}

lemma sg2_tot (h : TabOK tb α β) {l l' : List ℕ} {x : ℤ} (y : ℤ) (hs : |x| + l.sum ≤ 800) :
    ∑ i ∈ range 143, sg2 l l' (fun p q => cf tb p.natAbs q.natAbs i) x y ≤ 2 ^ (l.length + l'.length) * (120 * 2 ^ 121) := by
  simp only [sg2, ← sg_sum]
  refine (sg_mono l x (ψ := fun _ => 2 ^ l'.length • (120 * 2 ^ 121)) fun p hp _ => ?_).trans (by
    rw [sg_const, smul_eq_mul, smul_eq_mul, pow_add, mul_assoc])
  rw [← sg_const l' _ y]
  refine sg_mono l' y fun q _ _ => ?_
  have := cf_sum tb p.natAbs q.natAbs 1
  simp only [one_pow, mul_one] at this
  rw [this]
  have hp' : p.natAbs ≤ 800 := by have := abs_sub_abs_le_abs_sub p x; rw [Int.abs_eq_natAbs p] at this; omega
  exact (sum_le_card_nsmul _ _ _ fun n _ => md_le (h.sh _ hp') n).trans (by simp)

lemma sg2_low (h : TabOK tb α β) {l l' : List ℕ} {x y : ℤ} (hs : |x| + l.sum ≤ 800) (hp : (x + l.sum + y + l'.sum) % 2 = 0)
    {k : ℕ} (hk : k < 5) : sg2 l l' (fun p q => low α β k p.natAbs q.natAbs) x y * 2 ^ 36 ≤
      (sg2 l l' (fun p q => cf tb p.natAbs q.natAbs (24 * k + 23)) x y : ℕ) := by
  have e1 : ∀ (l : List ℕ) (φ : ℤ → ℝ) x, sg l φ x * 2 ^ 36 = sg l (fun y => φ y * 2 ^ 36) x := fun l φ x =>
    (sg_map (AddMonoidHom.mulRight (2 ^ 36 : ℝ)) l φ x).symm
  have e2 : ∀ (l : List ℕ) (φ : ℤ → ℕ) x, ((sg l φ x : ℕ) : ℝ) = sg l (fun y => (φ y : ℝ)) x := fun l φ x =>
    (sg_map (Nat.castAddMonoidHom ℝ) l φ x).symm
  simp only [sg2, e1, e2]
  refine sg_mono l x fun p h1 h2 => sg_mono l' y fun q _ h4 => ?_
  have hp' : p.natAbs ≤ 800 := by have := abs_sub_abs_le_abs_sub p x; rw [Int.abs_eq_natAbs p] at this; omega
  refine (h.ge _ hp' q.natAbs (by omega) k hk).trans (Nat.cast_le.2 ?_)
  exact single_le_sum (f := fun n => md (ent tb p.natAbs) n) (fun _ _ => Nat.zero_le _)
    (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)

theorem dig_ge (h : TabOK tb α β) (T : Typ) (k1 k2 k3 k4 : ℕ) {l l' : List ℕ} (hl : l = pat T k1 k2 k3 k4)
    (hl' : l' = pat T (T.n1 - k1) (T.n2 - k2) (T.n3 - k3) (T.n4 - k4)) (hs : l.sum ≤ 778) (hp : (l.sum + l'.sum) % 2 = 0)
    (hn : l.length + l'.length ≤ 93) {k : ℕ} (hk : k < 5) :
    (sg2 l l' (fun p q => low α β k p.natAbs q.natAbs) 22 0 + sg2 l l' (fun p q => low α β k p.natAbs q.natAbs) 0 22) *
      2 ^ 36 ≤ dig (prod tb T k1 k2 k3 k4) k := by
  have e : prod tb T k1 k2 k3 k4 = ∑ i ∈ range 143, (sg2 l l' (fun p q => cf tb p.natAbs q.natAbs i) 22 0 +
      sg2 l l' (fun p q => cf tb p.natAbs q.natAbs i) 0 22) * (2 ^ 224) ^ i := by
    simp only [add_mul, sum_add_distrib, ← sg2_blk, hl, hl', ← tr4_eq]
    rfl
  have e2 : dig (prod tb T k1 k2 k3 k4) k = prod tb T k1 k2 k3 k4 >>> (224 * (24 * k + 23)) % 2 ^ 224 := rfl
  have t1 := sg2_tot h (l := l) (l' := l') (x := 22) 0 (by rw [abs_of_nonneg (by norm_num)]; omega)
  have t2 := sg2_tot h (l := l) (l' := l') (x := 0) 22 (by rw [abs_zero]; omega)
  have t3 : 2 ^ (l.length + l'.length) * (120 * 2 ^ 121) ≤ 2 ^ 93 * (120 * 2 ^ 121) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hn)
  rw [e2, e, Nat.shiftRight_eq_div_pow, pow_mul, digit_eq _ (by
    rw [sum_add_distrib]; exact (Nat.add_le_add (t1.trans t3) (t2.trans t3)).trans_lt (by norm_num)) (by omega),
    add_mul, Nat.cast_add]
  exact add_le_add (sg2_low h (by rw [abs_of_nonneg (by norm_num)]; omega) (by omega) hk)
    (sg2_low h (by rw [abs_zero]; omega) (by omega) hk)

end MoulinTracked.Proof.Lines18.Kern
