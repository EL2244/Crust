import MoulinTracked.Proof.Lines35.KernLine

open Finset
open scoped Classical

set_option exponentiation.threshold 500

namespace MoulinTracked.Proof.Lines35.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.High

lemma summand_not (w x κ : ℝ) (f : ℕ) (a : Fin H) (ζ : Fin 93 → Bool) :
    summand w x κ f a (fun k => !ζ k) = summand w x κ f a ζ := by
  have s : ∀ k, sgn (fun k => !ζ k) k = -sgn ζ k := fun k => by unfold sgn; cases h : ζ k <;> simp [h]
  have h1 : DeltaW (nHat x) a (fun k => !ζ k) = DeltaW (nHat x) a ζ := sum_congr rfl fun T _ => by
    rcases Nat.even_or_odd T.card with h | h
    · simp only [chiT, s, prod_neg, h.neg_one_pow, one_mul]
    · have z : nT (24 / 25) a T = 0 := (nT_hasSum (by norm_num) (by norm_num) a T).unique (by
        simp only [lc_odd _ _ _ h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; exact hasSum_zero)
      simp [nHat, z, lc_odd _ _ _ h]
  have h2 : corr a (fun k => !ζ k) = -corr a ζ := by
    unfold corr
    rw [← neg_div, ← sum_neg_distrib]
    exact congrArg (· / (5981 : ℝ)) (sum_congr rfl fun k _ => by rw [s]; split_ifs <;> ring)
  rw [summand, summand, h1, h2, neg_sq]

lemma force_eq' {γ : Type} (n : ℕ) (k : ℕ → γ) : force n k = k n := (rfl)
lemma mul_eq' (a b : ℕ) : Nat.mul a b = a * b := (rfl)
lemma add_eq' (a b : ℕ) : Nat.add a b = a + b := (rfl)
lemma sub_eq' (a b : ℕ) : Nat.sub a b = a - b := (rfl)

lemma c_k0 : ∀ k < 5, (univ.filter fun ζ => k0 ζ = k).card = Nat.choose 4 k := by decide +kernel

variable {T : Typ} {n5 : ℕ} {a : Fin H} {tb : List (List ℕ)} {cn : ℕ} {S : Sett} {w x κ : ℝ}

lemma low_sum_le (h : TypOK T (lineType a) n5) (ht : TabOK tb al be) (hc : (√(1 - (24 / 25) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn)
    (hS : SettOK S T w x κ) (ζ : Fin 89 → Bool) : (∑ ζl : Fin 4 → Bool, summand w x κ S.f a (Fin.append ζl ζ)) * (2 ^ 64) ^ S.f ≤
      term tb cn T S (kc a ζ T.w1) (kc a ζ T.w2) (kc a ζ T.w3) (kc a ζ T.w4) := by
  rw [sum_mul]
  refine (sum_le_sum fun ζl _ => summand_le h ht hc hS ζl ζ rfl rfl rfl rfl).trans (le_of_eq ?_)
  unfold term
  simp only [force_eq', sumTo_eq, mul_eq']
  rw [Zero.sum_fiber k0 k0_lt fun k => ((one S _ (khi tb cn T _ _ _ _ k) (pf T S _ _ _ k) : ℕ) : ℝ), Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [c_k0 k (mem_range.1 hk), ← bin_eq (Nat.lt_succ_iff.1 (mem_range.1 hk)), ← Nat.cast_mul]

def fold (h1 k : ℕ) : ℝ := if k < h1 then 2 else if k = h1 then 1 else 0

lemma part_eq (tb : List (List ℕ)) (cn : ℕ) (T : Typ) (S : Sett) {k1 : ℕ} (hk : k1 ≤ T.n1) : (part tb cn T S k1 : ℝ) =
    T.n1.choose k1 * ∑ k2 ∈ range (T.n2 + 1), (T.n2.choose k2 : ℝ) * ∑ k3 ∈ range (T.n3 + 1), (T.n3.choose k3 : ℝ) *
      ∑ k4 ∈ range (T.n4 + 1), (T.n4.choose k4 : ℝ) * term tb cn T S k1 k2 k3 k4 := by
  have m : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  have m' : ∀ a, Nat.add a 1 = a + 1 := fun _ => rfl
  have b : ∀ {n k}, k ∈ range (n + 1) → bin n k = n.choose k := fun h => bin_eq (Nat.lt_succ_iff.1 (mem_range.1 h))
  simp only [part, sumTo_eq, m, m', bin_eq hk, Nat.cast_mul, Nat.cast_sum]
  refine congrArg _ (sum_congr rfl fun k2 h2 => ?_)
  rw [b h2]
  refine congrArg _ (sum_congr rfl fun k3 h3 => ?_)
  rw [b h3]
  exact congrArg _ (sum_congr rfl fun k4 h4 => by rw [b h4])

theorem sum_le_parts (h : TypOK T (lineType a) n5) (ht : TabOK tb al be)
    (hc : (√(1 - (24 / 25) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn) (hS : SettOK S T w x κ) {h1 : ℕ} (hn : T.n1 = 2 * h1) :
    (∑ ζ, summand w x κ S.f a ζ) * (2 ^ 64) ^ S.f ≤
      2 ^ n5 * (2 * ∑ k ∈ range h1, (part tb cn T S k : ℝ) + part tb cn T S h1) := by
  set g : (Fin 89 → Bool) → ℝ := fun ζ => ∑ ζl : Fin 4 → Bool, summand w x κ S.f a (Fin.append ζl ζ) with hg
  let nt : ∀ n, (Fin n → Bool) ≃ (Fin n → Bool) := fun n =>
    ⟨fun ζ k => !ζ k, fun ζ k => !ζ k, fun ζ => by simp, fun ζ => by simp⟩
  have g1 : ∀ ζ, g (nt 89 ζ) = g ζ := fun ζ => by
    rw [hg]
    dsimp only
    rw [← (nt 4).sum_comp]
    refine sum_congr rfl fun ζl _ => (congrArg _ (funext fun k => ?_)).trans (summand_not w x κ S.f a (Fin.append ζl ζ))
    refine Fin.addCases (m := 4) (n := 89) (fun i => ?_) (fun i => ?_) k <;> simp [nt]
  have g2 : ∀ ζ, fold h1 (kc a (nt 89 ζ) T.w1) + fold h1 (kc a ζ T.w1) = 2 := fun ζ => by
    have e1 := (h.split ζ).2.2.2
    have e2 : kc a (nt 89 ζ) T.w1 = (side (wl a) ζ false).count T.w1 := by
      have c : ∀ l : List ℕ, l.count T.w1 = (l.map fun v => if v = T.w1 then 1 else 0).sum := fun l => by
        induction l with
        | nil => rfl
        | cons v l ih => simp only [List.count_cons, List.map_cons, List.sum_cons, ih, beq_iff_eq, add_comm]
      rw [kc, c, c, side_map, side_map]
      exact sum_congr rfl fun k _ => by cases hk : ζ k <;> simp [nt, hk]
    unfold fold
    split_ifs <;> first | omega | norm_num
  have g3 : ∑ ζ, g ζ = ∑ ζ, fold h1 (kc a ζ T.w1) * g ζ := by
    have e := (nt 89).sum_comp fun ζ => fold h1 (kc a ζ T.w1) * g ζ
    simp only [g1] at e
    have e' : ∑ ζ, fold h1 (kc a (nt 89 ζ) T.w1) * g ζ + ∑ ζ, fold h1 (kc a ζ T.w1) * g ζ = 2 * ∑ ζ, g ζ := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun ζ _ => by rw [← add_mul, g2]
    linarith
  have f0 : ∀ k, 0 ≤ fold h1 k := fun k => by unfold fold; split_ifs <;> norm_num
  rw [← (Fin.appendEquiv 4 89).sum_comp, Fintype.sum_prod_type_right, show ∑ ζ, ∑ ζl, summand w x κ S.f a
    (Fin.appendEquiv 4 89 (ζl, ζ)) = ∑ ζ, g ζ from rfl, g3, sum_mul]
  refine (sum_le_sum fun ζ _ => (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (low_sum_le h ht hc hS ζ) (f0 _))).trans
    (le_of_eq ?_)
  have hb := sum_bs (wl a) (fun c => fold h1 (c T.w1) * term tb cn T S (c T.w1) (c T.w2) (c T.w3) (c T.w4)) 0
  simp only [zero_add] at hb
  have hd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := hd
  refine hb.trans ((bs_perm h.perm' _ _).trans ?_)
  simp only [bs_append, bs_rep, Pi.add_apply, Pi.single_apply, if_true, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1,
    Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm b1, Ne.symm b2, Ne.symm c1, if_false, add_zero, zero_add, Pi.zero_apply,
    ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have e : ∑ k ∈ range (T.n1 + 1), fold h1 k * (part tb cn T S k : ℝ) =
      2 * ∑ k ∈ range h1, (part tb cn T S k : ℝ) + part tb cn T S h1 := by
    rw [hn, show 2 * h1 + 1 = h1 + 1 + h1 by ring, sum_range_add, sum_range_succ, mul_sum,
      sum_eq_zero (s := range h1) (f := fun x => fold h1 (h1 + 1 + x) * _) fun k _ => by
        rw [fold, if_neg (by omega), if_neg (by omega), zero_mul]]
    rw [add_zero, fold, if_neg (lt_irrefl _), if_pos rfl, one_mul]
    exact congrArg (· + _) (sum_congr rfl fun k hk => by rw [fold, if_pos (mem_range.1 hk)])
  rw [Nat.cast_sum, ← e, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [part_eq tb cn T S (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  push_cast
  ring

lemma blt_shr {x s m : ℕ} (h : Nat.blt (Nat.shiftRight x s) m = true) : x ≤ m * 2 ^ s := by
  have h1 : x >>> s + 1 ≤ m := Nat.le_of_ble_eq_true h
  rw [Nat.shiftRight_eq_div_pow] at h1
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ _ (by positivity)).le.trans (Nat.mul_le_mul_left _ h1)

lemma chk_le {lo n m : ℕ} (h : chk tb cn T S lo n m = true) :
    ∑ k ∈ Ico lo (lo + n), part tb cn T S k ≤ m * 2 ^ (64 * S.f + (T.N + 4) - 60) := by
  unfold chk at h
  have h1 := blt_shr h
  simp only [force_eq', sumTo_eq, mul_eq', add_eq', sub_eq'] at h1
  rwa [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

def cover : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], lo, hi => lo == hi
  | x :: l, lo, hi => x.1 == lo && cover l (lo + x.2.1) hi

lemma cover_le (l : List (ℕ × ℕ × ℕ)) (hl : ∀ x ∈ l, chk tb cn T S x.1 x.2.1 x.2.2 = true) {lo hi : ℕ} (h : cover l lo hi = true) :
    lo ≤ hi ∧ ∑ k ∈ Ico lo hi, part tb cn T S k ≤ (l.map fun x => x.2.2).sum * 2 ^ (64 * S.f + (T.N + 4) - 60) := by
  induction l generalizing lo with
  | nil => obtain rfl : lo = hi := by simpa [cover] using h
           simp
  | cons x l ih =>
    simp only [cover, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨i1, i2⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h.2
    have := chk_le (hl x List.mem_cons_self)
    rw [h.1] at this
    refine ⟨by omega, ?_⟩
    rw [← sum_Ico_consecutive _ (Nat.le_add_right lo x.2.1) i1, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add this i2

lemma exp_ge {y Φ : ℚ} (h : -1 ≤ Φ ∧ Φ ≤ 1 ∧ y ≤ 1 + Φ + Φ ^ 2 / 2 + Φ ^ 3 / 6 + Φ ^ 4 / 24 - |Φ| ^ 5 * (6 / 600)) :
    (y : ℝ) ≤ Real.exp Φ := by
  have h1 : |(Φ : ℝ)| ≤ 1 := by exact_mod_cast abs_le.2 ⟨h.1, h.2.1⟩
  have h2 := (abs_le.1 (Real.exp_bound h1 (n := 5) (by norm_num))).1
  have h3 := (Rat.cast_le (K := ℝ)).2 h.2.2
  simp only [sum_range_succ, Nat.factorial] at h2
  push_cast at h2 h3
  norm_num at h2 h3 ⊢
  linarith

theorem line_le (h : TypOK T (lineType a) n5) (ht : TabOK tb al be) (hc : (√(1 - (24 / 25) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn)
    (hS : SettOK S T w x κ) (hf : 0 < S.f) {h1 : ℕ} (hn : T.n1 = 2 * h1) (l : List (ℕ × ℕ × ℕ))
    (hl : ∀ x ∈ l, chk tb cn T S x.1 x.2.1 x.2.2 = true) (hv : cover l 0 h1 = true) {m : ℕ} (hm : chk tb cn T S h1 1 m = true)
    {Φ : ℚ} (hΦ : -1 ≤ Φ ∧ Φ ≤ 1 ∧ ((2 * (l.map fun x => x.2.2).sum + m : ℕ) : ℚ) / 2 ^ 60 ≤
      1 + Φ + Φ ^ 2 / 2 + Φ ^ 3 / 6 + Φ ^ 4 / 24 - |Φ| ^ 5 * (6 / 600)) : avg (summand w x κ S.f a) ≤ Real.exp Φ := by
  have h2 := (cover_le l hl hv).2
  have h3 := chk_le hm
  rw [Nat.Ico_succ_singleton, sum_singleton] at h3
  rw [← range_eq_Ico] at h2
  generalize (l.map fun x => x.2.2).sum = M at h2 hΦ
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h3' := (Nat.cast_le (α := ℝ)).2 h3
  have h4 := sum_le_parts h ht hc hS hn
  have e : (2 : ℝ) ^ n5 * 2 ^ (64 * S.f + (T.N + 4) - 60) * 2 ^ 60 = 2 ^ 93 * (2 ^ 64) ^ S.f := by
    have := h.num.1
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  refine le_trans ?_ (exp_ge hΦ)
  rw [avg, Fintype.card_fin]
  push_cast at h2' h3' ⊢
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_right (a := ((2 : ℝ) ^ 64) ^ S.f) ?_ (by positivity)
  rw [mul_right_comm, mul_assoc _ (2 ^ 93 : ℝ), ← e]
  refine (mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h2' zero_le_two) h3') (by positivity))) (by positivity)).trans_eq (by
      generalize (2 : ℝ) ^ (64 * S.f + (T.N + 4) - 60) = B; ring)

lemma exp_le {q : ℚ} (h : |q| ≤ 1) : Real.exp q ≤ ((∑ m ∈ range 12, q ^ m / m.factorial + |q| ^ 12 * (13 / (479001600 * 12)) : ℚ) : ℝ) := by
  have h2 := (abs_le.1 (Real.exp_bound (x := q) (by exact_mod_cast h) (n := 12) (by norm_num))).2
  rw [show Nat.factorial 12 = 479001600 from rfl] at h2
  push_cast at h2 ⊢
  linarith

lemma ub_of {x : ℕ} {q : ℚ} {r : ℝ} (hr : r = q)
    (h : |q| ≤ 1 ∧ (∑ m ∈ range 12, q ^ m / m.factorial + |q| ^ 12 * (13 / (479001600 * 12))) * 2 ^ 320 ≤ x) : UB x r := by
  have := (Rat.cast_le (K := ℝ)).2 h.2
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at this
  exact hr ▸ (mul_le_mul_of_nonneg_right (exp_le h.1) (by positivity)).trans this

def SettQ (S : Sett) (T : Typ) (w x κ : ℚ) : Prop :=
  (0 < S.ad ∧ 0 < S.kd) ∧ w * x ^ 4 = S.an / S.ad ∧ κ = S.kn / S.kd ∧ |κ * (agr T 4 T.n1 T.n2 T.n3 T.n4 / 5981 ^ 2)| ≤ 1 ∧
  (∑ m ∈ range 12, (κ * ((agr T 4 T.n1 T.n2 T.n3 T.n4 : ℚ) / 5981 ^ 2)) ^ m / (m.factorial : ℚ) +
    |κ * ((agr T 4 T.n1 T.n2 T.n3 T.n4 : ℚ) / 5981 ^ 2)| ^ 12 * (13 / (479001600 * 12))) * 2 ^ 64 ≤ (S.eu : ℚ) ∧
  S.lo ≤ w * x ^ 4 * 2 ^ 64 ∧ ((S.pd = 0 ∧ x = 1 ∧ (w * (1 + 980 / 2 ^ 40) - 1) * 2 ^ 64 ≤ S.low) ∨ (0 < S.pd ∧
    w * ((x - x ^ 4) * (24 / 25)) / 10300888 * S.pd = S.c1 ∧
    w * ((x ^ 2 - x ^ 4) * (24 / 25) ^ 2) / (2 * 10300888 ^ 2) * S.pd = S.c2 ∧
    w * ((x ^ 3 - x ^ 4) * (24 / 25) ^ 3) / (6 * 10300888 ^ 3) * S.pd = S.c3 ∧ w * x ^ 4 * (1 + 980 / 2 ^ 40) * 2 ^ 64 ≤ S.low))

instance (S : Sett) (T : Typ) (w x κ : ℚ) : Decidable (SettQ S T w x κ) := by unfold SettQ; infer_instance

lemma settOK {w' x' κ' : ℝ} {w x κ : ℚ} (hw : w' = w) (hx : x' = x) (hκ : κ' = κ) (h : SettQ S T w x κ) :
    SettOK S T w' x' κ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst hw hx hκ
  refine ⟨h1, ?_, ?_, ?_, by exact_mod_cast h6, h7.imp (fun h => ⟨h.1, by exact_mod_cast h.2.1, ?_⟩)
    fun h => ⟨h.1, ?_, ?_, ?_, ?_⟩⟩
  · simpa using congrArg (Rat.cast : ℚ → ℝ) h2
  · simpa using congrArg (Rat.cast : ℚ → ℝ) h3
  · have e := (Rat.cast_le (K := ℝ)).2 h5
    have e2 := exp_le h4
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at e
    refine le_trans (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) e2) (by positivity)) e
    push_cast; rfl
  · have := (Rat.cast_le (K := ℝ)).2 h.2.2; push_cast at this; exact this
  · have := congrArg (Rat.cast : ℚ → ℝ) h.2.1; push_cast at this; exact this
  · have := congrArg (Rat.cast : ℚ → ℝ) h.2.2.1; push_cast at this; exact this
  · have := congrArg (Rat.cast : ℚ → ℝ) h.2.2.2.1; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h.2.2.2.2; push_cast at this; exact this

end MoulinTracked.Proof.Lines35.Kern
