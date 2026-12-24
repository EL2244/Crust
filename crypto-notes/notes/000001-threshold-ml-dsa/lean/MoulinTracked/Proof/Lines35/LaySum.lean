import MoulinTracked.Proof.Lines35.KernSum
import MoulinTracked.Proof.Lines35.LayGeo
import MoulinTracked.Proof.Lines35.LayRun

open Finset
open scoped Classical

set_option exponentiation.threshold 500

namespace MoulinTracked.Proof.Lines35.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.High MoulinTracked.Proof.Lines35.Lay

variable {T : Typ} {n5 : ℕ} {a : Fin H} {tb : List (List ℕ)} {cn eu ed : ℕ} {S : Sett} {w x κ β : ℝ}

lemma wk_eq (n eu ed k : ℕ) : wk n eu ed k = eu ^ k * ed ^ (n - k) + ed ^ k * eu ^ (n - k) := rfl

lemma bin_two (n : ℕ) (X A B u d : ℝ) : ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
    (X * (A * (u ^ k * d ^ (n - k)) + B * (d ^ k * u ^ (n - k)))) = (u + d) ^ n * (X * (A + B)) := by
  have e1 := add_pow u d n
  have e2 := add_pow d u n
  rw [add_comm d] at e2
  calc _ = X * A * ∑ k ∈ range (n + 1), u ^ k * d ^ (n - k) * n.choose k +
        X * B * ∑ k ∈ range (n + 1), d ^ k * u ^ (n - k) * n.choose k := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
    _ = _ := by rw [← e1, ← e2]; ring

lemma partB_eq (tb : List (List ℕ)) (cn : ℕ) (T : Typ) (S : Sett) (eu ed : ℕ) {k1 : ℕ} (hk : k1 ≤ T.n1) :
    (partB tb cn T S eu ed k1 : ℝ) = T.n1.choose k1 * ∑ k2 ∈ range (T.n2 + 1), (T.n2.choose k2 : ℝ) *
      ∑ k3 ∈ range (T.n3 + 1), (T.n3.choose k3 : ℝ) * ∑ k4 ∈ range (T.n4 + 1), (T.n4.choose k4 : ℝ) *
        (term tb cn T S k1 k2 k3 k4 * wk T.N eu ed (k1 + k2 + k3 + k4)) := by
  have b : ∀ {n k}, k ∈ range (n + 1) → bin n k = n.choose k := fun h => bin_eq (Nat.lt_succ_iff.1 (mem_range.1 h))
  simp only [partB, force_eq', sumTo_eq, mul_eq', add_eq', bin_eq hk, Nat.cast_mul, Nat.cast_sum]
  refine congrArg _ (sum_congr rfl fun k2 h2 => ?_)
  rw [b h2]
  refine congrArg _ (sum_congr rfl fun k3 h3 => ?_)
  rw [b h3]
  exact congrArg _ (sum_congr rfl fun k4 h4 => by rw [b h4])

def fl (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨fun ζ k => !ζ k, fun ζ k => !ζ k, fun ζ => by simp, fun ζ => by simp⟩

lemma fold_sum (h : TypOK T (lineType a) n5) {h1 : ℕ} (hn : T.n1 = 2 * h1) {g : (Fin 89 → Bool) → ℝ}
    (g1 : ∀ ζ, g (fl _ ζ) = g ζ) : ∑ ζ, g ζ = ∑ ζ, fold h1 (kc a ζ T.w1) * g ζ := by
  have g2 : ∀ ζ, fold h1 (kc a (fl _ ζ) T.w1) + fold h1 (kc a ζ T.w1) = 2 := fun ζ => by
    have e1 := (h.split ζ).2.2.2
    have e2 : kc a (fl _ ζ) T.w1 = (side (wl a) ζ false).count T.w1 := by
      have c : ∀ l : List ℕ, l.count T.w1 = (l.map fun v => if v = T.w1 then 1 else 0).sum := fun l => by
        induction l with
        | nil => rfl
        | cons v l ih => simp only [List.count_cons, List.map_cons, List.sum_cons, ih, beq_iff_eq, add_comm]
      rw [kc, c, c, side_map, side_map]
      exact sum_congr rfl fun k _ => by cases hk : ζ k <;> simp [fl, hk]
    unfold fold
    split_ifs <;> first | omega | norm_num
  have e := (fl 89).sum_comp fun ζ => fold h1 (kc a ζ T.w1) * g ζ
  simp only [g1] at e
  have e' : ∑ ζ, fold h1 (kc a (fl _ ζ) T.w1) * g ζ + ∑ ζ, fold h1 (kc a ζ T.w1) * g ζ = 2 * ∑ ζ, g ζ := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun ζ _ => by rw [← add_mul, g2]
  linarith

noncomputable def oh (ζ : Fin 89 → Bool) : ℝ := ∑ k, sgn ζ k

lemma ol_append (ζl : Fin 4 → Bool) (ζ : Fin 89 → Bool) : ol (Fin.append ζl ζ) = oh ζ := by
  refine (Fin.sum_univ_add (a := 4) (b := 89) _).trans ?_
  simp only [gk, Fin.append_right, Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero,
    if_false, zero_mul, sum_const_zero, zero_add, one_mul, sgn, oh]

lemma oh_not (ζ : Fin 89 → Bool) : oh (fl _ ζ) = -oh ζ := by
  rw [oh, oh, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by unfold sgn; cases h : ζ k <;> simp [fl, h]

lemma oh_len (ζ : Fin 89 → Bool) : oh ζ = (side (wl a) ζ true).length - (side (wl a) ζ false).length := by
  have e : ∀ b, ((side (wl a) ζ b).length : ℝ) = ∑ x, if ζ x = b then (1 : ℝ) else 0 := fun b => by
    rw [← side_map (fun _ => (1 : ℝ)) b (wl a) ζ]; simp
  rw [e, e, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by unfold sgn; cases ζ k <;> simp

lemma tilt_le (hu : Real.exp β * 2 ^ 64 ≤ eu) (hd : Real.exp (-β) * 2 ^ 64 ≤ ed) (i j : ℕ) :
    Real.exp (β * (i - j)) * (2 ^ 64) ^ (i + j) ≤ (eu : ℝ) ^ i * ed ^ j := by
  rw [show β * (i - j) = i * β + j * -β by ring, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, pow_add, mul_mul_mul_comm,
    ← mul_pow, ← mul_pow]
  gcongr

theorem sum_le_partsB (h : TypOK T (lineType a) n5) (ht : TabOK tb al be)
    (hc : (√(1 - (24 / 25) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn) (hS : SettOK S T w x κ) (hu : Real.exp β * 2 ^ 64 ≤ eu)
    (hd : Real.exp (-β) * 2 ^ 64 ≤ ed) {h1 : ℕ} (hn : T.n1 = 2 * h1) :
    2 * (∑ ζ, summand w x κ S.f a ζ * Real.exp (β * ol ζ)) * ((2 ^ 64) ^ S.f * (2 ^ 64) ^ 89) ≤
      (eu + ed) ^ n5 * (2 * ∑ k ∈ range h1, (partB tb cn T S eu ed k : ℝ) + partB tb cn T S eu ed h1) := by
  set g : (Fin 89 → Bool) → ℝ := fun ζ => ∑ ζl : Fin 4 → Bool, summand w x κ S.f a (Fin.append ζl ζ) with hg
  have g1 : ∀ ζ, g (fl _ ζ) = g ζ := fun ζ => by
    rw [hg]
    dsimp only
    rw [← (fl 4).sum_comp]
    refine sum_congr rfl fun ζl _ => (congrArg _ (funext fun k => ?_)).trans (summand_not w x κ S.f a (Fin.append ζl ζ))
    refine Fin.addCases (m := 4) (n := 89) (fun i => ?_) (fun i => ?_) k <;> simp [fl]
  have e0 : 2 * ∑ ζ, summand w x κ S.f a ζ * Real.exp (β * ol ζ) =
      ∑ ζ, g ζ * (Real.exp (β * oh ζ) + Real.exp (β * -oh ζ)) := by
    have e1 : ∑ ζ, summand w x κ S.f a ζ * Real.exp (β * ol ζ) = ∑ ζ, g ζ * Real.exp (β * oh ζ) := by
      rw [← (Fin.appendEquiv 4 89).sum_comp, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun ζ _ => ?_
      rw [hg, sum_mul]
      exact sum_congr rfl fun ζl _ => congrArg (fun u => _ * Real.exp (β * u)) (ol_append ζl ζ)
    have e2 := (fl 89).sum_comp fun ζ => g ζ * Real.exp (β * oh ζ)
    simp only [g1, oh_not] at e2
    simp only [mul_add, sum_add_distrib, e1, e2, two_mul]
  have f0 : ∀ k, 0 ≤ fold h1 k := fun k => by unfold fold; split_ifs <;> norm_num
  let G : (ℕ → ℕ) → ℝ := fun c => fold h1 (c T.w1) * term tb cn T S (c T.w1) (c T.w2) (c T.w3) (c T.w4) *
    ((eu : ℝ) ^ (c T.w1 + c T.w2 + c T.w3 + c T.w4) * ed ^ (T.N - (c T.w1 + c T.w2 + c T.w3 + c T.w4)) * (eu ^ c 0 * ed ^ (n5 - c 0)) +
      (ed : ℝ) ^ (c T.w1 + c T.w2 + c T.w3 + c T.w4) * eu ^ (T.N - (c T.w1 + c T.w2 + c T.w3 + c T.w4)) * (ed ^ c 0 * eu ^ (n5 - c 0)))
  rw [e0, fold_sum h hn (g := fun ζ => g ζ * (Real.exp (β * oh ζ) + Real.exp (β * -oh ζ))) fun ζ => by
    rw [g1, oh_not, neg_neg, add_comm], sum_mul]
  refine (sum_le_sum (g := fun ζ => G (kc a ζ)) fun ζ _ => ?_).trans (le_of_eq ?_)
  · obtain ⟨⟨b1, b2, b3, b4, b5⟩, p1, p2, -⟩ := h.split ζ
    have l1 := p1.length_eq
    have l2 := side_len (wl a) ζ
    have l3 := h.num.1
    rw [List.length_append, (pat_sum _ _ _ _ _).2, List.length_replicate] at l1
    have lN := h.num.2.1
    have t1 := tilt_le hu hd (side (wl a) ζ true).length (side (wl a) ζ false).length
    have t2 := tilt_le hu hd (side (wl a) ζ false).length (side (wl a) ζ true).length
    rw [← oh_len, l2] at t1
    rw [← neg_sub, ← oh_len, add_comm, l2] at t2
    rw [l1, show (side (wl a) ζ false).length = T.N - (kc a ζ T.w1 + kc a ζ T.w2 + kc a ζ T.w3 + kc a ζ T.w4) +
      (n5 - kc a ζ 0) by omega, pow_add _ _ (kc a ζ 0), pow_add _ _ (n5 - kc a ζ 0)] at t1 t2
    have t3 := mul_le_mul (low_sum_le h ht hc hS ζ) (add_le_add t1 t2) (by positivity) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left t3 (f0 (kc a ζ T.w1))).trans (le_of_eq ?_))
    simp only [G]; ring
  have hb := sum_bs (wl a) G 0
  simp only [zero_add] at hb
  have hd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := hd
  refine hb.trans ((bs_perm h.perm' _ _).trans ?_)
  simp only [G, bs_append, bs_rep, Pi.add_apply, Pi.single_apply, if_true, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1,
    Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1,
    if_false, add_zero, zero_add, Pi.zero_apply, bin_two]
  have e : ∑ k ∈ range (T.n1 + 1), fold h1 k * (partB tb cn T S eu ed k : ℝ) =
      2 * ∑ k ∈ range h1, (partB tb cn T S eu ed k : ℝ) + partB tb cn T S eu ed h1 := by
    rw [hn, show 2 * h1 + 1 = h1 + 1 + h1 by ring, sum_range_add, sum_range_succ, mul_sum,
      sum_eq_zero (s := range h1) (f := fun x => fold h1 (h1 + 1 + x) * _) fun k _ => by
        rw [fold, if_neg (by omega), if_neg (by omega), zero_mul]]
    rw [add_zero, fold, if_neg (lt_irrefl _), if_pos rfl, one_mul]
    exact congrArg (· + _) (sum_congr rfl fun k hk => by rw [fold, if_pos (mem_range.1 hk)])
  rw [← e, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [partB_eq tb cn T S eu ed (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  simp only [mul_sum, wk_eq]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  push_cast
  ring

lemma chkB_le {lo n m : ℕ} (h : chkB tb cn T S eu ed lo n m = true) :
    ∑ k ∈ Ico lo (lo + n), partB tb cn T S eu ed k ≤ m * 2 ^ (64 * (S.f + T.N) + (T.N + 5) - 60) := by
  unfold chkB at h
  have h1 := blt_shr h
  simp only [force_eq', sumTo_eq, mul_eq', add_eq', sub_eq'] at h1
  rwa [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

lemma cover_gen {p : ℕ → ℕ} {B : ℕ} (l : List (ℕ × ℕ × ℕ)) (hl : ∀ x ∈ l, ∑ k ∈ Ico x.1 (x.1 + x.2.1), p k ≤ x.2.2 * B) {lo hi : ℕ}
    (h : cover l lo hi = true) : lo ≤ hi ∧ ∑ k ∈ Ico lo hi, p k ≤ (l.map fun x => x.2.2).sum * B := by
  induction l generalizing lo with
  | nil => obtain rfl : lo = hi := by simpa [cover] using h
           simp
  | cons x l ih =>
    simp only [cover, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨i1, i2⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h.2
    have := hl x List.mem_cons_self
    rw [h.1] at this
    refine ⟨by omega, ?_⟩
    rw [← sum_Ico_consecutive _ (Nat.le_add_right lo x.2.1) i1, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add this i2

def exLo (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 - |x| ^ 5 * (6 / 600)
def exHi (x : ℚ) : ℚ := ∑ m ∈ range 12, x ^ m / m.factorial + |x| ^ 12 * (13 / (479001600 * 12))

def LineQ (β Φ : ℚ) (eu ed n5 M : ℕ) : Prop :=
  |β| ≤ 1 ∧ exHi β * 2 ^ 64 ≤ eu ∧ exHi (-β) * 2 ^ 64 ≤ ed ∧ |Φ| ≤ 64 ∧ 0 ≤ exLo (Φ / 64) ∧
    (M : ℚ) / 2 ^ 60 * ((eu + ed) / 2 ^ 65) ^ n5 ≤ exLo (Φ / 64) ^ 64

instance (β Φ : ℚ) (eu ed n5 M : ℕ) : Decidable (LineQ β Φ eu ed n5 M) := by unfold LineQ; infer_instance

theorem lineB_le (h : TypOK T (lineType a) n5) (ht : TabOK tb al be)
    (hc : (√(1 - (24 / 25) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn) (hS : SettOK S T w x κ) (hf : 0 < S.f) {h1 : ℕ} (hn : T.n1 = 2 * h1)
    (l : List (ℕ × ℕ × ℕ)) (hl : ∀ x ∈ l, chkB tb cn T S eu ed x.1 x.2.1 x.2.2 = true) (hv : cover l 0 h1 = true) {m : ℕ}
    (hm : chkB tb cn T S eu ed h1 1 m = true) {β Φ : ℚ} (hq : LineQ β Φ eu ed n5 (2 * (l.map fun x => x.2.2).sum + m)) :
    avg (fun ζ => summand w x κ S.f a ζ * Real.exp (β * ol ζ)) ≤ Real.exp Φ := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  have up : ∀ {y : ℚ} {e : ℕ}, |y| ≤ 1 → exHi y * 2 ^ 64 ≤ e → Real.exp y * 2 ^ 64 ≤ e := fun h1 h2 => by
    have := (Rat.cast_le (K := ℝ)).2 h2
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at this
    exact (mul_le_mul_of_nonneg_right (exp_le h1) (by positivity)).trans this
  have hd := up (by rwa [abs_neg]) q3
  rw [Rat.cast_neg] at hd
  have h2 := (cover_gen l (fun x hx => chkB_le (hl x hx)) hv).2
  have h3 := chkB_le hm
  rw [Nat.Ico_succ_singleton, sum_singleton] at h3
  rw [← range_eq_Ico] at h2
  generalize (l.map fun x => x.2.2).sum = M at h2 q6
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h3' := (Nat.cast_le (α := ℝ)).2 h3
  have h4 := sum_le_partsB h ht hc hS (up q1 q2) hd hn
  have e : (2 : ℝ) ^ (64 * (S.f + T.N) + (T.N + 5) - 60) * (2 ^ 60 * (2 ^ 65) ^ n5) =
      2 ^ 93 * (2 * ((2 ^ 64) ^ S.f * (2 ^ 64) ^ 89)) := by
    have := h.num.1
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_succ', ← pow_add]
    congr 1
    omega
  have ex : ((exLo (Φ / 64) ^ 64 : ℚ) : ℝ) ≤ Real.exp Φ := by
    have b := abs_le.1 q4
    have := exp_ge (y := exLo (Φ / 64)) (Φ := Φ / 64) ⟨by linarith [b.1], by linarith [b.2], le_rfl⟩
    rw [Rat.cast_pow, show (Φ : ℝ) = (64 : ℕ) * (Φ / 64 : ℚ) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by exact_mod_cast q5) this 64
  refine le_trans ?_ (((Rat.cast_le (K := ℝ)).2 q6).trans ex)
  rw [avg, Fintype.card_fin]
  push_cast at h2' h3' ⊢
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_right (a := 2 * (((2 : ℝ) ^ 64) ^ S.f * (2 ^ 64) ^ 89)) ?_ (by positivity)
  rw [mul_assoc _ (2 ^ 93 : ℝ), ← e]
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h2' zero_le_two) h3') (by positivity))) (show (0 : ℝ) ≤ 2 ^ 60 * (2 ^ 65) ^ n5 by positivity)).trans_eq (by
      generalize (2 : ℝ) ^ (64 * (S.f + T.N) + (T.N + 5) - 60) = B; ring))

end MoulinTracked.Proof.Lines35.Kern
