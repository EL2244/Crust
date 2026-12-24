import Rime.Proof.Lemmas.Sampler.Stmt

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler

def qM : ℕ := 8380417

def maskC (w : ℕ) : ℕ := 136 / w

def leInt (B : ℕ → ℕ) (o w : ℕ) : ℕ := ∑ i ∈ range w, B (o + i) * 256 ^ i

def maskVal (F : ℕ → ℕ → ℕ) (w p : ℕ) : ℕ := leInt (F (p / maskC w)) (w * (p % maskC w)) w % qM

def maskCalls (w : ℕ) : ℕ := 1279 / maskC w + 1

theorem window_count (w q r : ℕ) :
    (univ.filter fun b : Fin w → Fin 256 => (∑ i : Fin w, (b i : ℕ) * 256 ^ (i : ℕ)) % q = r).card =
      ((range (256 ^ w)).filter fun u => u % q = r).card := by
  apply Finset.card_bij (fun b _ => ((finFunctionFinEquiv b : Fin (256 ^ w)) : ℕ))
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    simp only [mem_filter, mem_range]
    exact ⟨(finFunctionFinEquiv b).isLt, by rw [finFunctionFinEquiv_apply]; exact hb⟩
  · intro b1 _ b2 _ h
    exact finFunctionFinEquiv.injective (Fin.ext h)
  · intro u hu
    simp only [mem_filter, mem_range] at hu
    refine ⟨finFunctionFinEquiv.symm ⟨u, hu.1⟩, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
    exact hu.2

theorem count_mod (N q r : ℕ) (hq : 0 < q) (hr : r < q) :
    ((range N).filter fun u => u % q = r).card = N / q + if r < N % q then 1 else 0 := by
  have h := Nat.count_modEq_card (b := N) hq r
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt hr] at h
  rw [← h]
  congr 1
  ext u
  simp only [mem_filter, mem_range, Nat.ModEq, Nat.mod_eq_of_lt hr]

theorem maskLaw_eq (q b r : ℕ) (hq : 0 < q) (hr : r < q) :
    maskLaw q b r = ((2 ^ b / q : ℕ) + (if r < 2 ^ b % q then 1 else 0 : ℕ) : ℝ) / 2 ^ b := by
  unfold maskLaw
  rw [count_mod _ _ _ hq hr]
  push_cast
  rfl

section windows
variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]

theorem card_windows {w : ℕ} (pos : κ × Fin w → ι) (hpos : Function.Injective pos)
    (Q : κ → (Fin w → α) → Prop) [∀ k, DecidablePred (Q k)] :
    (univ.filter fun ω : ι → α => ∀ k, Q k (fun j => ω (pos (k, j)))).card *
        Fintype.card α ^ (Fintype.card κ * w) =
      Fintype.card α ^ Fintype.card ι * ∏ k, (univ.filter (Q k)).card := by
  classical
  let S : Set ι := Set.range pos
  let e1 : (ι → α) ≃ (({i // i ∈ S}) → α) × (({i // i ∉ S}) → α) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => α)
  let e2 : {i // i ∈ S} ≃ κ × Fin w := (Equiv.ofInjective pos hpos).symm
  let E : (ι → α) ≃ (κ → Fin w → α) × ({i // i ∉ S} → α) :=
    e1.trans (((e2.arrowCongr (Equiv.refl α)).trans (Equiv.curry _ _ _)).prodCongr (Equiv.refl _))
  have hE : ∀ ω k j, (E ω).1 k j = ω (pos (k, j)) := by
    intro ω k j
    simp [E, e1, e2, Equiv.arrowCongr_apply, Equiv.piEquivPiSubtypeProd]
    rfl
  have h1 : (univ.filter fun ω : ι → α => ∀ k, Q k (fun j => ω (pos (k, j)))).card =
      Fintype.card {W : κ → Fin w → α // ∀ k, Q k (W k)} * Fintype.card ({i // i ∉ S} → α) := by
    have eq1 : {ω : ι → α // ∀ k, Q k (fun j => ω (pos (k, j)))} ≃
        {x : (κ → Fin w → α) × ({i // i ∉ S} → α) // ∀ k, Q k (x.1 k)} :=
      E.subtypeEquiv fun ω => by
        constructor
        · intro h k
          have := h k
          convert this using 1
          funext j
          exact hE ω k j
        · intro h k
          have := h k
          convert this using 1
          funext j
          exact (hE ω k j).symm
    have eq2 : {x : (κ → Fin w → α) × ({i // i ∉ S} → α) // ∀ k, Q k (x.1 k)} ≃
        {W : κ → Fin w → α // ∀ k, Q k (W k)} × ({i // i ∉ S} → α) :=
      { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
        invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_prod, ← Fintype.card_subtype]
    exact Fintype.card_congr (eq1.trans eq2)
  have h2 : Fintype.card {W : κ → Fin w → α // ∀ k, Q k (W k)} = ∏ k, (univ.filter (Q k)).card := by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi), Fintype.card_pi]
    exact Finset.prod_congr rfl fun k _ => Fintype.card_subtype (Q k)
  have h3 : Fintype.card {i // i ∉ S} + Fintype.card κ * w = Fintype.card ι := by
    have hS : Fintype.card {i // i ∈ S} = Fintype.card κ * w := by
      rw [Fintype.card_congr e2, Fintype.card_prod, Fintype.card_fin]
    rw [← hS, add_comm, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _)]
  rw [h1, h2, Fintype.card_fun, ← h3, pow_add]
  ring

end windows

def Fof {n : ℕ} (ω : Fin n → Fin 136 → Fin 256) : ℕ → ℕ → ℕ :=
  fun ctr i => if h1 : ctr < n then (if h2 : i < 136 then (ω ⟨ctr, h1⟩ ⟨i, h2⟩ : ℕ) else 0) else 0

def winCount (w q r : ℕ) : ℕ :=
  (univ.filter fun b : Fin w → Fin 256 => (∑ i : Fin w, (b i : ℕ) * 256 ^ (i : ℕ)) % q = r).card

theorem winCount_div (w q r : ℕ) : (winCount w q r : ℝ) / 256 ^ w = maskLaw q (8 * w) r := by
  have h : (256 : ℕ) ^ w = 2 ^ (8 * w) := by rw [pow_mul]; norm_num
  have hR : (256 : ℝ) ^ w = 2 ^ (8 * w) := by exact_mod_cast h
  unfold winCount maskLaw
  rw [window_count, h, hR]

def maskPos (n c w : ℕ) (hcw : c * w ≤ 136) (kj : (Fin n × Fin c) × Fin w) : Fin n × Fin 136 :=
  (kj.1.1, ⟨w * kj.1.2 + kj.2, by
    have h1 := kj.1.2.isLt; have h2 := kj.2.isLt
    calc w * (kj.1.2 : ℕ) + kj.2 < w * kj.1.2 + w := by omega
      _ = w * (kj.1.2 + 1) := by ring
      _ ≤ w * c := Nat.mul_le_mul_left _ h1
      _ ≤ 136 := by rw [mul_comm]; exact hcw⟩)

theorem maskPos_inj (n c w : ℕ) (hcw : c * w ≤ 136) (hw : 1 ≤ w) :
    Function.Injective (maskPos n c w hcw) := by
  rintro ⟨⟨t, s⟩, j⟩ ⟨⟨t', s'⟩, j'⟩ h
  have h1 : t = t' := congrArg Prod.fst h
  have h2 : w * (s : ℕ) + j = w * s' + j' := congrArg (fun z => ((Prod.snd z : Fin 136) : ℕ)) h
  have hj : (j : ℕ) = j' := by
    have := congrArg (· % w) h2
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at this
    exact this
  have hs : (s : ℕ) = s' := by
    have := congrArg (· / w) h2
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt,
      Nat.div_eq_of_lt j'.isLt] at this
    simpa using this
  rw [h1, Fin.ext hs, Fin.ext hj]

def maskQ (n c w : ℕ) (x : ℕ → ℕ) (k : Fin n × Fin c) (v : Fin w → Fin 256) : Prop :=
  (k.1 : ℕ) * c + k.2 < 1280 → (∑ i : Fin w, (v i : ℕ) * 256 ^ (i : ℕ)) % qM = x (k.1 * c + k.2)

instance (n c w : ℕ) (x : ℕ → ℕ) (k : Fin n × Fin c) : DecidablePred (maskQ n c w x k) :=
  fun _ => by unfold maskQ; infer_instance

theorem mask_law (w : ℕ) (hw1 : 1 ≤ w) (hw : w ≤ 136) (x : ℕ → ℕ) :
    ((univ.filter fun ω : Fin (maskCalls w) → Fin 136 → Fin 256 =>
        ∀ p ∈ range 1280, maskVal (Fof ω) w p = x p).card : ℝ) / 256 ^ (maskCalls w * 136) =
      ∏ p ∈ range 1280, maskLaw qM (8 * w) (x p) := by
  classical
  set c := maskC w with hc
  set n := maskCalls w with hn
  have hc1 : 1 ≤ c := by
    rw [hc, maskC]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hcw : c * w ≤ 136 := by rw [hc, maskC]; exact Nat.div_mul_le_self 136 w
  have hnc : 1280 ≤ n * c := by
    rw [hn, maskCalls]
    have := Nat.lt_div_mul_add (a := 1279) (b := c) (by omega)
    nlinarith
  have key := card_windows (ι := Fin n × Fin 136) (α := Fin 256) (maskPos n c w hcw)
    (maskPos_inj n c w hcw hw1) (maskQ n c w x)
  have hval : ∀ (ω : Fin n → Fin 136 → Fin 256) (t : Fin n) (s : Fin c),
      maskVal (Fof ω) w (t * c + s) =
        (∑ i : Fin w, ((Function.uncurry ω) (maskPos n c w hcw ((t, s), i)) : ℕ) * 256 ^ (i : ℕ)) % qM := by
    intro ω t s
    have hdiv : ((t : ℕ) * c + s) / c = t := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt s.isLt, zero_add]
    have hmod : ((t : ℕ) * c + s) % c = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    unfold maskVal leInt
    rw [← hc, hdiv, hmod, ← Fin.sum_univ_eq_sum_range (fun i => Fof ω t (w * s + i) * 256 ^ i)]
    refine congrArg (· % qM) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : w * (s : ℕ) + i < 136 := (maskPos n c w hcw ((t, s), i)).2.isLt
    show Fof ω t (w * s + i) * 256 ^ (i : ℕ) = _
    rw [Fof, dif_pos t.isLt, dif_pos hlt]
    rfl
  have hcard : (univ.filter fun ω : Fin n → Fin 136 → Fin 256 =>
        ∀ p ∈ range 1280, maskVal (Fof ω) w p = x p).card =
      (univ.filter fun ω : Fin n × Fin 136 → Fin 256 =>
        ∀ k, maskQ n c w x k (fun j => ω (maskPos n c w hcw (k, j)))).card := by
    refine Finset.card_equiv (Equiv.curry (Fin n) (Fin 136) (Fin 256)).symm fun ω => ?_
    simp only [mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro h ⟨t, s⟩ hp
      have := h _ hp
      rw [hval] at this
      exact this
    · intro h p hp
      have ht : p / c < n := by
        rw [hn, maskCalls]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      have hs : p % c < c := Nat.mod_lt _ (by omega)
      have hpe : (p / c) * c + p % c = p := by rw [mul_comm]; exact Nat.div_add_mod p c
      have h' := h (⟨p / c, ht⟩, ⟨p % c, hs⟩) (by simpa [hpe] using hp)
      have hv := hval ω ⟨p / c, ht⟩ ⟨p % c, hs⟩
      simp only [hpe] at hv h'
      rw [hv]
      exact h'
  have hQ : ∀ k : Fin n × Fin c, (univ.filter (maskQ n c w x k)).card =
      if (k.1 : ℕ) * c + k.2 < 1280 then winCount w qM (x (k.1 * c + k.2)) else 256 ^ w := by
    intro k
    split_ifs with h
    · unfold winCount; refine congrArg Finset.card ?_; ext v
      simp only [mem_filter, mem_univ, true_and, maskQ]
      exact ⟨fun h' => h' h, fun h' _ => h'⟩
    · have : univ.filter (maskQ n c w x k) = univ := Finset.filter_true_of_mem fun v _ h' => absurd h' h
      rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hprod : ∏ k : Fin n × Fin c, (univ.filter (maskQ n c w x k)).card =
      (∏ p ∈ range 1280, winCount w qM (x p)) * (256 ^ w) ^ (n * c - 1280) := by
    rw [Fintype.prod_equiv (finProdFinEquiv (m := n) (n := c)) _
      (fun p : Fin (n * c) => if (p : ℕ) < 1280 then winCount w qM (x p) else 256 ^ w)]
    · rw [Fin.prod_univ_eq_prod_range (fun p => if p < 1280 then winCount w qM (x p) else 256 ^ w),
        ← Finset.prod_range_mul_prod_Ico _ hnc]
      refine congrArg₂ (· * ·) ?_ ?_
      · exact Finset.prod_congr rfl fun p hp => by rw [if_pos (mem_range.1 hp)]
      · rw [Finset.prod_congr rfl (g := fun _ => 256 ^ w), prod_const, Nat.card_Ico]
        intro p hp; rw [if_neg (not_lt.2 (mem_Ico.1 hp).1)]
    · intro k
      rw [hQ k]
      simp only [finProdFinEquiv_apply_val]
      have : (k.1 : ℕ) * c + k.2 = k.2 + c * k.1 := by ring
      rw [this]
  rw [hcard]
  rw [hprod, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at key
  have hw' : (256 : ℝ) ^ (n * c * w) ≠ 0 := by positivity
  have keyR : ((univ.filter fun ω : Fin n × Fin 136 → Fin 256 =>
        ∀ k, maskQ n c w x k (fun j => ω (maskPos n c w hcw (k, j)))).card : ℝ) * 256 ^ (n * c * w) =
      256 ^ (n * 136) * ((∏ p ∈ range 1280, (winCount w qM (x p) : ℝ)) * (256 ^ w) ^ (n * c - 1280)) := by
    exact_mod_cast key
  have hsplit : (256 : ℝ) ^ (n * c * w) = (256 ^ w) ^ (n * c - 1280) * (256 ^ w) ^ 1280 := by
    rw [← pow_add, Nat.sub_add_cancel hnc, ← pow_mul, mul_comm w]
  rw [hsplit] at keyR
  have hpos1 : (0 : ℝ) < (256 ^ w) ^ (n * c - 1280) := by positivity
  have hpos2 : (0 : ℝ) < (256 ^ w) ^ 1280 := by positivity
  have hpos3 : (0 : ℝ) < 256 ^ (n * 136) := by positivity
  rw [div_eq_iff hpos3.ne']
  have e1 : ∏ p ∈ range 1280, maskLaw qM (8 * w) (x p) =
      (∏ p ∈ range 1280, (winCount w qM (x p) : ℝ)) / (256 ^ w) ^ 1280 := by
    rw [Finset.prod_congr rfl (fun p _ => (winCount_div w qM (x p)).symm), Finset.prod_div_distrib,
      prod_const, card_range]
  have h5 : ((univ.filter fun ω : Fin n × Fin 136 → Fin 256 =>
        ∀ k, maskQ n c w x k (fun j => ω (maskPos n c w hcw (k, j)))).card : ℝ) * (256 ^ w) ^ 1280 =
      256 ^ (n * 136) * ∏ p ∈ range 1280, (winCount w qM (x p) : ℝ) := by
    apply mul_right_cancel₀ hpos1.ne'
    calc _ = _ * ((256 ^ w) ^ (n * c - 1280) * (256 ^ w) ^ 1280) := by ring
      _ = _ := keyR
      _ = _ := by ring
  rw [e1, div_mul_eq_mul_div, eq_div_iff hpos2.ne', h5]
  ring

theorem maskS_eq (q b a : ℕ) (hq : 0 < q) (ha : 1 ≤ a) :
    maskS q b a = ((2 ^ b % q : ℕ) : ℝ) / q * (1 + ((q - 2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ a +
      ((q - 2 ^ b % q : ℕ) : ℝ) / q * (1 - ((2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ a := by
  have hsq : 2 ^ b % q < q := Nat.mod_lt _ hq
  have hNk : (q : ℝ) * ((2 ^ b / q : ℕ) : ℝ) + ((2 ^ b % q : ℕ) : ℝ) = 2 ^ b := by
    exact_mod_cast Nat.div_add_mod (2 ^ b) q
  have hNpos : (0 : ℝ) < 2 ^ b := by positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrp : ∀ x : ℝ, 0 ≤ x → x ^ (a : ℝ) * (1 / (q : ℝ)) ^ (1 - (a : ℝ)) = (q * x) ^ a / q := by
    intro x hx
    rw [Real.rpow_natCast, one_div, Real.inv_rpow hqpos.le, ← Real.rpow_neg hqpos.le, neg_sub,
      show (a : ℝ) - 1 = ((a - 1 : ℕ) : ℝ) by rw [Nat.cast_sub ha]; simp, Real.rpow_natCast, mul_pow]
    have : (q : ℝ) ^ a = q ^ (a - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [this]; field_simp
  unfold maskS
  have hterm : ∀ r ∈ range q, maskLaw q b r ^ (a : ℝ) * (1 / (q : ℝ)) ^ (1 - (a : ℝ)) =
      if r < 2 ^ b % q then (1 + ((q - 2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ a / q
      else (1 - ((2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ a / q := by
    intro r hr
    rw [maskLaw_eq q b r hq (mem_range.1 hr), hrp _ (by positivity)]
    split_ifs with h
    · have e : (q : ℝ) * ((((2 ^ b / q : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2 ^ b) =
          1 + ((q - 2 ^ b % q : ℕ) : ℝ) / 2 ^ b := by
        rw [Nat.cast_sub hsq.le]; push_cast; field_simp; linarith [hNk]
      rw [e]
    · have e : (q : ℝ) * ((((2 ^ b / q : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) / 2 ^ b) =
          1 - ((2 ^ b % q : ℕ) : ℝ) / 2 ^ b := by
        push_cast; field_simp; linarith [hNk]
      rw [e]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (filter (fun r => r < 2 ^ b % q) (range q)).card = 2 ^ b % q := by
    rw [show filter (fun r => r < 2 ^ b % q) (range q) = range (2 ^ b % q) by
      ext r; simp only [mem_filter, mem_range]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.trans hsq, h⟩]
    exact card_range _
  have h2 : (filter (fun r => ¬ r < 2 ^ b % q) (range q)).card = q - 2 ^ b % q := by
    have := Finset.card_filter_add_card_filter_not (s := range q) (fun r => r < 2 ^ b % q)
    rw [h1, card_range] at this; omega
  rw [h1, h2]
  ring

theorem exp_le_cubic {y : ℝ} (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 / 2 + 2 / 9 * |y| ^ 3 := by
  have h := Real.exp_bound hy (n := 3) (by norm_num)
  have h' := (abs_sub_le_iff.1 h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial] at h'
  norm_num at h'
  linarith

theorem maskS_le (q b a : ℕ) (hq : 0 < q) (ha : 1 ≤ a) (hqN : q ≤ 2 ^ b)
    (hav : (a : ℝ) * q / 2 ^ b ≤ 1) :
    maskS q b a ≤ 1 + (a : ℝ) ^ 2 / 2 * ((2 ^ b % q : ℕ) * (q - 2 ^ b % q : ℕ) : ℝ) / (2 ^ b) ^ 2 +
      2 / 9 * (a : ℝ) ^ 3 * (((2 ^ b % q : ℕ) : ℝ) * (((q - 2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ 3 +
        ((q - 2 ^ b % q : ℕ) : ℝ) * (((2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ 3) / q := by
  rw [maskS_eq q b a hq ha]
  set N : ℝ := 2 ^ b with hN
  set s : ℝ := ((2 ^ b % q : ℕ) : ℝ) with hs
  set t : ℝ := ((q - 2 ^ b % q : ℕ) : ℝ) with ht
  have hsq : 2 ^ b % q < q := Nat.mod_lt _ hq
  have hst : s + t = q := by rw [hs, ht, ← Nat.cast_add, Nat.add_sub_cancel' hsq.le]
  have hNpos : 0 < N := by positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hqN' : (q : ℝ) ≤ N := by rw [hN]; exact_mod_cast hqN
  set u := s / N with hu
  set v := t / N with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hsq' : s ≤ q := by linarith
  have htq : t ≤ q := by linarith
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hau : (a : ℝ) * u ≤ 1 := by
    calc (a : ℝ) * u = a * s / N := by rw [hu]; ring
      _ ≤ a * q / N := by gcongr
      _ ≤ 1 := hav
  have hav' : (a : ℝ) * v ≤ 1 := by
    calc (a : ℝ) * v = a * t / N := by rw [hv]; ring
      _ ≤ a * q / N := by gcongr
      _ ≤ 1 := hav
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hNpos]; linarith
  have e1 : (1 + v) ^ a ≤ Real.exp (a * v) := by
    calc (1 + v) ^ a ≤ Real.exp v ^ a :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp v]) a
      _ = Real.exp (a * v) := by rw [← Real.exp_nat_mul]
  have e2 : (1 - u) ^ a ≤ Real.exp (-(a * u)) := by
    calc (1 - u) ^ a ≤ Real.exp (-u) ^ a :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-u)]) a
      _ = Real.exp (-(a * u)) := by rw [← Real.exp_nat_mul]; ring_nf
  have e3 := exp_le_cubic (y := (a : ℝ) * v) (by rw [abs_of_nonneg (by positivity)]; exact hav')
  have e4 := exp_le_cubic (y := -((a : ℝ) * u)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact hau)
  rw [abs_of_nonneg (by positivity)] at e3
  rw [abs_neg, abs_of_nonneg (by positivity)] at e4
  have hlin : s * v - t * u = 0 := by rw [hu, hv]; ring
  have hsqr : (s * v ^ 2 + t * u ^ 2) / q = s * t / N ^ 2 := by
    rw [hu, hv]; field_simp; rw [← hst]; ring
  calc s / q * (1 + v) ^ a + t / q * (1 - u) ^ a
      ≤ s / q * (1 + a * v + (a * v) ^ 2 / 2 + 2 / 9 * (a * v) ^ 3) +
        t / q * (1 + -(a * u) + (-(a * u)) ^ 2 / 2 + 2 / 9 * (a * u) ^ 3) := by
        gcongr
        · exact e1.trans e3
        · exact e2.trans e4
    _ = (s + t) / q + a * (s * v - t * u) / q + (a : ℝ) ^ 2 / 2 * ((s * v ^ 2 + t * u ^ 2) / q) +
        2 / 9 * (a : ℝ) ^ 3 * (s * v ^ 3 + t * u ^ 3) / q := by ring
    _ = _ := by
        rw [hst, div_self hqpos.ne', hlin, hsqr]
        ring

noncomputable def maskB (q b a : ℕ) : ℝ :=
  (a : ℝ) ^ 2 / 2 * ((2 ^ b % q : ℕ) * (q - 2 ^ b % q : ℕ) : ℝ) / (2 ^ b) ^ 2 +
      2 / 9 * (a : ℝ) ^ 3 * (((2 ^ b % q : ℕ) : ℝ) * (((q - 2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ 3 +
        ((q - 2 ^ b % q : ℕ) : ℝ) * (((2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ 3) / q

theorem mask_lnR_le (q b a : ℕ) (hq : 0 < q) (ha : 2 ≤ a) (hqN : q ≤ 2 ^ b)
    (hav : (a : ℝ) * q / 2 ^ b ≤ 1) :
    Real.log (maskS q b a) / ((a : ℝ) - 1) ≤ maskB q b a / ((a : ℝ) - 1) := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hsq : 2 ^ b % q < q := Nat.mod_lt _ hq
  have hpos : 0 < maskS q b a := by
    rw [maskS_eq q b a hq (by omega)]
    have ht : (0 : ℝ) < ((q - 2 ^ b % q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hsq
    have hu : ((2 ^ b % q : ℕ) : ℝ) / 2 ^ b < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast lt_of_lt_of_le hsq hqN
    have h1 : 0 < (1 - ((2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ a := pow_pos (by linarith) a
    have h2 : 0 ≤ ((2 ^ b % q : ℕ) : ℝ) / q * (1 + ((q - 2 ^ b % q : ℕ) : ℝ) / 2 ^ b) ^ a := by
      positivity
    have h3 : 0 < ((q - 2 ^ b % q : ℕ) : ℝ) / q := div_pos ht (by exact_mod_cast hq)
    nlinarith [mul_pos h3 h1]
  apply div_le_div_of_nonneg_right _ ha1.le
  have := maskS_le q b a hq (by omega) hqN hav
  have hl := Real.log_le_sub_one_of_pos hpos
  unfold maskB
  linarith

theorem le_two_rpow_of_pow_le {x : ℝ} (hx : 0 ≤ x) (n k : ℕ) (hn : 0 < n)
    (h : x ^ n ≤ 1 / (2 : ℝ) ^ k) : x ≤ (2 : ℝ) ^ (-(k : ℝ) / n) := by
  have h1 : x = (x ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hn.ne').symm
  have h2 : (1 : ℝ) / 2 ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  rw [h1, div_eq_mul_inv, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow (by positivity) (h.trans h2.le) (by positivity)

set_option exponentiation.threshold 10000 in
theorem mask80_16384_spec :
    Real.log (maskS qM 80 (16384 : ℕ)) / ((16384 : ℕ) - 1 : ℝ) ≤ (2 : ℝ) ^ (-105.18 : ℝ) := by
  refine (mask_lnR_le qM 80 16384 (by norm_num [qM]) (by norm_num) (by norm_num [qM])
    (by norm_num [qM])).trans ?_
  have e : (-105.18 : ℝ) = -((5259 : ℕ) : ℝ) / (50 : ℕ) := by norm_num
  rw [e]
  refine le_two_rpow_of_pow_le (by unfold maskB; positivity) 50 5259 (by norm_num) ?_
  unfold maskB qM
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

end Rime.Lemmas.Sampler
