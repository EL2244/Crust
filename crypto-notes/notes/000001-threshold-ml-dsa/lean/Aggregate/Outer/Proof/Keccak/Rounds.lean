import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Statement.Keccak
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {S T : Type} {κ δ : ℚ} {D : ℕ}

def Tracks (κ δ : ℚ) (P : Prop) (R : S → Prop) (p : Prot S) : Prop :=
  (¬ P → Doomed (ENNReal.ofReal κ) R p) ∧ (P → ¬ Doomed (ENNReal.ofReal δ) R p)

structure Bounds (E : Type) [Fintype E] (D : ℕ) (κ δ : ℚ) : Prop where
  line : pass (powG 1) / Fintype.card E ≤ κ
  nonneg : 0 ≤ δ
  room : δ < pass (powG D)
  low : 5 ≤ D
  high : D ≤ 2 ^ 42

theorem nd_bind' {κ : ENNReal} {R : S → Prop} {R' : T → Prop} {q : S → Prot T}
    (hq : ∀ s, R s → ¬ Doomed κ R' (q s)) : ∀ {p : Prot S}, ¬ Doomed κ R p → ¬ Doomed κ R' (p.bind q)
  | .done none, h => absurd trivial h
  | .done (some s), h => by
      simp only [Prot.bind]
      exact hq s (by simpa using h)
  | .send M k, h => by
      simp only [doomed_send, not_forall] at h
      obtain ⟨m, hm⟩ := h
      simp only [Prot.bind, doomed_send, not_forall]
      exact ⟨m, nd_bind' hq hm⟩
  | .chal C μ k, h => by
      simp only [doomed_chal, not_le] at h
      simp only [Prot.bind, doomed_chal, not_le]
      exact lt_of_lt_of_le h (MeasureTheory.measure_mono fun c hc => nd_bind' hq hc)

theorem Tracks.congr {P P' : Prop} {R R' : S → Prop} {p : Prot S} (h : Tracks κ δ P R p)
    (hP : P ↔ P') (hR : ∀ s, R s ↔ R' s) : Tracks κ δ P' R' p :=
  ⟨fun hn => (h.1 fun hp => hn (hP.1 hp)).mono le_rfl fun s hs => (hR s).2 hs,
    fun hp hd => h.2 (hP.2 hp) (hd.mono le_rfl fun s hs => (hR s).1 hs)⟩

theorem tracks_ret {P : Prop} {R : S → Prop} {s : S} (h : P ↔ R s) : Tracks κ δ P R (ret s) :=
  ⟨fun hn => doomed_ret.2 fun hr => hn (h.2 hr), fun hp hd => (doomed_ret.1 hd) (h.1 hp)⟩

theorem Tracks.bind {P : Prop} {R : S → Prop} {R' : T → Prop} {p : Prot S} {q : S → Prot T}
    (hp : Tracks κ δ P R p) (hq : ∀ s, Tracks κ δ (R s) R' (q s)) :
    Tracks κ δ P R' (p.bind q) :=
  ⟨fun hn => Doomed.bind (fun s hs => (hq s).1 hs) (hp.1 hn),
    fun hP => nd_bind' (fun s hs => (hq s).2 hs) (hp.2 hP)⟩

theorem tracks_send {M : Type} {P : Prop} {Q : M → Prop} {R : S → Prop} {k : M → Prot S}
    (hk : ∀ m, Tracks κ δ (Q m) R (k m)) (hP : P ↔ ∃ m, Q m) : Tracks κ δ P R (send M k) := by
  refine ⟨fun hn => doomed_send.2 fun m => (hk m).1 fun hq => hn (hP.2 ⟨m, hq⟩), fun hp hd => ?_⟩
  obtain ⟨m, hm⟩ := hP.1 hp
  exact (hk m).2 hm (doomed_send.1 hd m)

theorem tracks_check {b P : Prop} [Decidable b] {R : S → Prop} {k : Prot S}
    (hk : Tracks κ δ P R k) : Tracks κ δ (b ∧ P) R (check b k) := by
  refine ⟨fun hn => doomed_check.2 fun hb => hk.1 fun hp => hn ⟨hb, hp⟩, fun hp hd => ?_⟩
  exact hk.2 hp.2 (doomed_check.1 hd hp.1)

variable {E : Type} [Field E] [Fintype E]

theorem pass_powG_eq {d : ℕ} (hd : d ≤ 2 ^ 42) : pass (powG d) = 256 / 2 ^ (Nat.clog 2 d + 22) := by
  have hc : Nat.clog 2 d ≤ 42 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hd
  have hg : powG d / 64 = 0 := by unfold powG; omega
  have hm : powG d % 64 + 8 = Nat.clog 2 d + 22 := by unfold powG; omega
  unfold pass
  rw [hg, hm]
  norm_num [eighths]

theorem mul_pass_le {d : ℕ} (hd' : d ≤ 2 ^ 42) : (d : ℚ) * pass (powG d) ≤ pass (powG 1) := by
  have hle : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by norm_num) d
  have h1 : (1 : ℕ) ≤ 2 ^ 42 := by norm_num
  rw [pass_powG_eq hd', pass_powG_eq h1]
  have : (d : ℚ) ≤ 2 ^ Nat.clog 2 d := by exact_mod_cast hle
  have hc1 : Nat.clog 2 1 = 0 := by simp
  rw [hc1, pow_add]
  have hp : (0 : ℚ) < 2 ^ Nat.clog 2 d := by positivity
  calc (d : ℚ) * (256 / (2 ^ Nat.clog 2 d * 2 ^ 22))
      = (d / 2 ^ Nat.clog 2 d) * (256 / 2 ^ 22) := by field_simp
    _ ≤ 1 * (256 / 2 ^ 22) := by gcongr; exact (div_le_one hp).2 this
    _ = 256 / 2 ^ (0 + 22) := by ring

theorem pass_anti {d d' : ℕ} (h : d ≤ d') (h' : d' ≤ 2 ^ 42) : pass (powG d') ≤ pass (powG d) := by
  have hc' : Nat.clog 2 d' ≤ 42 := (Nat.clog_le_iff_le_pow (by norm_num)).2 h'
  have hc : Nat.clog 2 d ≤ Nat.clog 2 d' := Nat.clog_mono_right 2 h
  have hg : ∀ e, Nat.clog 2 e ≤ 42 → powG e / 64 = 0 ∧ powG e % 64 = Nat.clog 2 e + 14 := by
    intro e he; unfold powG; omega
  unfold pass
  rw [(hg d' hc').1, (hg d' hc').2, (hg d (hc.trans hc')).1, (hg d (hc.trans hc')).2]
  simp only [eighths, List.getD_cons_zero]
  gcongr
  norm_num

theorem powG_ok {d : ℕ} (hd : d ≤ 2 ^ 42) : powG d % 64 ≤ 56 := by
  have hc : Nat.clog 2 d ≤ 42 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hd
  unfold powG; omega

theorem tracks_ground (hB : Bounds E D κ δ) {C : Type} [Fintype C] [Nonempty C] {d : ℕ}
    (_hd : 1 ≤ d) (hD : d ≤ D) {P : Prop} {Q : C → Prop} {R : S → Prop} {k : C → Prot S}
    (hk : ∀ c, Tracks κ δ (Q c) R (k c)) (hall : P → ∀ c, Q c)
    (hfew : ¬ P → chance {c | Q c} ≤ (d : ℚ) / Fintype.card E) :
    Tracks κ δ P R (ground (powG d) C k) := by
  have hdD : d ≤ 2 ^ 42 := hD.trans hB.high
  refine ⟨fun hn => ?_, fun hp => ?_⟩
  · refine doomed_ground_of (powG_ok hdD) {c | Q c} (hfew hn) ?_ fun c hc => (hk c).1 hc
    have hq : (0 : ℚ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    calc (d : ℚ) / Fintype.card E * pass (powG d) = (d * pass (powG d)) / Fintype.card E := by ring
      _ ≤ pass (powG 1) / Fintype.card E := by gcongr; exact mul_pass_le hdD
      _ ≤ κ := hB.line
  · intro hdm
    unfold ground draw at hdm
    rw [doomed_chal, Pr_uniform_eq_chance] at hdm
    have hsub : {c : Fin (2 ^ 64) × C | passes (powG d) c.1} ⊆
        {c | ¬ Doomed (ENNReal.ofReal δ) R (check (passes (powG d) c.1) (k c.2))} := by
      intro c hc h2
      exact (hk c.2).2 (hall hp c.2) (doomed_check.1 h2 hc)
    have h1 : chance {c : Fin (2 ^ 64) × C | passes (powG d) c.1} = pass (powG d) := by
      have e : {c : Fin (2 ^ 64) × C | passes (powG d) c.1} =
          {c | c.1 ∈ {w : Fin (2 ^ 64) | passes (powG d) w}} := rfl
      rw [e, chance_fst, chance_passes (powG_ok hdD)]
    have h2 := chance_mono (Ω := Fin (2 ^ 64) × C) hsub
    rw [h1] at h2
    have h3 : ((chance {c : Fin (2 ^ 64) × C |
        ¬ Doomed (ENNReal.ofReal δ) R (check (passes (powG d) c.1) (k c.2))} : ℚ) : ℝ) ≤ (δ : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hB.nonneg)).1 hdm
    have h4 : pass (powG D) ≤ pass (powG d) := pass_anti hD hB.high
    have h5 : (chance {c : Fin (2 ^ 64) × C |
        ¬ Doomed (ENNReal.ofReal δ) R (check (passes (powG d) c.1) (k c.2))} : ℚ) ≤ δ := by
      exact_mod_cast h3
    linarith [hB.room]

theorem chance_roots (p : E[X]) (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    chance {r : E | p.eval r = 0} ≤ (d : ℚ) / Fintype.card E := by
  rw [OpFrame.chance_eq]
  have hsub : {r : E | p.eval r = 0} ⊆ (p.roots.toFinset : Set E) := by
    intro r hr
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hr
  have h1 : ({r : E | p.eval r = 0} : Set E).ncard ≤ d := by
    calc ({r : E | p.eval r = 0} : Set E).ncard ≤ (p.roots.toFinset : Set E).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = p.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ d := hd
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)

theorem two_zero [CharP E 2] : (2 : E) = 0 := CharTwo.two_eq_zero

theorem tracks_poly (hB : Bounds E D κ δ) {n : ℕ} (hn : 1 ≤ n) (hD : n ≤ D) {M : Type}
    (poly : M → E[X]) (hdeg : ∀ m, (poly m).natDegree ≤ n) (h : E[X]) (hh : h.natDegree ≤ n)
    {P : Prop} (hP : P ↔ ∃ m, poly m = h) {out : M → E → E}
    (hout : ∀ m r, out m r = (poly m).eval r) :
    Tracks κ δ P (fun d => d.1 = h.eval d.2)
      (send M fun m => ground (powG n) E fun r => ret (out m r, r)) := by
  refine tracks_send (Q := fun m => poly m = h) (fun m => ?_) hP
  refine tracks_ground hB hn hD (Q := fun r => (poly m).eval r = h.eval r)
    (fun r => tracks_ret (by simp [hout])) (fun he r => by rw [he]) fun hne => ?_
  have hsub : {r : E | (poly m).eval r = h.eval r} = {r | (poly m - h).eval r = 0} := by
    ext r; simp [sub_eq_zero]
  rw [hsub]
  exact chance_roots _ (sub_ne_zero.2 hne)
    ((natDegree_sub_le _ _).trans (max_le (hdeg m) hh))

theorem natDegree_shift_sum {n : ℕ} (m : Fin n → E) :
    (∑ i : Fin n, C (m i) * X ^ (i.1 + 1)).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_shift_sum {n : ℕ} (m : Fin n → E) (k : ℕ) :
    (∑ i : Fin n, C (m i) * X ^ (i.1 + 1)).coeff k =
      if h : 0 < k ∧ k - 1 < n then m ⟨k - 1, h.2⟩ else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k - 1, h.2⟩]
    · simp; omega
    · intro b _ hb
      rw [if_neg]
      intro hk; apply hb; ext; simp; omega
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; omega

theorem eval_eq_coeff_sum {h : E[X]} {n : ℕ} (hh : h.natDegree ≤ n) (r : E) :
    h.eval r = h.coeff 0 + ∑ i : Fin n, h.coeff (i.1 + 1) * r ^ (i.1 + 1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hh), Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
    (fun i => h.coeff (i + 1) * r ^ (i + 1))]
  simp [add_comm]

theorem eq_const_add_shift {h : E[X]} {n : ℕ} (hh : h.natDegree ≤ n) :
    h = C (h.coeff 0) + ∑ i : Fin n, C (h.coeff (i.1 + 1)) * X ^ (i.1 + 1) := by
  ext k
  rw [coeff_add, coeff_C, coeff_shift_sum]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg (by omega)]
    split_ifs with h2
    · simp only [zero_add]; congr 1; omega
    · rw [zero_add, coeff_eq_zero_of_natDegree_lt]; omega

section Cubes
omit [Fintype E]

theorem sum_range_two_pow_add {M : Type} [AddCommMonoid M] (m n : ℕ) (f : ℕ → M) :
    ∑ j ∈ range (2 ^ (m + n)), f j = ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ n), f (a + 2 ^ m * b) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e1 : 2 ^ (m + (n + 1)) = 2 ^ (m + n) + 2 ^ (m + n) := by ring
    have e2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [e1, e2, Finset.sum_range_add, ih, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ring

theorem eqv_add (m n : ℕ) (p : ℕ → E) (j : ℕ) :
    eqv (m + n) p j = eqv m p (j % 2 ^ m) * eqv n (fun b => p (m + b)) (j / 2 ^ m) := by
  unfold eqv
  rw [Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun b hb => ?_
    have hb' : b < m := Finset.mem_range.1 hb
    simp [Nat.testBit_mod_two_pow, hb']
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [Nat.testBit_div_two_pow, Nat.add_comm b m]

theorem eqv_congr {n : ℕ} {p p' : ℕ → E} (h : ∀ b < n, p b = p' b) (j : ℕ) :
    eqv n p j = eqv n p' j := by
  unfold eqv
  exact Finset.prod_congr rfl fun b hb => by rw [h b (Finset.mem_range.1 hb)]

variable [CharP E 2]

theorem eqv_bitsOf {n i j : ℕ} (s : ℕ) (hj : j < 2 ^ n) :
    eqv n (fun b => (bitsOf i : ℕ → E) (s + b)) j = if i / 2 ^ s % 2 ^ n = j then 1 else 0 := by
  have hbit : ∀ b < n, (i / 2 ^ s % 2 ^ n).testBit b = i.testBit (s + b) := fun b hb => by
    simp [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hb, Nat.add_comm]
  have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  unfold eqv
  split_ifs with h
  · refine Finset.prod_eq_one fun b hb => ?_
    rw [← h, hbit b (Finset.mem_range.1 hb)]
    by_cases hi : i.testBit (s + b) = true <;> simp [bitsOf, hi]
  · have : ∃ b < n, j.testBit b ≠ i.testBit (s + b) := by
      by_contra hn
      push Not at hn
      apply h
      refine Nat.eq_of_testBit_eq fun b => ?_
      by_cases hb : b < n
      · rw [hbit b hb, hn b hb]
      · have hp : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hp)]
    obtain ⟨b, hb, hne⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_range.2 hb) ?_
    by_cases hi : i.testBit (s + b) = true <;> by_cases hj' : j.testBit b = true <;>
      simp_all [bitsOf]

theorem eqv_bitsOf_low {n i j : ℕ} (hj : j < 2 ^ n) :
    eqv n (bitsOf i : ℕ → E) j = if i % 2 ^ n = j then 1 else 0 := by
  simpa using eqv_bitsOf (E := E) (i := i) 0 hj

theorem sum_eqv (n : ℕ) (p : ℕ → E) : ∑ j ∈ range (2 ^ n), eqv n p j = 1 := by
  induction n with
  | zero => simp [eqv]
  | succ n ih =>
    rw [sum_range_two_pow_add n 1, ← ih]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < 2 ^ n := Finset.mem_range.1 ha
    have hp : 0 < 2 ^ n := by positivity
    have e : ∀ b, eqv (n + 1) p (a + 2 ^ n * b) = eqv n p a * eqv 1 (fun c => p (n + c)) b := by
      intro b
      rw [eqv_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha', Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt ha', zero_add]
    simp only [e, pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e0 : eqv 1 (fun c => p (n + c)) 0 = 1 + p n := by simp [eqv]
    have e1 : eqv 1 (fun c => p (n + c)) 1 = p n := by simp [eqv]
    rw [e0, e1]
    linear_combination (eqv n p a * p n) * (CharTwo.two_eq_zero : (2 : E) = 0)

theorem eqv_zero {n j : ℕ} (hj : j < 2 ^ n) :
    eqv n (fun _ => (0 : E)) j = if j = 0 then 1 else 0 := by
  have h := eqv_bitsOf_low (E := E) (i := 0) hj
  have e : (bitsOf 0 : ℕ → E) = fun _ => 0 := by funext b; simp [bitsOf]
  rw [e] at h
  rw [h]
  simp [eq_comm]

end Cubes

theorem chance_extension_zero (m : ℕ) (tab : ℕ → E) [CharP E 2] (h : ∃ j < 2 ^ m, tab j ≠ 0) :
    chance {r : Fin m → E | ∑ j ∈ range (2 ^ m),
      eqv m (fun k => if h : k < m then r ⟨k, h⟩ else 0) j * tab j = 0} ≤
      (m : ℚ) / Fintype.card E := by
  let Φ : MvPolynomial (Fin m) E := ∑ j ∈ range (2 ^ m),
    (∏ k : Fin m, if j.testBit k then MvPolynomial.X k else 1 + MvPolynomial.X k) *
      MvPolynomial.C (tab j)
  have hev : ∀ r : Fin m → E, MvPolynomial.eval r Φ = ∑ j ∈ range (2 ^ m),
      eqv m (fun k => if h : k < m then r ⟨k, h⟩ else 0) j * tab j := fun r => by
    simp only [Φ, map_sum, map_mul, map_prod, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold eqv
    rw [← Fin.prod_univ_eq_prod_range (fun b => if j.testBit b then
      (if h : b < m then r ⟨b, h⟩ else 0) else 1 + if h : b < m then r ⟨b, h⟩ else 0)]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp_all
  have hdeg : Φ.totalDegree ≤ m := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _k : Fin m, 1 := Finset.sum_le_sum fun k _ => ?_
      _ = m := by simp
    split_ifs
    · exact (MvPolynomial.totalDegree_X k).le
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by simp) (MvPolynomial.totalDegree_X k).le)
  have hne : Φ ≠ 0 := by
    obtain ⟨j0, hj0, ht⟩ := h
    intro h0
    have := hev fun k => (bitsOf j0 : ℕ → E) k
    rw [h0, map_zero, Finset.sum_eq_single j0] at this
    · rw [eqv_congr (p' := bitsOf j0) (fun b hb => by simp [hb]), eqv_bitsOf_low hj0,
        Nat.mod_eq_of_lt hj0, if_pos rfl, one_mul] at this
      exact ht this.symm
    · intro j hj hjne
      rw [eqv_congr (p' := bitsOf j0) (fun b hb => by simp [hb]),
        eqv_bitsOf_low (Finset.mem_range.1 hj), Nat.mod_eq_of_lt hj0, if_neg (Ne.symm hjne), zero_mul]
    · intro hn
      exact absurd (Finset.mem_range.2 hj0) hn
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hne (Finset.univ : Finset E)
  have hset : {r : Fin m → E | ∑ j ∈ range (2 ^ m),
      eqv m (fun k => if h : k < m then r ⟨k, h⟩ else 0) j * tab j = 0} =
      ((Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset E)).filter
        (fun f => MvPolynomial.eval f Φ = 0) : Finset (Fin m → E)) := by
    ext r
    simp [hev]
  rw [OpFrame.chance_eq, hset, Set.ncard_coe_finset, Fintype.card_fun, Fintype.card_fin]
  have h2 := (NNRat.cast_le (K := ℚ)).2 hsz
  push_cast at h2 ⊢
  rw [Finset.card_univ] at h2
  refine h2.trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (by positivity)

variable [CharP E 2]

theorem tracks_eqRound (hB : Bounds E D κ δ) {n : ℕ} (hn : 1 ≤ n) (hD : n ≤ D) (o claim : E)
    (h : E[X]) (hh : h.natDegree ≤ n) :
    Tracks κ δ (claim = (1 + o) * h.eval 0 + o * h.eval 1) (fun d => d.1 = h.eval d.2)
      (eqRound n o claim) := by
  let poly : (Fin n → E) → E[X] := fun m =>
    C (claim + o * ∑ i, m i) + ∑ i : Fin n, C (m i) * X ^ (i.1 + 1)
  have hdeg : ∀ m, (poly m).natDegree ≤ n := fun m =>
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      (natDegree_shift_sum m))
  have hout : ∀ (m : Fin n → E) (r : E), claim + o * ∑ i, m i + ∑ i : Fin n, r ^ (i.1 + 1) * m i =
      (poly m).eval r := fun m r => by
    simp only [poly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, mul_comm]
  have hP : claim = (1 + o) * h.eval 0 + o * h.eval 1 ↔ ∃ m, poly m = h := by
    have e0 := eval_eq_coeff_sum hh 0
    have e1 := eval_eq_coeff_sum hh 1
    simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
      add_zero] at e0 e1
    constructor
    · intro hc
      refine ⟨fun i => h.coeff (i.1 + 1), ?_⟩
      have hc0 : claim + o * ∑ i : Fin n, h.coeff (i.1 + 1) = h.coeff 0 := by
        rw [e0, e1] at hc
        linear_combination hc +
          (o * h.coeff 0 + o * ∑ i : Fin n, h.coeff (i.1 + 1)) * two_zero (E := E)
      simp only [poly]
      rw [hc0]
      exact (eq_const_add_shift hh).symm
    · rintro ⟨m, hm⟩
      have s0 := hout m 0
      have s1 := hout m 1
      rw [hm] at s0 s1
      simp only [one_pow, one_mul, zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero,
        add_zero] at s0 s1
      linear_combination (1 + o) * s0 + o * s1 -
        (o * ∑ i, m i + o * (claim + o * ∑ i, m i)) * two_zero (E := E)
  exact tracks_poly hB hn hD poly hdeg h hh hP hout

theorem tracks_cubic (hB : Bounds E D κ δ) (claim : E) (h : E[X]) (hh : h.natDegree ≤ 3) :
    Tracks κ δ (claim = 1 * h.eval 0 + 1 * h.eval 1) (fun d => d.1 = h.eval d.2) (cubic claim) := by
  let poly : E × E × E → E[X] := fun c =>
    C c.1 + C claim * X + C c.2.1 * (X * (X + 1)) + C c.2.2 * (X * (X + 1) ^ 2)
  have hdeg : ∀ c, (poly c).natDegree ≤ 3 := fun c => by
    simp only [poly]; compute_degree
  have hout : ∀ (c : E × E × E) (r : E), c.1 + r * (claim + (r + 1) * (c.2.1 + (r + 1) * c.2.2)) =
      (poly c).eval r := fun c r => by
    simp only [poly, eval_add, eval_C, eval_mul, eval_X, eval_pow, eval_one]; ring
  have hP : claim = 1 * h.eval 0 + 1 * h.eval 1 ↔ ∃ c, poly c = h := by
    have e := eval_eq_coeff_sum hh
    have hs := eq_const_add_shift hh
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at e hs
    constructor
    · intro hc
      refine ⟨(h.coeff 0, h.coeff 2, h.coeff 3), ?_⟩
      have hc0 : claim = h.coeff 1 + h.coeff 2 + h.coeff 3 := by
        rw [e 0, e 1] at hc
        linear_combination hc + h.coeff 0 * two_zero (E := E)
      simp only [poly, hc0, map_add]
      linear_combination -hs + (C (h.coeff 2) * X + C (h.coeff 3) * X + C (h.coeff 3) * X ^ 2) *
        (CharTwo.two_eq_zero : (2 : E[X]) = 0)
    · rintro ⟨c, hc⟩
      have s0 := hout c 0
      have s1 := hout c 1
      rw [hc] at s0 s1
      linear_combination s0 + s1 - (c.1 + c.2.1 + 2 * c.2.2) * two_zero (E := E)
  exact tracks_poly hB (by norm_num) (by have := hB.low; omega) poly hdeg h hh hP hout

theorem tracks_column (hB : Bounds E D κ δ) (claim : E) (h : E[X]) (hh : h.natDegree ≤ 2) :
    Tracks κ δ (claim = 1 * h.eval 0 + 1 * h.eval 1) (fun d => d.1 = h.eval d.2)
      (column claim) := by
  let poly : E × E → E[X] := fun c => C c.1 + C claim * X + C c.2 * (X + X ^ 2)
  have hdeg : ∀ c, (poly c).natDegree ≤ 2 := fun c => by simp only [poly]; compute_degree
  have hout : ∀ (c : E × E) (r : E), c.1 + r * (claim + c.2 + r * c.2) = (poly c).eval r :=
    fun c r => by simp only [poly, eval_add, eval_C, eval_mul, eval_X, eval_pow]; ring
  have hP : claim = 1 * h.eval 0 + 1 * h.eval 1 ↔ ∃ c, poly c = h := by
    have e := eval_eq_coeff_sum hh
    have hs := eq_const_add_shift hh
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at e hs
    constructor
    · intro hc
      refine ⟨(h.coeff 0, h.coeff 2), ?_⟩
      have hc0 : claim = h.coeff 1 + h.coeff 2 := by
        rw [e 0, e 1] at hc
        linear_combination hc + h.coeff 0 * two_zero (E := E)
      simp only [poly, hc0, map_add]
      linear_combination -hs + (C (h.coeff 2) * X) * (CharTwo.two_eq_zero : (2 : E[X]) = 0)
    · rintro ⟨c, hc⟩
      have s0 := hout c 0
      have s1 := hout c 1
      rw [hc] at s0 s1
      linear_combination s0 + s1 - (c.1 + c.2) * two_zero (E := E)
  exact tracks_poly hB (by norm_num) (by have := hB.low; omega) poly hdeg h hh hP hout

def chi5 {R : Type} [CommRing R] (B : Fin 5 → R) (x : Fin 5) : R :=
  B x + B (x + 2) + B (x + 1) * B (x + 2)

theorem tracks_close (hB : Bounds E D κ δ) (w B : Fin 5 → E) (claim rest : E) :
    Tracks κ δ (claim = ∑ x, w x * chi5 B x + rest)
      (fun d => d.1 = ∑ x : Fin 5, d.2 ^ (x.1 + 1) * B x + rest) (close w claim) := by
  let poly : (Fin 5 → E) → E[X] := fun m =>
    C (claim + ∑ x, w x * (m x + m (x + 2) + m (x + 1) * m (x + 2))) +
      ∑ i : Fin 5, C (m i) * X ^ (i.1 + 1)
  let h : E[X] := C rest + ∑ i : Fin 5, C (B i) * X ^ (i.1 + 1)
  have hdeg : ∀ m, (poly m).natDegree ≤ 5 := fun m =>
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      (natDegree_shift_sum m))
  have hh : h.natDegree ≤ 5 := (natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_C]; exact Nat.zero_le _) (natDegree_shift_sum B))
  have hsum : ∀ (m : Fin 5 → E) (η : E), (∑ i : Fin 5, C (m i) * X ^ (i.1 + 1)).eval η =
      ∑ x : Fin 5, η ^ (x.1 + 1) * m x := fun m η => by
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hout : ∀ (m : Fin 5 → E) (η : E),
      claim + ∑ x, w x * (m x + m (x + 2) + m (x + 1) * m (x + 2)) +
        ∑ x : Fin 5, η ^ (x.1 + 1) * m x = (poly m).eval η := fun m η => by
    simp only [poly, eval_add, eval_C, hsum]
  have cf : ∀ (c : E) (m : Fin 5 → E) (x : Fin 5),
      (C c + ∑ i : Fin 5, C (m i) * X ^ (i.1 + 1)).coeff (x.1 + 1) = m x := fun c m x => by
    rw [coeff_add, coeff_C, if_neg (Nat.succ_ne_zero _), zero_add, coeff_shift_sum,
      dif_pos ⟨Nat.succ_pos _, x.2⟩]
    rfl
  have c0 : ∀ (c : E) (m : Fin 5 → E), (C c + ∑ i : Fin 5, C (m i) * X ^ (i.1 + 1)).coeff 0 = c :=
    fun c m => by rw [coeff_add, coeff_C, if_pos rfl, coeff_shift_sum, dif_neg (by omega), add_zero]
  have hP : claim = ∑ x, w x * chi5 B x + rest ↔ ∃ m, poly m = h := by
    simp only [chi5]
    constructor
    · intro hc
      refine ⟨B, ?_⟩
      have : claim + ∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) = rest := by
        linear_combination hc +
          (∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2))) * two_zero (E := E)
      simp only [poly, h, this]
    · rintro ⟨m, hm⟩
      have hmB : m = B := funext fun x =>
        (cf _ m x).symm.trans ((congrArg (fun p : E[X] => p.coeff (x.1 + 1)) hm).trans (cf _ B x))
      have h0 := (c0 _ m).symm.trans ((congrArg (fun p : E[X] => p.coeff 0) hm).trans (c0 _ B))
      rw [hmB] at h0
      linear_combination h0 -
        (∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2))) * two_zero (E := E)
  refine (tracks_poly hB (by norm_num) hB.low poly hdeg h hh hP hout).congr Iff.rfl fun d => ?_
  simp only [h, eval_add, eval_C, hsum]
  rw [add_comm rest]

def DegIn (n k : ℕ) (G : (ℕ → E) → E) : Prop :=
  ∀ p, ∃ h : E[X], h.natDegree ≤ n ∧ ∀ r, G (Function.update p k r) = h.eval r

section Degrees
variable {n m k : ℕ} {G H : (ℕ → E) → E}
omit [Fintype E] [CharP E 2]

theorem DegIn.mono (h : DegIn n k G) (hn : n ≤ m) : DegIn m k G := fun p =>
  let ⟨q, hq, he⟩ := h p
  ⟨q, hq.trans hn, he⟩

theorem degIn_const (c : E) : DegIn 0 k fun _ => c := fun _ => ⟨C c, by simp, by simp⟩

theorem degIn_of_indep (h : ∀ p r, G (Function.update p k r) = G p) : DegIn 0 k G := fun p =>
  ⟨C (G p), by simp, by simp [h]⟩

theorem degIn_coord_ne {i : ℕ} (h : i ≠ k) : DegIn 0 k fun p : ℕ → E => p i :=
  degIn_of_indep fun _ _ => Function.update_of_ne h _ _

theorem degIn_coord (i : ℕ) : DegIn 1 k fun p : ℕ → E => p i := by
  by_cases h : i = k
  · subst h
    exact fun p => ⟨X, natDegree_X_le, by simp⟩
  · exact (degIn_coord_ne h).mono (by norm_num)

theorem DegIn.add (hG : DegIn n k G) (hH : DegIn n k H) : DegIn n k fun p => G p + H p := fun p =>
  let ⟨q, hq, he⟩ := hG p
  let ⟨q', hq', he'⟩ := hH p
  ⟨q + q', (natDegree_add_le _ _).trans (max_le hq hq'), fun r => by simp [he, he']⟩

theorem DegIn.mul (hG : DegIn n k G) (hH : DegIn m k H) : DegIn (n + m) k fun p => G p * H p :=
  fun p =>
  let ⟨q, hq, he⟩ := hG p
  let ⟨q', hq', he'⟩ := hH p
  ⟨q * q', natDegree_mul_le.trans (add_le_add hq hq'), fun r => by simp [he, he']⟩

theorem DegIn.sum {ι : Type} (s : Finset ι) {F : ι → (ℕ → E) → E} (h : ∀ i ∈ s, DegIn n k (F i)) :
    DegIn n k fun p => ∑ i ∈ s, F i p := by
  induction s using Finset.induction_on with
  | empty => simpa using (degIn_const (0 : E)).mono (Nat.zero_le n)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem DegIn.list_sum {ι : Type} (l : List ι) {F : ι → (ℕ → E) → E}
    (h : ∀ i ∈ l, DegIn n k (F i)) : DegIn n k fun p => (l.map fun i => F i p).sum := by
  induction l with
  | nil => simpa using (degIn_const (0 : E)).mono (Nat.zero_le n)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem degIn_eqv_out {s len : ℕ} (j : ℕ) (h : k < s ∨ s + len ≤ k) :
    DegIn 0 k fun p : ℕ → E => eqv len (fun b => p (s + b)) j :=
  degIn_of_indep fun p r => eqv_congr (n := len)
    (fun b hb => Function.update_of_ne (show s + b ≠ k by omega) r p) j

theorem degIn_eqv (s len j : ℕ) :
    DegIn 1 k fun p : ℕ → E => eqv len (fun b => p (s + b)) j := by
  induction len with
  | zero => simpa [eqv] using (degIn_const (1 : E)).mono (Nat.zero_le 1)
  | succ len ih =>
    have e : (fun p : ℕ → E => eqv (len + 1) (fun b => p (s + b)) j) = fun p =>
        eqv len (fun b => p (s + b)) j *
          if j.testBit len then p (s + len) else 1 + p (s + len) := by
      funext p
      simp only [eqv, Finset.prod_range_succ]
    rw [e]
    by_cases hk : s + len = k
    · have h1 : DegIn 1 k fun p : ℕ → E => if j.testBit len then p (s + len) else 1 + p (s + len) := by
        split_ifs
        · exact degIn_coord _
        · exact ((degIn_const 1).mono (Nat.zero_le 1)).add (degIn_coord _)
      exact (degIn_eqv_out j (Or.inr hk.le)).mul h1
    · have h0 : DegIn 0 k fun p : ℕ → E => if j.testBit len then p (s + len) else 1 + p (s + len) :=
        degIn_of_indep fun p r => by rw [Function.update_of_ne hk]
      exact ih.mul h0

theorem degIn_eqv_low (len j : ℕ) : DegIn 1 k fun p : ℕ → E => eqv len p j := by
  simpa using degIn_eqv (E := E) (k := k) 0 len j

theorem degIn_eqv_low_out {len : ℕ} (j : ℕ) (h : len ≤ k) :
    DegIn 0 k fun p : ℕ → E => eqv len p j := by
  simpa using degIn_eqv_out (E := E) (k := k) (s := 0) (len := len) j (Or.inr (by omega))

end Degrees

theorem tracks_rounds {round : ℕ → E → Prot (E × E)} (a b : ℕ → E) (deg : ℕ → ℕ) (n : ℕ)
    (hround : ∀ k < n, ∀ (claim : E) (h : E[X]), h.natDegree ≤ deg k →
      Tracks κ δ (claim = a k * h.eval 0 + b k * h.eval 1) (fun d => d.1 = h.eval d.2)
        (round k claim))
    (G : (ℕ → E) → E) (hG : ∀ k < n, DegIn (deg k) k G) (claim : E) :
    Tracks κ δ (claim = ∑ j ∈ range (2 ^ n),
        (∏ k ∈ range n, if j.testBit k then b k else a k) * G (bitsOf j))
      (fun o => o.1 = G o.2) (rounds round claim n) := by
  induction n generalizing G with
  | zero =>
    have e : (bitsOf 0 : ℕ → E) = 0 := by funext b; simp [bitsOf]
    unfold rounds
    exact tracks_ret (by simp [e])
  | succ n ih =>
    let G' : (ℕ → E) → E := fun p =>
      a n * G (Function.update p n 0) + b n * G (Function.update p n 1)
    have hupd : ∀ (c : E), ∀ k < n, DegIn (deg k) k fun p => G (Function.update p n c) := by
      intro c k hk p
      obtain ⟨q, hq, he⟩ := hG k (by omega) (Function.update p n c)
      exact ⟨q, hq, fun r => by rw [← he r, Function.update_comm (by omega)]⟩
    have hG' : ∀ k < n, DegIn (deg k) k G' := fun k hk =>
      (((degIn_const (a n)).mul (hupd 0 k hk)).add
        ((degIn_const (b n)).mul (hupd 1 k hk))).mono (by omega)
    have h1 := ih (fun k hk => hround k (by omega)) G' hG'
    unfold rounds
    refine (h1.bind fun o => ?_).congr ?_ fun _ => Iff.rfl
    · obtain ⟨q, hq, he⟩ := hG n (by omega) o.2
      refine ((hround n (by omega) o.1 q hq).congr (by simp only [G', he]) fun _ => Iff.rfl).bind
        fun d => tracks_ret (by simp only [he])
    · have e2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      rw [e2, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Eq.congr_right (Finset.sum_congr rfl fun j hj => ?_)
      have hj' : j < 2 ^ n := Finset.mem_range.1 hj
      have hn0 : j.testBit n = false := Nat.testBit_lt_two_pow hj'
      have hn1 : (2 ^ n + j).testBit n = true := by rw [Nat.testBit_two_pow_add_eq, hn0]; rfl
      have hlow : ∀ k < n, (2 ^ n + j).testBit k = j.testBit k := fun k hk =>
        Nat.testBit_two_pow_add_gt hk j
      have b0 : Function.update (bitsOf j : ℕ → E) n 0 = bitsOf j := by
        rw [Function.update_eq_self_iff]; simp [bitsOf, hn0]
      have b1 : Function.update (bitsOf j : ℕ → E) n 1 = bitsOf (2 ^ n + j) := by
        funext k
        rcases lt_trichotomy k n with hk | rfl | hk
        · rw [Function.update_of_ne hk.ne]; simp only [bitsOf, hlow k hk]
        · simp [bitsOf, hn1]
        · have hp : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          rw [Function.update_of_ne hk.ne']
          simp only [bitsOf]
          rw [Nat.testBit_lt_two_pow (by omega : j < 2 ^ k),
            Nat.testBit_lt_two_pow (by omega : 2 ^ n + j < 2 ^ k)]
      have hprod : (∏ k ∈ range n, if (2 ^ n + j).testBit k then b k else a k) =
          ∏ k ∈ range n, if j.testBit k then b k else a k :=
        Finset.prod_congr rfl fun k hk => by rw [hlow k (Finset.mem_range.1 hk)]
      simp only [G', Finset.prod_range_succ, b0, b1, hn0, hn1, hprod]
      simp
      ring

end Aggregate.Iop.Keccak
