import Mathlib
import OracleModel
import OnePassMeasurement
/-! One rewind, for attackers on a purified oracle. -/
open Finset Real
noncomputable section
namespace RealClock
open Classical OneRewindBound
variable {C : Type} [NormedAddCommGroup C] [InnerProductSpace ℝ C] {Y R A : Type} [Fintype Y] [Fintype R] [Fintype A]
  {T0 : ℕ} {Qs : Finset ℕ}
theorem Proj.to {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : E →ₗ[ℝ] E} (h : RealClock.Proj P) :
    OneRewindBound.Proj P := ⟨h.sym, h.idem⟩
namespace Attacker
variable (a : Attacker Y R A C T0 Qs)
/-- The steps undone, from the last to the first. -/
def back (n : ℕ) : Sp Y R A C ≃ₗᵢ[ℝ] Sp Y R A C := if n < T0 then (a.step (T0 - 1 - n)).symm else .refl ℝ _
def named (pt : A → Y) (y : Y) : ℕ → Sp Y R A C →ₗ[ℝ] Sp Y R A C
  | 0 => a.names pt y T0
  | n + 1 => if n < T0 then a.names pt y (T0 - 1 - n) else 0
theorem symm_comm {X : Sp Y R A C →ₗ[ℝ] Sp Y R A C} {t} (h : ∀ x, X (a.step t x) = a.step t (X x)) (x) :
    X ((a.step t).symm x) = (a.step t).symm (X x) := (a.step t).injective (by rw [← h]; simp)
theorem back_cell (p : (Y → R) → Prop) (n x) : pj p (a.back n x) = a.back n (pj p x) := by
  rw [back]; split_ifs
  · exact a.symm_comm (fun x => by ext1 f; simp only [pj_ap, step_ap]; split_ifs <;> simp) x
  · rfl
theorem ev_back (c : ℝ) (n : ℕ) (hn : n ≤ T0) : ev a.back (c • a.final) n = c • a.upto (T0 - n) a.start := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ev, ih (by omega), back, if_pos (by omega), show T0 - n = T0 - 1 - n + 1 by omega,
      show T0 - (n + 1) = T0 - 1 - n by omega]
    simp [upto]
theorem block' (pt : A → Y) (y : Y) {Val : Finset R} (hV : Val.Nonempty) (w : (Y → R) → A → Prop)
    (w1 : ∀ f b, w f b → pt b = y ∧ f y ∈ Val) :
    OneRewindBound.Block a.back (unif y Val) (pj (· y ∈ Val)) (pr w) (a.named pt y) where
  hP := (unif_proj y hV).to
  hV := (pj_proj _).to
  hPi := (blk_proj fun _ => pj_proj _).to
  hX n := by
    cases n <;> rw [named]
    · exact (blk_proj fun _ => pj_proj _).to
    · split_ifs; exacts [(blk_proj fun _ => pj_proj _).to, Proj.zero.to]
  VW := a.back_cell _
  XP n x := by
    cases n <;> rw [named]
    · exact unif_blk y _ _ x
    · split_ifs; exacts [unif_blk y _ _ x, (map_zero _).symm]
  XV n x := by
    have : ∀ t, a.names pt y t (pj (· y ∈ Val) x) = pj (· y ∈ Val) (a.names pt y t x) := fun t => by
      ext1 f; simp only [names, blk_ap, pj_ap]; split_ifs <;> simp
    cases n <;> rw [named]
    · exact this _
    · split_ifs; exacts [this _, (map_zero _).symm]
  XW n x := by
    rw [named, back]; split_ifs
    exacts [a.symm_comm (a.names_step pt y (by omega)) x, rfl]
  off n x h := by
    rw [named] at h; rw [back]; split_ifs at h ⊢
    · refine (a.step (T0 - 1 - n)).injective ?_
      rw [← a.unif_step pt y Val (by omega) _ (by rw [a.symm_comm (a.names_step pt y (by omega)), h, map_zero])]
      simp
    · rfl
  VPi x := by
    ext1 f; ext1 b
    by_cases c : f y ∈ Val <;> simp only [pr, blk_ap, pj_ap, c, if_true, if_false]
    exact (if_neg fun d => c (w1 f b d).2).symm
  XPi x := by
    ext1 f; ext1 b
    simp only [pr, named, names, blk_ap, pj_ap, lt_irrefl, if_false]; split_ifs with c d d
    exacts [rfl, rfl, absurd (w1 f b d).1 c, rfl]
theorem names_sum' (pt t) (z : Sp Y R A C) : ∑ y, ‖a.names pt y t z‖^2 ≤ if t < T0 ∧ t ∉ Qs then 0 else ‖z‖^2 := by
  simpa [frame_norm] using a.names_sum pt t (a.upto T0 ((a.upto t).symm z))
end Attacker
namespace Scheme
variable {K Mg D : Type} [Fintype K] [Fintype Mg] (S : Scheme K Y R A Mg D) (w : K → ℝ) (a : K → Attacker Y R A C T0 Qs)
/-- Undo the steps in reverse order, measuring P on the cell of y before the first and after each: the chance of an
acceptance if m is left alone, minus that if it is measured. -/
def rewindAdvantage : ℝ := ∑ k, ∑ y, (acc (a k).back (unif y univ) T0 (S.sub w a k y)
  - ∑ m, acc (a k).back (unif y univ) T0 (S.holds m (S.sub w a k y)))
theorem rewind_bound (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (hV : S.Val.Nonempty) {ε q b : ℝ}
    (ε0 : 0 ≤ ε) (hE : S.HypE ε) (hq : #Qs ≤ q) (b0 : 0 ≤ b) (hb : b ≤ S.winProb w a) :
    b^2 / (q+1) - 4 * (q+1) * (S.ϖ * ε) * b ≤ |S.rewindAdvantage w a| := by
  have : Nonempty R := hV.to_subtype.map Subtype.val
  have q0 : 0 ≤ q := le_trans (Nat.cast_nonneg _) hq
  have c0 : (0:ℝ) < #(univ : Finset R) := by exact_mod_cast Fintype.card_pos
  have e0 : 0 ≤ S.ϖ * ε := mul_nonneg (by unfold ϖ; positivity) ε0
  have ev' : S.ϖ * ε * #(univ : Finset R) = ε * #S.Val := by
    rw [ϖ, ← card_univ]; field_simp
  have nm : ∀ t (U : K → Sp Y R A C), (∀ k, ‖U k‖^2 = w k) → ∑ i : K × Y, ‖(a i.1).names S.pt i.2 t (U i.1)‖^2
      ≤ if t < T0 ∧ t ∉ Qs then 0 else 1 := fun t U h => by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun k _ => (a k).names_sum' S.pt t (U k)).trans ?_
    split_ifs
    exacts [by simp, ((sum_congr rfl fun k _ => h k).trans w1).le]
  have φ : ∀ k, ‖√(w k) • (a k).final‖^2 = w k := fun k => by
    rw [norm_smul, mul_pow, (a k).final_norm, mul_one, norm_eq_abs, sq_abs, sq_sqrt (w0 k)]
  have k := message_measure_bound T0 (fun i : K × Y => (a i.1).back) (fun i => unif i.2 univ) (fun i => pj (· i.2 ∈ (univ : Finset R)))
    (fun i => S.won i.1 i.2) (fun i => (a i.1).named S.pt i.2) (fun _ => S.holds)
    (fun i m => pj (· i.2 ∈ {ρ ∈ S.Val | ∃ b, S.pt b = i.2 ∧ S.msg b = m ∧ S.Win i.1 b ρ}))
    (fun i => √(w i.1) • (a i.1).final) q (S.ϖ * ε) (S.winProb w a) q0 e0
    (fun i => (a i.1).block' S.pt i.2 univ_nonempty _ fun _ _ c => ⟨c.1, mem_univ _⟩)
    (fun i => by
      rw [(a i.1).ev_back _ _ le_rfl, Nat.sub_self, map_smul, map_smul]
      congr 1; ext1 f
      show unif i.2 univ (pj _ (a i.1).start) f = pj _ (a i.1).start f
      simp only [unif_ap, pj_ap, Function.update_self, Attacker.start]
      split_ifs
      · rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ c0.ne', one_smul]
      · rfl)
    ((nm T0 _ φ).trans (by simp))
    (by
      rw [sum_comm]
      refine (sum_le_sum (g := fun n => if T0 - 1 - n ∈ Qs then 1 else 0) fun n hn => ?_).trans ?_
      · have hn := mem_range.1 hn
        simp only [Attacker.named, if_pos hn]
        refine (nm _ (fun k => ev (a k).back (√(w k) • (a k).final) (n+1)) fun k => by rw [ev_norm, φ]).trans ?_
        by_cases c : T0 - 1 - n ∈ Qs <;> simp [c, show T0 - 1 - n < T0 by omega]
      · rw [sum_range_reflect (fun t => if t ∈ Qs then (1:ℝ) else 0), sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
        exact le_trans (by exact_mod_cast card_le_card inter_subset_right) hq)
    (by rw [Fintype.sum_prod_type]; rfl)
    (fun i x => by simp only [holds, pr, nsq (ι := Y → R), blk_ap]; rw [sum_comm]; simp only [pj_fib, le_refl])
    (fun i m x => by
      ext1 f; ext1 b; simp only [Attacker.named, Attacker.names, holds, pr, blk_ap, pj_ap]; split_ifs <;> rfl)
    (fun i m x => S.in_bad i.1 i.2 m x) (fun i m => (a i.1).back_cell _)
    (fun i m x => (sparse (unif_proj i.2 univ_nonempty) (pj_proj _) (by positivity) (unif_cell i.2 (subset_univ _)) x).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ c0).2 ((hE _ _ _).trans_eq ev'.symm)) (sq_nonneg _)))
    (insert 0 ((Qs.filter (· < T0)).image (T0 - ·)))
    (fun n m => by
      simp only [mem_insert, mem_image] at m
      rcases m with rfl | ⟨t, -, rfl⟩ <;> exact mem_range.2 (by omega))
    (fun i n hn m => by
      simp only [mem_insert, mem_image, mem_filter, not_or, not_exists, not_and, and_imp] at m
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m.1
      have hn : n < T0 := by have := mem_range.1 hn; omega
      have q : T0 - 1 - n ∉ Qs := fun q => m.2 _ q (by omega) (by omega)
      rw [Attacker.named, if_pos hn]
      ext1 x; ext1 f; ext1 b; simp [Attacker.names, pj_ap, q, show T0 - 1 - n < T0 by omega])
  rw [← sum_sub_distrib, Fintype.sum_prod_type] at k
  have m : (#(insert 0 ((Qs.filter (· < T0)).image (T0 - ·))) : ℝ) ≤ q + 1 := by
    have := (card_insert_le 0 ((Qs.filter (· < T0)).image (T0 - ·))).trans
      (Nat.succ_le_succ (card_image_le.trans (card_filter_le _ _)))
    have : (#(insert 0 ((Qs.filter (· < T0)).image (T0 - ·))) : ℝ) ≤ #Qs + 1 := by exact_mod_cast this
    linarith
  generalize S.ϖ * ε = ε at k e0 ⊢
  rw [show b^2 / (q+1) - 4 * (q+1) * ε * b = b * (b / (q+1) - 4 * (q+1) * ε) by ring]
  rcases le_total (b / (q+1) - 4 * (q+1) * ε) 0 with c | c
  · exact (mul_nonpos_of_nonneg_of_nonpos b0 c).trans (abs_nonneg _)
  · refine le_trans ?_ (k.trans (le_abs_self _))
    have p := b0.trans hb
    calc _ ≤ S.winProb w a * (S.winProb w a / (q+1) - 4 * (q+1) * ε) := by gcongr
      _ = S.winProb w a ^ 2 / (q+1) - 4 * (q+1) * ε * S.winProb w a := by ring
      _ ≤ _ := by gcongr
theorem acc_range (hV : S.Val.Nonempty) (k y) (u : Sp Y R A C) :
    0 ≤ acc (a k).back (unif y univ) T0 u ∧ acc (a k).back (unif y univ) T0 u ≤ ‖u‖^2 :=
  ⟨sum_nonneg fun _ _ => sq_nonneg _, by
    have := st_norm (W := (a k).back) (unif_proj y (hV.mono (subset_univ _))).to u (T0+1)
    rw [acc]; linarith [sq_nonneg ‖st (a k).back (unif y univ) u (T0+1)‖]⟩
theorem test_range [FiniteDimensional ℝ C] (hV : S.Val.Nonempty) {q : ℝ} {T L : ℕ} (hT : T0 ≤ T) (T4 : 4000 ≤ T) (q0 : 0 ≤ q)
    (qT : q ≤ T) (k y) (u : Sp Y R A C) : 0 ≤ S.test a T L q k y u ∧ S.test a T L q k y u ≤ ‖u‖^2 := by
  have : Nonempty R := hV.to_subtype.map Subtype.val
  have c0 : (0:ℝ) < #S.Val := by exact_mod_cast hV.card_pos
  obtain ⟨p0, p1⟩ := pg_le (v := S.ϖ) q0 qT le_rfl (div_pos c0 (by exact_mod_cast Fintype.card_pos))
    (div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity))
  have t4 : (4000:ℝ) ≤ T := by exact_mod_cast T4
  have p2 : pg T q 1 S.ϖ ≤ 0.001 := p1.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hPi : RealClock.Proj (S.won k y : Sp Y R A C →ₗ[ℝ] _) := blk_proj fun _ => pj_proj _
  have hP := fun t => (a k).frame_proj t (unif_proj y hV)
  have hM : marked T0 Qs ⊆ range (T+1) := ((a k).marks S.pt y).1.trans (range_mono (Nat.succ_le_succ hT))
  obtain ⟨e, θ, s⟩ := spec_ex hPi hP hM p0.le p2
  rw [test, clock_walk hPi hP hM p0.le p2 s, ← ipJ (T := T) u, s.full]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ?_)) (sq_nonneg _),
    sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))⟩
  rw [norm_div, Complex.norm_natCast]
  refine div_le_one_of_le₀ ((norm_sum_le _ _).trans_eq ?_) (Nat.cast_nonneg _)
  rw [sum_congr rfl (g := fun _ => 1) fun n _ => by
    rw [show 4 * n * θ i * Complex.I = ((4 * n * θ i : ℝ) : ℂ) * Complex.I by push_cast; rfl, Complex.norm_exp_ofReal_mul_I]]
  simp
/-- The attacker never wins at one point with two messages. -/
def OneMessage : Prop := ∀ k y m m', S.holds m (S.sub w a k y) ≠ 0 → S.holds m' (S.sub w a k y) ≠ 0 → m = m'
variable {S w a} in
theorem OneMessage.sum (h : S.OneMessage w a) (k y) {f : Sp Y R A C → ℝ} (f0 : f 0 = 0) :
    f (S.sub w a k y) - ∑ m, f (S.holds m (S.sub w a k y)) = 0 := by
  have t : ∑ m, S.holds m (S.sub w a k y) = S.sub w a k y := by
    ext1 g; ext1 b; simp [holds, pr, pj_ap]
  by_cases e : ∃ m, S.holds m (S.sub w a k y) ≠ 0
  · obtain ⟨m, e⟩ := e
    have z : ∀ m' ≠ m, S.holds m' (S.sub w a k y) = 0 := fun m' ne => by_contra fun n => ne (h k y _ _ n e)
    rw [sum_eq_single m (fun m' _ => z m') (by simp)] at t
    rw [sum_eq_single m (fun m' _ ne => by rw [z m' ne, f0]) (by simp), t, sub_self]
  · simp only [not_exists, not_not] at e
    simp only [e, sum_const_zero] at t
    simp [← t, f0]
theorem holds_pre {k y m} (h : S.holds m (S.sub w a k y) ≠ 0) : S.h k m = S.dig y := by_contra fun n => h (by
  ext1 g; ext1 b
  simp only [holds, sub, won, pr, blk_ap, pj_ap, PiLp.zero_apply]
  split_ifs with c d
  exacts [absurd (c ▸ d.2.1) n, rfl, rfl])
end Scheme

/-- A constant hash and a proof whose message survives one challenge, with the valid answers V. -/
def grindScheme {R : Type} [Fintype R] (V : Finset R) : Scheme Unit Unit R R R Unit := { constScheme R with Val := V }
theorem reader_grinds {R : Type} [Fintype R] [AddGroup R] {V : Finset R} (hV : V.Nonempty) :
    (grindScheme V).HypE (1 / #V) ∧ (grindScheme V).winProb (fun _ => 1) (fun _ => reader R) = #V / Fintype.card R := by
  refine ⟨fun k y m => ?_, ?_⟩
  · have : (0:ℝ) < #V := by exact_mod_cast hV.card_pos
    simp only [grindScheme, constScheme, one_div, inv_mul_cancel₀ this.ne', Nat.cast_le_one]
    exact card_le_one.2 fun a x b y => by simp_all
  · letI : DecidableEq Unit := fun a b => propDecidable (a = b)
    have e : (grindScheme V).won () () (reader R).final = pj (· () ∈ V) (reader R).final := by
      ext1 f; ext1 b
      by_cases v : f () ∈ V
      · simp only [Scheme.won, pr, blk_ap, pj_ap, grindScheme, constScheme, v, if_true, true_and]
        split_ifs with c
        · rfl
        · have : -f () + b ≠ 0 := fun e => c (by simp [neg_add_eq_zero.1 e])
          have n : ¬ b = f () := fun e => this (by simp [e])
          simp [Attacker.final, Attacker.upto, Attacker.step_ap, Attacker.start, reader, ket, this, n]
      · simp [Scheme.won, pr, blk_ap, pj_ap, grindScheme, constScheme, v]
    have n : ∀ f, ‖(reader R).final f‖^2 = (Fintype.card R : ℝ)⁻¹ := fun f => by
      simp [Attacker.final, Attacker.upto, Attacker.step_ap, Attacker.start, norm_smul, (reader R).unit]
    simp only [Scheme.winProb, Scheme.sub, univ_unique, sum_singleton, sqrt_one, one_smul]
    rw [e, nsq, sum_congr rfl (g := fun f => if f () ∈ V then (Fintype.card R : ℝ)⁻¹ else 0) fun f _ => by
      rw [pj_ap]; split_ifs; exacts [n f, by simp]]
    rw [← (Equiv.funUnique Unit R).symm.sum_comp]
    simp [div_eq_mul_inv]
end RealClock
