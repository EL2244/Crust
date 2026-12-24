import Ml87.Glaze.Game.Proof.Premises.Defs
import Ml87.Glaze.JointTest.Proof.Steering
import Ml87.Glaze.Common.Tools.RingConj
-- A copy of `Glaze.Game.Proof.Premises.Rows` at the constants of ML-DSA-87.
/-! # The rows, the key check and the sums of rests -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {n : Numbers} {U : PieceSet Γ.ρ}
/-- What the proofs read of a row. -/
structure RowFacts (ρ : Row) : Prop where
  t : 1 ≤ ρ.T' ∧ ρ.T' ≤ ρ.N
  m : ρ.m ≤ 9
  B : 0.035 ≤ ρ.B ∧ ρ.B ≤ 0.158
  dev : 20000 ≤ ρ.dev.1 ∧ 3800 ≤ ρ.dev.2
  scale : 0 < ρ.scale
theorem rows_nat : ∀ ρ ∈ rows, (1 ≤ ρ.T' ∧ ρ.T' ≤ ρ.N) ∧ ρ.m ≤ 9 ∧ (354 ≤ ρ.bt ∧ ρ.bt ≤ 1570) ∧ (1 ≤ ρ.m₀ ∧ ρ.m₀ ≤ 12) ∧
    20000 ^ 2 * ρ.T' ≤ ρ.dev₁ ^ 2 ∧ (12 * 3800 ^ 2 + 4092 ^ 2) * ρ.T' ≤ 12 * ρ.dev₂ ^ 2 := by
  decide +kernel
/-- The threshold `T`, the number `T'` of signers and the number `N` of parties. -/
theorem rows_threshold : ∀ ρ ∈ rows, 0 < ρ.T ∧ ρ.T ≤ ρ.T' ∧ ρ.T' ≤ ρ.N := by decide +kernel
theorem rowFacts {ρ : Row} (h : ρ ∈ rows) : RowFacts ρ := by
  obtain ⟨t, m, ⟨b1, b2⟩, ⟨m1, m2⟩, d1, d2⟩ := rows_nat ρ h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have T : (0 : ℝ) < ρ.T' := Nat.cast_pos.2 t.1
  have m1 : (1 : ℝ) ≤ ρ.m₀ := by exact_mod_cast m1
  have m2 : (ρ.m₀ : ℝ) ≤ 12 := by exact_mod_cast m2
  have b1 : (354 : ℝ) ≤ ρ.bt := by exact_mod_cast b1
  have b2 : (ρ.bt : ℝ) ≤ 1570 := by exact_mod_cast b2
  have d1 : (20000 : ℝ) ^ 2 * ρ.T' ≤ ρ.dev₁ ^ 2 := by exact_mod_cast d1
  have d2 : (12 * 3800 ^ 2 + 4092 ^ 2 : ℝ) * ρ.T' ≤ 12 * ρ.dev₂ ^ 2 := by exact_mod_cast d2
  have s : 100000 ≤ ρ.scale := by
    rw [Row.scale, le_div_iff₀ (by positivity)]
    nlinarith
  have s0 : 0 < ρ.scale := by linarith
  have f1 := Int.floor_le (ρ.scale * ρ.bt / 10000)
  have f2 := Int.lt_floor_add_one (ρ.scale * ρ.bt / 10000)
  refine ⟨t, m, ⟨?_, ?_⟩, ⟨le_sqrt_of_sq_le ?_, le_sqrt_of_sq_le ?_⟩, s0⟩
  · rw [Row.B, Row.b, le_div_iff₀ s0]; nlinarith
  · rw [Row.B, Row.b, div_le_iff₀ s0]; nlinarith
  · rwa [le_div_iff₀ T]
  · rw [le_div_iff₀ (by positivity)]; linarith
theorem set_card (h : Γ.Δ.OnRows) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row #S).T') :
    1 ≤ #(S \ U.1) ∧ #(S \ U.1) ≤ Γ.ρ.m ∧ #(S \ U.1) + #(S ∩ U.1) = (Γ.row #S).T' := by
  have t : 1 ≤ (Γ.row #S).T' ∧ (Γ.row #S).T' ≤ Γ.ρ.N := (rowFacts (h #S)).t
  have u : 0 < Γ.ρ.T ∧ Γ.ρ.T ≤ (Γ.row #S).T' ∧ (Γ.row #S).T' ≤ Γ.ρ.N := rows_threshold _ (h #S)
  have a := (card_sdiff_add_card_inter S U.1).trans hS
  have b := (card_le_card (inter_subset_right (s₁ := S) (s₂ := U.1))).trans_eq U.2
  have c : #(S \ U.1) ≤ #(univ \ U.1) := card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
  rw [card_univ_diff, U.2, Fintype.card_fin] at c
  rw [Row.m]
  omega
/-- At most `T - 1` signers are in `U`. -/
theorem set_fewest (h : Γ.Δ.OnRows) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row #S).T') : (Γ.row #S).fewest ≤ #(S \ U.1) := by
  have u : 0 < Γ.ρ.T ∧ Γ.ρ.T ≤ (Γ.row #S).T' ∧ (Γ.row #S).T' ≤ Γ.ρ.N := rows_threshold _ (h #S)
  have a := (card_sdiff_add_card_inter S U.1).trans hS
  have b := (card_le_card (inter_subset_right (s₁ := S) (s₂ := U.1))).trans_eq U.2
  show (Γ.row #S).T' - Γ.ρ.T + 1 ≤ _
  omega
theorem crew_fewest (h : Γ.Δ.OnRows) (A : Team Γ) : (Γ.row #A.1.1).fewest ≤ #(A.1.1 \ U.1) := set_fewest h A.1.2.1
theorem crew_card (h : Γ.Δ.OnRows) (A : Team Γ) :
    1 ≤ #(A.1.1 \ U.1) ∧ #(A.1.1 \ U.1) ≤ Γ.ρ.m ∧ #(A.1.1 \ U.1) + #(A.1.1 ∩ U.1) = (Γ.row #A.1.1).T' := set_card h A.1.2.1
theorem lead_in (h : Γ.Δ.OnRows) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row #S).T') (j) : lead U S j ∈ S \ U.1 := by
  rw [lead]
  split_ifs with c
  · exact c
  · obtain ⟨a, ha⟩ := min_of_nonempty (card_pos.1 (set_card (U := U) h hS).1)
    rw [ha, WithTop.untopD_coe]
    exact mem_of_min ha
theorem lead_mem (h : Γ.Δ.OnRows) (A : Team Γ) : lead U A.1.1 A.2 ∈ A.1.1 \ U.1 := lead_in h A.1.2.1 _
theorem real_add (a b : Pair) : real (a + b) = real a + real b :=
  Prod.ext (funext fun _ => Int.cast_add ..) (funext fun _ => Int.cast_add ..)
theorem real_nsmul (k : ℕ) (a : Pair) : real (k • a) = (k : ℝ) • real a := by
  induction k with
  | zero => exact Prod.ext (funext fun _ => by simp [real]) (funext fun _ => by simp [real])
  | succ k ih => rw [succ_nsmul, real_add, ih, Nat.cast_succ, add_smul, one_smul]
/-- A sum over pieces, with the piece of `U` set apart. -/
theorem sum_update_piece {s : Finset (PieceSet Γ.ρ)} (hU : U ∈ s) (f : PieceSet Γ.ρ → Pair → Pair) (f0 : f U 0 = 0)
    (p : PieceSet Γ.ρ → Pair) : ∑ V ∈ s, f V (p V) = f U (p U) + ∑ V ∈ s, f V (Function.update p U 0 V) := by
  rw [← add_sum_erase s _ hU, ← add_sum_erase s _ hU, Function.update_self, f0, zero_add]
  exact congrArg _ (sum_congr rfl fun V hV => by rw [Function.update_of_ne (ne_of_mem_erase hV)])
theorem sums (h : Γ.Δ.OnRows) (Z : ℝ) (d : Deal Γ.ρ) (A : Team Γ) :
    ∑ i ∈ A.1.1 \ U.1, realRest Γ d A.1.1 i = real d.secret + (Γ.test U Z).off ((Γ.test U Z).seen d) A := by
  obtain ⟨c1, c2, -⟩ := crew_card (U := U) h A
  set o : Deal Γ.ρ := ⟨Function.update d.piece U 0, d.estimate⟩ with ho
  have dvd : #(A.1.1 \ U.1) ∣ Γ.ρ.D := dvd_lcm (f := id) (mem_Icc.2 ⟨c1, c2⟩)
  have D0 : (Γ.ρ.D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp only [id]; omega)
  have s : d.secret = d.piece U + o.secret := by
    rw [Deal.secret, Deal.secret, sum_update_piece (mem_univ U) (fun _ x => x) rfl, add_sub_assoc]
  have r (i) (hi : i ∈ A.1.1 \ U.1) : Γ.Δ.rest d A.1.1 i = (Γ.ρ.D / #(A.1.1 \ U.1)) • d.piece U + Γ.Δ.rest o A.1.1 i := by
    have := sum_update_piece (s := {V | i ∉ V.1}) (U := U) (by simpa using (mem_sdiff.1 hi).2)
      (fun V x => (Γ.ρ.D / #(A.1.1 \ V.1)) • if i ∈ V.1 then 0 else x) (by simp) d.piece
    rw [if_neg (mem_sdiff.1 hi).2] at this
    rw [Dealer.rest, Dealer.rest, ← add_sub_assoc]
    exact congrArg₂ (· - ·) this rfl
  show _ = real d.secret + (∑ i ∈ A.1.1 \ U.1, realRest Γ o A.1.1 i - real o.secret)
  rw [s, real_add, add_assoc, add_sub_cancel]
  simp only [realRest]
  rw [sum_congr rfl fun i hi => by rw [r i hi, real_add, smul_add], sum_add_distrib, sum_const, real_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, mul_right_comm, ← Nat.cast_mul, Nat.mul_div_cancel' dvd, mul_inv_cancel₀ D0, one_smul]
theorem even {ρ : Row} (h : ρ ∈ rows) {A : Mat} (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A) :
    Smoothing.Even (2⁻¹ ^ 110) (ρ.dev.1 / √2) (ρ.dev.2 / √2) A := by
  obtain ⟨d1, d2⟩ := (rowFacts h).dev
  have a : √2 ≤ 2 := sqrt_le_iff.2 (by norm_num)
  have b : √32 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  have r : (0 : ℝ) < √2 := by positivity
  refine fun w u h1 h2 => e w u (fun i => le_trans ?_ (h1 i)) fun i => le_trans ?_ (h2 i) <;> rw [le_div_iff₀ r] <;> nlinarith
variable {ρ : Row} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal}
theorem dev_sq (h : ρ ∈ rows) : √(ρ.dev.1 ^ 2 - 16 ^ 2) ^ 2 = ρ.dev.1 ^ 2 - 16 ^ 2 ∧ √(ρ.dev.2 ^ 2 - 16 ^ 2) ^ 2 = ρ.dev.2 ^ 2 - 16 ^ 2 ∧
    32 * 941 ^ 2 < ρ.dev.1 ^ 2 - 16 ^ 2 ∧ 1200 ^ 2 < ρ.dev.2 ^ 2 - 16 ^ 2 := by
  obtain ⟨d1, d2⟩ := (rowFacts h).dev
  exact ⟨sq_sqrt (by nlinarith), sq_sqrt (by nlinarith), by nlinarith, by nlinarith⟩
theorem inRange (h : ρ ∈ rows) : (ρ.checked x κ).InRange := by
  obtain ⟨e1, e2, l1, l2⟩ := dev_sq h
  refine ⟨fun p => ?_, le_max_of_le_left (by positivity), max_lt ?_ ?_, le_trans (by norm_num) (rowFacts h).B.1⟩
  · simp only [Row.checked]
    split_ifs <;> exact sqrt_pos.2 (by linarith)
  · rw [e2]; exact (div_lt_one (by linarith)).2 l2
  · rw [e1]; exact (div_lt_one (by linarith)).2 l1
/-- A rest that passes the key check gives an honest signer at each admissible challenge. -/
theorem signer (h : ρ ∈ rows) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A) (p : (ρ.checked x κ).Passes 60 54.9 0.0159925)
    (f : Fit c) : Signer A ρ.B ρ.dev (partyAt ρ x κ c) := by
  obtain ⟨e1, e2, l1, l2⟩ := dev_sq h
  have k := (keyCheck' _ _ _ _ _ _ (inRange h) p (fit_admissible f)).2.1
  refine ⟨(Proof.checks _ _ _ 60 54.9 A _ _ (by positivity) (by norm_num) (by norm_num) e (inRange h) (fun i => ?_)
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩ (fit_admissible f)).1, rfl, le_sub_comm.1 k, congrArg Matrix.diagonal (funext fun i => ?_)⟩
  · simp only [Row.checked]
    split_ifs
    · rw [mul_pow, sq_sqrt (by norm_num), ← div_le_iff₀ (by rw [e1]; linarith)]
      exact le_max_right ..
    · rw [← div_le_iff₀ (by rw [e2]; linarith)]
      exact le_max_of_le_left (by gcongr; norm_num)
  · have : i.divNat.val < 7 ↔ i.val < 7 * 256 := by rw [Fin.coe_divNat]; omega
    simp only [Row.checked, this]
    split_ifs
    · rw [e1, sub_add_cancel]
    · rw [e2, sub_add_cancel]
theorem room (h : ρ ∈ rows) (p : (ρ.checked x κ).Passes 60 54.9 0.0159925) (f : Fit c) :
    ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ ρ.b ^ 2 := by
  have s := (rowFacts h).scale
  have k := pow_le_pow_left₀ (norm_nonneg _) (keyCheck' _ _ _ _ _ _ (inRange h) p (fit_admissible f)).1.2.2.1 2
  have e (t : Fin 256) : Matrix.mulVec (times (ρ.checked x κ).kappa) (fun k => (c k : ℝ)) t = (polyMul (selfAdjoint κ) c t : ℤ) / ρ.scale := by
    simp only [polyMul, times, Matrix.mulVec, dotProduct, Row.checked]
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [Glaze.Proof.norm_kc_sq] at k
  simp only [e, div_pow, ← sum_div] at k
  have k' : _ ≤ ((ρ.b : ℝ) / ρ.scale) ^ 2 := k
  rw [div_pow, div_le_div_iff_of_pos_right (by positivity)] at k'
  exact_mod_cast k'
theorem parts_shift : parts (partyAt ρ x κ c).shift.ofLp = shifted c ((ρ.D : ℝ)⁻¹ • real x) := by
  have e (i : Fin (15 * 256)) : (partyAt ρ x κ c).shift.ofLp i =
      Negacyclic.mul (fun k => (c k : ℝ)) ((ρ.checked x κ).poly i.divNat) i.modNat :=
    congrFun (Negacyclic.mul_comm' ((ρ.checked x κ).poly i.divNat) fun k => (c k : ℝ)) i.modNat
  refine Prod.ext (funext fun i => (e _).trans ?_) (funext fun i => (e _).trans ?_)
  · have l : i.val / 256 < 7 := by omega
    refine congrArg (a₂ := Negacyclic.elt ((ρ.D : ℝ)⁻¹ • real x).1 i.divNat)
      (fun v => Negacyclic.mul (fun k => (c k : ℝ)) v i.modNat) (funext fun k => ?_)
    exact (congrArg (fun z : ℤ => (z : ℝ) / ρ.D) (dif_pos l)).trans (div_eq_inv_mul ..)
  · have l : ¬ (7 * 256 + i.val) / 256 < 7 := by omega
    have m : (⟨7 * 256 + i, by omega⟩ : Fin (15 * 256)).modNat = i.modNat := Fin.ext (by simp only [Fin.coe_modNat]; omega)
    rw [m]
    refine congrArg (a₂ := Negacyclic.elt ((ρ.D : ℝ)⁻¹ • real x).2 i.divNat)
      (fun v => Negacyclic.mul (fun k => (c k : ℝ)) v i.modNat) (funext fun k => ?_)
    refine (congrArg (fun z : ℤ => (z : ℝ) / ρ.D) ((dif_neg l).trans ?_)).trans (div_eq_inv_mul ..)
    exact congrArg (fun j => x.2 (finProdFinEquiv (j, k))) (Fin.ext (by simp only [Fin.coe_divNat]; omega))
/-- One factor of `𝒬`, on pairs and on coefficients. -/
theorem coset_apply (h : ρ ∈ rows) (s : Signer A ρ.B ρ.dev (partyAt ρ x κ c)) (t : Common.Vec 8 Fq) (y : Coef) :
    given (around ρ.dev (-shifted c ((ρ.D : ℝ)⁻¹ • real x))) (image A · = t) (parts y) = onCoset (images A) (partyAt ρ x κ c) t y := by
  obtain ⟨d1, d2⟩ := (rowFacts h).dev
  have e := Proof.cosetPairs _ A _ _ _ t (by linarith) (by linarith) s.cov
  rw [parts_shift] at e
  exact (congrArg (fun p : PMF Pair => p (parts y)) e.symm).trans
    ((map_equiv_apply (partsEquiv ℤ) _ _).trans (congrArg _ ((partsEquiv ℤ).symm_apply_apply y)))
/-- Some challenge is admissible. -/
theorem exists_fit : ∃ c, Fit c :=
  ⟨fun k => if k.val < 60 then (if k.val * k.val % 90 < 50 then 1 else -1) else 0, by unfold Fit; decide +kernel⟩

end Glaze.Game.Prem
