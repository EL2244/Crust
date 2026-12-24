import Common.Tools.RingConj
import Glaze.Centred.Game.Proof.Premises.Defs
import Glaze.Centred.Game.Proof.Premises.Blocks
import Glaze.Centred.JointTest.Proof.Steering
-- A copy of `Glaze.Game.Proof.Premises.Rows` for lists of rows, files and three widths.
/-! # The rows, the key check and the sums of rests -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {n : Numbers} {U : PieceSet Γ.ρ} {r : ℕ}
/-- A fact on the table that does not read `fixed` holds on all rows. -/
theorem of_table {P : Row → Prop} (h : ∀ ρ ∈ table, P ρ) (twin : ∀ ρ, P ρ → P { ρ with fixed := true }) : ∀ ρ ∈ rows, P ρ := fun ρ m =>
  (List.mem_append.1 m).elim (h ρ) fun m => by
    obtain ⟨σ, s, rfl⟩ := List.mem_map.1 m
    exact twin σ (h σ (List.mem_of_mem_filter s))
/-- Each row is a row of the table, but for `fixed`. -/
theorem loose_mem : ∀ ρ ∈ rows, { ρ with fixed := false } ∈ table :=
  of_table (by decide +kernel) fun _ => id
/-- What the proofs read of a row. -/
structure RowFacts (ρ : Row) : Prop where
  t : 1 ≤ ρ.T' ∧ ρ.T' ≤ ρ.N
  m : ρ.m ≤ 9
  B : 0.035 ≤ ρ.B ∧ ρ.B ≤ 0.158
  dev : 20000 ≤ ρ.dev.1 ∧ 3800 ≤ ρ.dev.2
  scale : 0 < ρ.scale
  zero : ρ.dev.2 ≤ ρ.devZero ∧ ρ.devZero ≤ ρ.dev.1
theorem rows_nat : ∀ ρ ∈ rows, (1 ≤ ρ.T' ∧ ρ.T' ≤ ρ.N) ∧ ρ.m ≤ 9 ∧ (354 ≤ ρ.bt ∧ ρ.bt ≤ 1570) ∧ (1 ≤ ρ.m₀ ∧ ρ.m₀ ≤ 12) ∧
    20000 ^ 2 * ρ.T' ≤ ρ.dev₁ ^ 2 ∧ (12 * 3800 ^ 2 + ρ.cell ^ 2) * ρ.T' ≤ 12 * ρ.dev₂ ^ 2 ∧
    (ρ.dev₀ = 0 ∨ ρ.dev₂ ≤ ρ.dev₀) ∧ ρ.dev₀ ≤ ρ.dev₁ ∧ ρ.dev₂ ≤ ρ.dev₁ := by
  decide +kernel
/-- The threshold `T`, the number `T'` of signers and the number `N` of parties. -/
theorem rows_threshold : ∀ ρ ∈ rows, 0 < ρ.T ∧ ρ.T ≤ ρ.T' ∧ ρ.T' ≤ ρ.N := by decide +kernel
theorem rowFacts {ρ : Row} (h : ρ ∈ rows) : RowFacts ρ := by
  obtain ⟨t, m, ⟨b1, b2⟩, ⟨m1, m2⟩, d1, d2, z1, z2, z3⟩ := rows_nat ρ h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have T : (0 : ℝ) < ρ.T' := Nat.cast_pos.2 t.1
  have m1 : (1 : ℝ) ≤ ρ.m₀ := by exact_mod_cast m1
  have m2 : (ρ.m₀ : ℝ) ≤ 12 := by exact_mod_cast m2
  have b1 : (354 : ℝ) ≤ ρ.bt := by exact_mod_cast b1
  have b2 : (ρ.bt : ℝ) ≤ 1570 := by exact_mod_cast b2
  have d1 : (20000 : ℝ) ^ 2 * ρ.T' ≤ ρ.dev₁ ^ 2 := by exact_mod_cast d1
  have d2 : (12 * 3800 ^ 2 + ρ.cell ^ 2 : ℝ) * ρ.T' ≤ 12 * ρ.dev₂ ^ 2 := by exact_mod_cast d2
  have s : 100000 ≤ ρ.scale := by
    rw [Row.scale, le_div_iff₀ (by positivity)]
    nlinarith
  have s0 : 0 < ρ.scale := by linarith
  have f1 := Int.floor_le (ρ.scale * ρ.bt / 10000)
  have f2 := Int.lt_floor_add_one (ρ.scale * ρ.bt / 10000)
  have up {d e : ℕ} (l : d ≤ e) : ρ.second d ≤ ρ.second e := by unfold Row.second; gcongr
  have top : ρ.second ρ.dev₁ ≤ ρ.dev.1 := sqrt_le_sqrt (by
    rw [← mul_div_mul_left (ρ.dev₁ ^ 2 : ℝ) ρ.T' (by norm_num : (12 : ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
  refine ⟨t, m, ⟨?_, ?_⟩, ⟨le_sqrt_of_sq_le ?_, le_sqrt_of_sq_le ?_⟩, s0, up (by split <;> omega), (up (by split <;> omega)).trans top⟩
  · rw [Row.B, Row.b, le_div_iff₀ s0]; nlinarith
  · rw [Row.B, Row.b, div_le_iff₀ s0]; nlinarith
  · rwa [le_div_iff₀ T]
  · rw [le_div_iff₀ (by positivity)]; linarith
theorem set_card (h : Γ.Δ.OnRows) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row r).T') :
    1 ≤ #(S \ U.1) ∧ #(S \ U.1) ≤ Γ.ρ.m ∧ #(S \ U.1) + #(S ∩ U.1) = (Γ.row r).T' := by
  have t : 1 ≤ (Γ.row r).T' ∧ (Γ.row r).T' ≤ Γ.ρ.N := (rowFacts (h r)).t
  have u : 0 < Γ.ρ.T ∧ Γ.ρ.T ≤ (Γ.row r).T' ∧ (Γ.row r).T' ≤ Γ.ρ.N := rows_threshold _ (h r)
  have a := (card_sdiff_add_card_inter S U.1).trans hS
  have b := (card_le_card (inter_subset_right (s₁ := S) (s₂ := U.1))).trans_eq U.2
  have c : #(S \ U.1) ≤ #(univ \ U.1) := card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
  rw [card_univ_diff, U.2, Fintype.card_fin] at c
  rw [Row.m]
  omega
/-- At most `T - 1` signers are in `U`. -/
theorem set_fewest (h : Γ.Δ.OnRows) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row r).T') : (Γ.row r).fewest ≤ #(S \ U.1) := by
  have u : 0 < Γ.ρ.T ∧ Γ.ρ.T ≤ (Γ.row r).T' ∧ (Γ.row r).T' ≤ Γ.ρ.N := rows_threshold _ (h r)
  have a := (card_sdiff_add_card_inter S U.1).trans hS
  have b := (card_le_card (inter_subset_right (s₁ := S) (s₂ := U.1))).trans_eq U.2
  show (Γ.row r).T' - Γ.ρ.T + 1 ≤ _
  omega
theorem crew_fewest (h : Γ.Δ.OnRows) (A : Team Γ) : (Γ.row A.order.row).fewest ≤ #(A.set \ U.1) := set_fewest h A.served.1
theorem crew_card (h : Γ.Δ.OnRows) (A : Team Γ) :
    1 ≤ #(A.set \ U.1) ∧ #(A.set \ U.1) ≤ Γ.ρ.m ∧ #(A.set \ U.1) + #(A.set ∩ U.1) = (Γ.row A.order.row).T' := set_card h A.served.1
theorem lead_in (h : Γ.Δ.OnRows) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row r).T') (j) : lead U S j ∈ S \ U.1 := by
  rw [lead]
  split_ifs with c
  · exact c
  · obtain ⟨a, ha⟩ := min_of_nonempty (card_pos.1 (set_card (U := U) h hS).1)
    rw [ha, WithTop.untopD_coe]
    exact mem_of_min ha
theorem lead_mem (h : Γ.Δ.OnRows) (A : Team Γ) : lead U A.set A.named ∈ A.set \ U.1 := lead_in h A.served.1 _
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
    ∑ i ∈ A.set \ U.1, realRest Γ d A.set i = real d.secret + (Γ.test U Z).off ((Γ.test U Z).seen d) A := by
  obtain ⟨c1, c2, -⟩ := crew_card (U := U) h A
  set o : Deal Γ.ρ := ⟨Function.update d.piece U 0, d.estimate⟩ with ho
  have dvd : #(A.set \ U.1) ∣ Γ.ρ.D := dvd_lcm (f := id) (mem_Icc.2 ⟨c1, c2⟩)
  have D0 : (Γ.ρ.D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp only [id]; omega)
  have s : d.secret = d.piece U + o.secret := by
    rw [Deal.secret, Deal.secret, sum_update_piece (mem_univ U) (fun _ x => x) rfl, add_sub_assoc]
  have r (i) (hi : i ∈ A.set \ U.1) : Γ.Δ.rest d A.set i = (Γ.ρ.D / #(A.set \ U.1)) • d.piece U + Γ.Δ.rest o A.set i := by
    have := sum_update_piece (s := {V | i ∉ V.1}) (U := U) (by simpa using (mem_sdiff.1 hi).2)
      (fun V x => (Γ.ρ.D / #(A.set \ V.1)) • if i ∈ V.1 then 0 else x) (by simp) d.piece
    rw [if_neg (mem_sdiff.1 hi).2] at this
    rw [Dealer.rest, Dealer.rest, ← add_sub_assoc]
    exact congrArg₂ (· - ·) this rfl
  show _ = real d.secret + (∑ i ∈ A.set \ U.1, realRest Γ o A.set i - real o.secret)
  rw [s, real_add, add_assoc, add_sub_cancel]
  simp only [realRest]
  rw [sum_congr rfl fun i hi => by rw [r i hi, real_add, smul_add], sum_add_distrib, sum_const, real_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, mul_right_comm, ← Nat.cast_mul, Nat.mul_div_cancel' dvd, mul_inv_cancel₀ D0, one_smul]
theorem even {ρ : Row} (h : ρ ∈ rows) {A : Mat} (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A) :
    Smoothing.Even (2⁻¹ ^ 110) (ρ.dev.1 / √2) (ρ.dev.2 / √2) A := by
  obtain ⟨d1, d2⟩ := (rowFacts h).dev
  have a : √2 ≤ 2 := sqrt_le_iff.2 (by norm_num)
  have b : √32 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  have r : (0 : ℝ) < √2 := by positivity
  refine fun w u h1 h2 => e w u (fun i => le_trans ?_ (h1 i)) fun i => le_trans ?_ (h2 i) <;> rw [le_div_iff₀ r] <;> nlinarith
variable {ρ : Row} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal}
theorem dev_sq (h : ρ ∈ rows) : √(ρ.dev.1 ^ 2 - 16 ^ 2) ^ 2 = ρ.dev.1 ^ 2 - 16 ^ 2 ∧ √(ρ.dev.2 ^ 2 - 16 ^ 2) ^ 2 = ρ.dev.2 ^ 2 - 16 ^ 2 ∧
    32 * 1183 ^ 2 < ρ.dev.1 ^ 2 - 16 ^ 2 ∧ 1200 ^ 2 < ρ.dev.2 ^ 2 - 16 ^ 2 := by
  obtain ⟨d1, d2⟩ := (rowFacts h).dev
  exact ⟨sq_sqrt (by nlinarith), sq_sqrt (by nlinarith), by nlinarith, by nlinarith⟩
theorem zero_sq (h : ρ ∈ rows) : √(ρ.devZero ^ 2 - 16 ^ 2) ^ 2 = ρ.devZero ^ 2 - 16 ^ 2 ∧ ρ.dev.2 ^ 2 - 16 ^ 2 ≤ ρ.devZero ^ 2 - 16 ^ 2 := by
  have d := (rowFacts h).dev.2; have z := (rowFacts h).zero.1
  exact ⟨sq_sqrt (by nlinarith), by nlinarith⟩
theorem inRange (h : ρ ∈ rows) : (ρ.checked x κ).InRange := by
  obtain ⟨e1, e2, l1, l2⟩ := dev_sq h
  have l0 := (zero_sq h).2
  refine ⟨fun p => ?_, le_max_of_le_left (by positivity), max_lt ?_ ?_, le_trans (by norm_num) (rowFacts h).B.1⟩
  · simp only [Row.checked]
    split_ifs <;> exact sqrt_pos.2 (by linarith)
  · rw [e2]; exact (div_lt_one (by linarith)).2 l2
  · rw [e1]; exact (div_lt_one (by linarith)).2 l1
/-- A rest that passes the key check gives an honest signer at each admissible challenge. -/
theorem signer (h : ρ ∈ rows) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A) (p : (ρ.checked x κ).Passes 49 44.76 0.0159925)
    (f : Fit c) : Signer A ρ.B (partyAt ρ x κ c) := by
  obtain ⟨e1, e2, l1, l2⟩ := dev_sq h
  obtain ⟨e0, l0⟩ := zero_sq h
  have k := (keyCheck' _ _ _ _ _ _ (inRange h) p (fit_admissible f)).2.1
  refine ⟨(Proof.checks _ _ _ 49 44.76 A _ _ (by positivity) (by norm_num) (by norm_num) e (inRange h) (fun i => ?_)
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩ (fit_admissible f)).1, rfl, le_sub_comm.1 k⟩
  have two : (1183 : ℝ) ^ 2 ≤ (ρ.checked x κ).reserve * (ρ.dev.2 ^ 2 - 16 ^ 2) := by
    rw [← div_le_iff₀ (by linarith), ← e2]
    exact le_max_of_le_left (by gcongr; norm_num)
  simp only [Row.checked] at two ⊢
  split_ifs
  · rw [mul_pow, sq_sqrt (by norm_num), ← div_le_iff₀ (by rw [e1]; linarith)]
    exact le_max_right ..
  · rw [e0]; exact two.trans (mul_le_mul_of_nonneg_left l0 (by positivity))
  · rwa [e2] at two ⊢
theorem room (h : ρ ∈ rows) (p : (ρ.checked x κ).Passes 49 44.76 0.0159925) (f : Fit c) :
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
  have e (i : Fin (11 * 256)) : (partyAt ρ x κ c).shift.ofLp i =
      Negacyclic.mul (fun k => (c k : ℝ)) ((ρ.checked x κ).poly i.divNat) i.modNat :=
    congrFun (Negacyclic.mul_comm' ((ρ.checked x κ).poly i.divNat) fun k => (c k : ℝ)) i.modNat
  refine Prod.ext (funext fun i => (e _).trans ?_) (funext fun i => (e _).trans ?_)
  · have l : i.val / 256 < 5 := by omega
    refine congrArg (a₂ := Negacyclic.elt ((ρ.D : ℝ)⁻¹ • real x).1 i.divNat)
      (fun v => Negacyclic.mul (fun k => (c k : ℝ)) v i.modNat) (funext fun k => ?_)
    exact (congrArg (fun z : ℤ => (z : ℝ) / ρ.D) (dif_pos l)).trans (div_eq_inv_mul ..)
  · have l : ¬ (5 * 256 + i.val) / 256 < 5 := by omega
    have m : (⟨5 * 256 + i, by omega⟩ : Fin (11 * 256)).modNat = i.modNat := Fin.ext (by simp only [Fin.coe_modNat]; omega)
    rw [m]
    refine congrArg (a₂ := Negacyclic.elt ((ρ.D : ℝ)⁻¹ • real x).2 i.divNat)
      (fun v => Negacyclic.mul (fun k => (c k : ℝ)) v i.modNat) (funext fun k => ?_)
    refine (congrArg (fun z : ℤ => (z : ℝ) / ρ.D) ((dif_neg l).trans ?_)).trans (div_eq_inv_mul ..)
    exact congrArg (fun j => x.2 (finProdFinEquiv (j, k))) (Fin.ext (by simp only [Fin.coe_divNat]; omega))
/-- The deviation of the nonce at each place. -/
def widthAt (ρ : Row) (i : Fin (11 * 256)) : ℝ := if i.val < 5 * 256 then ρ.dev.1 else if i.val < 6 * 256 then ρ.devZero else ρ.dev.2
theorem cov_eq (h : ρ ∈ rows) : (partyAt ρ x κ c).cov = Matrix.diagonal fun i => widthAt ρ i ^ 2 := congrArg Matrix.diagonal <| funext fun i => by
  obtain ⟨e1, e2, -⟩ := dev_sq h
  have : i.divNat.val = i.val / 256 := rfl
  simp only [Row.checked, widthAt]
  split_ifs <;> first | omega | rw [e1, sub_add_cancel] | rw [e2, sub_add_cancel] | rw [(zero_sq h).1, sub_add_cancel]
/-- One factor of `𝒬`, on pairs and on coefficients. -/
theorem coset_apply (h : ρ ∈ rows) (t : Common.Vec 6 Fq) (y : Coef) :
    given (around ρ.dev ρ.devZero (-shifted c ((ρ.D : ℝ)⁻¹ • real x))) (image A · = t) (parts y) = onCoset (images A) (partyAt ρ x κ c) t y := by
  obtain ⟨d1, d2⟩ := (rowFacts h).dev
  have d0 := (rowFacts h).zero.1
  have wp (i) : 1 ≤ widthAt ρ i := by unfold widthAt; split_ifs <;> linarith
  have e : (onCoset (images A) (partyAt ρ x κ c) t).map parts = given (around ρ.dev ρ.devZero (-parts (partyAt ρ x κ c).shift.ofLp)) (image A · = t) := by
    rw [← given_map_equiv (partsEquiv ℤ), onCoset, cov_eq h, inv_diag fun i => one_pos.trans_le (wp i), Lattice.gaussMat_diagP wp]
    · rfl
    · intro z
      rw [map_equiv_apply, Equiv.symm_symm, around, Gauss.indep₂_apply, prod_split (show 5 * 256 + 6 * 256 = 11 * 256 by norm_num)]
      refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
      · exact congrArg (fun s => gauss s _ _) (if_pos i.2).symm
      · exact congrArg (fun s => gauss s _ _) ((if_neg (by simp only []; omega)).trans (if_congr (by simp only []; omega) rfl rfl)).symm
  rw [parts_shift] at e
  exact (congrArg (fun p : PMF Pair => p (parts y)) e.symm).trans
    ((map_equiv_apply (partsEquiv ℤ) _ _).trans (congrArg _ ((partsEquiv ℤ).symm_apply_apply y)))
/-- Some challenge is admissible. -/
theorem exists_fit : ∃ c, Fit c :=
  ⟨fun k => if k.val < 49 then (if k.val * k.val % 90 < 50 then 1 else -1) else 0, by unfold Fit; decide +kernel⟩

end Glaze.Game.Prem
