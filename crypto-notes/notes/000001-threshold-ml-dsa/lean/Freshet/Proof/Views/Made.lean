import Freshet.Proof.Views.Renumber
import Freshet.Proof.Views.Main
/-! # The views reduce to the core, paid for the keys that are made

The loss of the locks counts one digest for each move `entry`. The rest is the first reduction with its sum renumbered. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}
/-- A move gives a table's digest only if it is an entry. -/
theorem stepL_entry (a : Rho × Mat) (x : Move St) (s : State St) : (stepL St a x s).Calls oTab (1 * x.isEntry.toNat) := by
  cases x with
  | hash y => exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  | oracle z => exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  | entry i κ e ents =>
    simp only [stepL, lG]
    exact Prog.Calls.ite (ck_last (Prog.Calls.call_one _) fun _ => Prog.Calls.pure _ 0) (Prog.Calls.pure _ _)
  | _ =>
    simp only [stepL, lG, touchL, lH, digest, challengeOf, passesL, Move.isEntry, Bool.toNat_false, mul_zero]
    repeat (first
      | exact Prog.Calls.pure _ _
      | exact Prog.Calls.call_zero rfl _
      | exact Prog.Calls.sample _ _
      | exact ck_each0 fun _ => ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ 0
      | exact ck_each0 fun _ => Prog.Calls.call_zero rfl 0
      | refine Prog.Calls.ite ?_ ?_
      | refine ck_zero ?_ fun _ => ?_
      | split)

variable (𝒜 : Adversary St) {qG qV qE : ℕ}
theorem coll_entry (a : Rho × Mat) (hG : (𝒜 a).Calls Move.isG qG) (hV : (𝒜 a).Calls Move.isVote qV) (hE : (𝒜 a).Calls Move.isEntry qE) :
    mean (lawWith hNC ((𝒜 a).serve (stepL St a) .empty) (NB.empty, Lin.LState.empty)) (fun r => ind r.2.1.coll) ≤
      ((qG + (St.N + 3) * qV + qE : ℕ) : ℝ≥0∞) * deltaC (St := St) (qG + (St.N + 3) * qV + qE) := by
  set m := qG + (St.N + 3) * qV + qE
  have hc : ((𝒜 a).serve (stepL St a) .empty).Calls (fun c => oC c || oTab c) m := by
    simpa using calls_or (served_callsC a 𝒜 qG qV hG hV .empty) (Prog.Calls.serve (stepL_entry a) hE .empty)
  have hz : (((𝒜 a).serve (stepL St a) .empty).via tB).Calls oZ m := by
    simpa using Prog.Calls.via (k := 1) (o := fun c => oC c || oTab c) (fun c => by simpa using tB_callsZ c) hc
  rw [lawWith_hNC]
  have := mean_lawWith_le_calls (h := Lin.both (hostNB St)) (Ψ := psiC) (δ := deltaC (St := St) m) (Inv := InvC m)
    (c := oZ) (o := oZ) (fun x s n hn hI r hr => invC_step m n x s hn hI r hr)
    (fun x s n _ hI => psiC_step m n x s hI) (Prog.Calls.law hz) (Prog.Calls.law hz)
    (s := (NB.empty, Lin.LState.empty)) (by
      have h1 : digKeys (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun b hb => hb rfl
      have h2 : multKeys (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun b hb => hb rfl
      have h3 : tabKeys (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun b hb => hb rfl
      simp [InvC, h1, h2, h3])
  rw [psiC_start, zero_add] at this
  refine le_trans (mean_mono _ fun r _ => ?_) this
  simp only [psiC]
  exact le_self_add

theorem ln_bad_entry (a : Rho × Mat) (hG : (𝒜 a).Calls Move.isG qG) (hVt : (𝒜 a).Calls Move.isVote qV)
    (hE : (𝒜 a).Calls Move.isEntry qE) : mean (lawWith (hLN St a) (𝒜 a) (lnStart St)) (fun r => ind (BadN r.2)) ≤
      ENNReal.ofReal (lockLoss St (qG + (2 * St.N + 8) * qV + qE)) := by
  show mean _ (fun r : Forgery × LN St =>
    (fun t : NB St × Lin.LState St.F (Free St) ℕ => ind (t.1.coll ∨ ∃ v, 0 < t.2.hits v)) r.2.2) ≤ _
  rw [mean_hLN a 𝒜 (fun t => ind (t.1.coll ∨ ∃ v, 0 < t.2.hits v))]
  set L := lawWith hNC ((𝒜 a).serve (stepL St a) .empty) (NB.empty, Lin.LState.empty)
  have hc := coll_entry 𝒜 a hG hVt hE
  have hh := hits_end a 𝒜 qG qV hG hVt
  set M := qG + (St.N + 3) * qV + qE
  set m' := 2 * (qG + (St.N + 1) * qV)
  set Q := qG + (2 * St.N + 8) * qV + qE
  have hMQ : M ≤ Q := by simp only [M, Q]; nlinarith
  have hmQ : m' ≤ 2 * Q := by simp only [m', Q]; nlinarith
  have hMQ' : (M : ℝ≥0∞) ≤ Q := by exact_mod_cast hMQ
  have hmQ' : (m' : ℝ≥0∞) ≤ 2 * Q := by exact_mod_cast hmQ
  have t3 : (M : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ Q * ((2 : ℝ≥0∞) ^ 255)⁻¹ :=
    mul_le_mul' hMQ' (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [ofReal_lockLoss]
  calc mean L (fun r => ind (r.2.1.coll ∨ ∃ v, 0 < r.2.2.hits v))
      ≤ mean L (fun r => ind r.2.1.coll + ind (∃ v, 0 < r.2.2.hits v)) := mean_mono _ fun r _ => ind_or_le _ _
    _ = mean L (fun r => ind r.2.1.coll) + mean L (fun r => ind (∃ v, 0 < r.2.2.hits v)) := mean_add _ _ _
    _ ≤ (M : ℝ≥0∞) * deltaC (St := St) M + (m' : ℝ≥0∞) * (Fintype.card St.F : ℝ≥0∞)⁻¹ := add_le_add hc hh
    _ = M * M * ((2 : ℝ≥0∞) ^ 512)⁻¹ + M * M * ((Fintype.card St.F : ℝ≥0∞) ^ 2)⁻¹ + M * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
          m' * (Fintype.card St.F : ℝ≥0∞)⁻¹ := by
        simp only [deltaC, epsC, card_dig, card_mult, card_chk]; ring
    _ ≤ Q * Q * ((2 : ℝ≥0∞) ^ 512)⁻¹ + Q * Q * ((Fintype.card St.F : ℝ≥0∞) ^ 2)⁻¹ + Q * ((2 : ℝ≥0∞) ^ 255)⁻¹ +
          2 * Q * (Fintype.card St.F : ℝ≥0∞)⁻¹ :=
        add_le_add (add_le_add (add_le_add (by gcongr) (by gcongr)) t3) (mul_le_mul' hmQ' le_rfl)
    _ = _ := by ring

theorem reducesMade : ReducesMade := by
  intro St 𝒜 m qG qV qE hV hm hG hVt hE
  refine ⟨?_, fun qH hH n a => toNth_calls n 𝒜 qH qV hH hVt a⟩
  have hR := reduces_of fewFinal Core.consentAnswer (fun a κ b s T hG bad f => win_transfer a κ b s T hG bad f) 𝒜
    (fun a κ b x j hb hg => obl_all hV a κ b (finStepTarget St hV a κ b) (finStepOther St hV a κ b) x j hb hg)
    (fun a κ b x j hj => inv_keeps hV a κ b x j hj) fun a κ b => inv_start a κ b
  have hB : badMass St 𝒜 ≤ ENNReal.ofReal (lockLoss St (qG + (2 * St.N + 8) * qV + qE)) := by
    rw [badMass_eq]
    exact mean_le _ fun a _ => (la_le_ln hV 𝒜 a).trans (ln_bad_entry 𝒜 a (hG a) (hVt a) (hE a))
  have hC : ∀ κ, 0 ≤ Core.chance St.S Core.consentAnswer (toCore κ 𝒜) := fun κ => ENNReal.toReal_nonneg
  have h0 := Finset.sum_nonneg (s := range St.U) fun κ _ => hC κ
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (add_nonneg h0 (lockLoss_nonneg St _)) ?_)
    (add_le_add (renumbers St _ 𝒜 m hm) le_rfl)
  rw [ENNReal.ofReal_add h0 (lockLoss_nonneg St _), ENNReal.ofReal_sum_of_nonneg fun κ _ => hC κ]
  exact hR.trans (add_le_add le_rfl hB)
end Freshet.Views
