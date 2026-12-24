import LateApproval.Witness.Verdict.Script
import MoulinTables.Witness.Key
import MoulinTables.Proof.Shifts
import MoulinTables.Proof.Spread
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Tests.Form
import MoulinTables.Proof.Two.Honest.Reach

/-! # Two controls on the step with the hidden verdict

The step bounds a win on a message with no pass by a win at a point of no flagged attempt, over `1 - p̄₀`. The factor is needed and is reached, and the step
fails if a shown pass does not excuse the message. -/
set_option exponentiation.threshold 600
noncomputable section
namespace LateApproval.Witness
open Common Common.KeyOnly Finset Function Classical MoulinTables Hide
open MoulinCores (Chal bits)
open MoulinCores.Join (bits_pos bits_ofNat)
open MoulinTables.Witness (answer answer_admitted)
open scoped ENNReal
variable {F : Form} {p : Profile} (v₁ : F.Named₁) (v₂ : F.Named₂)

/-- The first candidate of the first position. -/
def first (w : Writes) : High := ((w.head?.bind (·.2.head?)).map (·.1)).getD 0
/-- Completes a list of one position, asks no verdict, and names a candidate of the position. -/
def quiet : Namer F p := opening v₁ v₂ fun _ _ _ _ w => .ret (True, [], first w.2)
/-- Completes the same list, asks for the verdict under the challenge `c`, and names the candidate if it is a pass. -/
def asking (c : Chal) : Namer F p := opening v₁ v₂ fun _ _ _ _ w => closing c fun _ z => (z.1 ≠ none, [], first w.2)

/-- The log with bits, once the list is complete. -/
def logAt (r : (F.Cover × Bool) × Writes) (w : Toss × Writes) : Log :=
  Log.note (F := flagged F) Prod.snd (.complete (single p)) w (Log.note (F := flagged F) (p := p) Prod.snd (.nonce 0 v₁) r {})
theorem clear_iff (r : F.Cover × Bool) (κ A y o) (L : Log) (E : Prop) (same : L.points = (logAt (p := p) v₁ (r, []) (κ, [opened A (single p) place y o])).points)
    (may : L.may = (logAt (p := p) v₁ (r, []) (κ, [opened A (single p) place y o])).may) :
    Clear (E, [], first [opened A (single p) place y o]) L ↔ E ∧ r.2 = false := by
  have m : first [opened A (single p) place y o] ∈ (opened A (single p) place y o).2.map (·.1) := by simp [first, opened, List.ofFn_succ]
  have e : (opened A (single p) place y o).1 = [] := rfl
  generalize opened A (single p) place y o = w at *
  simp only [Clear, same, may, logAt, Log.note, single, place, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_singleton, forall_eq,
    update_self, Bool.false_or, e, m, forall_const]

variable {N : Counts} (ball : Seed → Out) (k : Public)
theorem quiet_left (tries : 1 ≤ N.tries) (calls : 5 ≤ N.calls) (test : Test F) :
    (kept (late N ball k test) {}).odds (unreleased (quiet (p := p) v₁ v₂)) = 1 := by
  have e : unreleased (quiet (p := p) v₁ v₂) = opening v₁ v₂ fun _ _ _ _ _ => .ret (True ∧ ([] : Bytes) ∉ (∅ : Set Bytes)) := rfl
  rw [odds_eq, e, chance_opening _ _ _ _ _ tries calls]
  simp [chance, worth]
theorem quiet_right (tries : 1 ≤ N.tries) (calls : 5 ≤ N.calls) (test : Test (flagged F)) :
    (kept (late N ball k test) {}).odds (unflagged (quiet (p := p) v₁ v₂)) = 1 - most F.row := by
  have e : unflagged (quiet (p := p) v₁ v₂) =
      opening (F := flagged F) v₁ v₂ fun r _ _ _ w => .ret (Clear (True, [], first w.2) (logAt (p := p) v₁ r w)) := rfl
  have one : ENNReal.ofReal (most F.row) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith [rest_pos F.row])
  rw [odds_eq, e, chance_opening (F := flagged F) _ _ _ _ _ tries calls]
  simp only [chance, worth, clear_iff v₁ _ _ _ _ _ _ True rfl rfl, mean_const, mean_bind', mean_pure', mean_biased, min_eq_left one]
  simp [ENNReal.toReal_sub_of_le one, ENNReal.toReal_ofReal (most_pos _).le]

theorem rate_ge (ok : F.Ok) {c r φ} (D) (hc : Fit c) (s₁ : F.Small₁ r c) (s₂ : F.Small₂ φ) : 0.34 ≤ min (F.rate r φ c D) (most F.row) := by
  have ν : ShortShift (shift c 0) := by simp [ShortShift, shift, scale_zero, size_zero]
  obtain ⟨-, ⟨lo, hi⟩, -⟩ := ok.verdict 0 0 r φ c D hc ν s₁ s₂
  obtain ⟨-, l1, l2⟩ := Two.Honest.level_mem F.row
  have a : F.row.level + F.row.mostWide ≤ 1.0322 := by
    generalize F.row = r at *
    cases r <;> simp only [Row.mostWide] <;> first | linarith | linarith [l2 nofun]
  have : (1 - 0.0323 : ℝ) ^ 32 ≤ Real.exp (-0.0323) ^ 32 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-0.0323 : ℝ)]) _
  rw [← Real.exp_nat_mul] at this
  rw [min_eq_left (show F.rate r φ c D ≤ most F.row from hi)]
  exact le_trans (by norm_num) (this.trans ((Real.exp_le_exp.2 (by push_cast; linarith [ok.wide])).trans lo))
theorem asking_left (ok : F.Ok) (tries : 1 ≤ N.tries) (calls : 7 ≤ N.calls) {c : Chal} (hc : Fit c) (pick : ∀ o, pickOf ball o = some c) :
    0.3 ≤ (kept (late N ball k (clipTest F)) {}).odds ((·.1) <$> asking (p := p) v₁ v₂ c) := by
  have e : (·.1) <$> asking (p := p) v₁ v₂ c = opening v₁ v₂ fun _ _ _ _ _ => closing c fun _ z => z.1 ≠ none := rfl
  have top : chance N ball k (clipTest F) ((·.1) <$> asking (p := p) v₁ v₂ c) {} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (worth_le_one (fun _ _ => ind_le_one _) _ _)
  have main : .ofReal 0.34 ≤ chance N ball k (clipTest F) ((·.1) <$> asking (p := p) v₁ v₂ c) {} + .ofReal (bits 340) + .ofReal (bits 340) := by
    refine le_trans ?_ (add_le_add (add_le_add_right (ok.small₂ v₂) _) (ok.small₁ v₁ c hc))
    rw [e, chance_opening _ _ _ _ _ tries (by omega), ← mean_ind, ← mean_ind, ← mean_add_const, ← mean_add]
    refine le_mean _ fun r _ => ?_
    by_cases s₁ : F.Small₁ r c
    swap
    · rw [ind_pos s₁]; exact le_add_left (ENNReal.ofReal_le_one.2 (by norm_num))
    refine le_add_right ?_
    rw [← mean_add]
    refine le_mean _ fun φ _ => ?_
    by_cases s₂ : F.Small₂ φ
    swap
    · rw [ind_pos s₂]; exact le_add_left (ENNReal.ofReal_le_one.2 (by norm_num))
    refine le_add_right (le_mean _ fun _ _ => le_mean _ fun _ _ => le_mean _ fun _ _ => le_mean _ fun _ _ => le_mean _ fun o _ => ?_)
    rw [pick, chance_closing _ _ _ _ _ calls hc]
    refine le_mean _ fun D _ => ?_
    simp only [clipTest, mean_bind', mean_biased, if_true, Common.mean_map', Seen.finish, ne_eq, reduceCtorEq, not_false_eq_true, ind_true, mean_const, mul_one]
    exact le_add_right (le_min (ENNReal.ofReal_le_ofReal (rate_ge ok D hc s₁ s₂)) (ENNReal.ofReal_le_one.2 (by norm_num)))
  have b := bits_pos 340
  have := toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨top, ENNReal.ofReal_ne_top⟩) b.le main
  rw [ENNReal.toReal_add top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal b.le, ENNReal.toReal_ofReal (by norm_num)] at this
  have small : bits 340 ≤ 0.01 := by rw [bits_ofNat 340]; norm_num
  rw [odds_eq]; linarith
theorem asking_right (tries : 1 ≤ N.tries) (calls : 7 ≤ N.calls) {c : Chal} (hc : Fit c) (pick : ∀ o, pickOf ball o = some c) :
    (kept (late N ball k (coinTest (flagged F))) {}).odds (unflagged (asking (p := p) v₁ v₂ c)) = 0 := by
  have e : unflagged (asking (p := p) v₁ v₂ c) = opening (F := flagged F) v₁ v₂ fun r _ _ _ w => closing (F := flagged F) c fun D z =>
      Clear (z.1 ≠ none, [], first w.2) (Log.note (F := flagged F) (p := p) Prod.snd (.verdict 0 0 c D.1) z (logAt (p := p) v₁ r w)) := rfl
  have clear (r : F.Cover × Bool) (κ A y o) (D : F.M) (z : Option (Vec 5 Fq)) := clear_iff (p := p) v₁ r κ A y o
    (Log.note (F := flagged F) (p := p) Prod.snd (.verdict 0 0 c D) (z, []) (logAt (p := p) v₁ (r, []) (κ, [opened A (single p) place y o]))) (z ≠ none)
    (by simp only [Log.note]; split_ifs <;> rfl) (by simp only [Log.note]; split_ifs <;> rfl)
  rw [odds_eq, e, chance_opening (F := flagged F) _ _ _ _ _ tries (by omega)]
  refine (congrArg ENNReal.toReal (nonpos_iff_eq_zero.1 ?_)).trans ENNReal.toReal_zero
  refine mean_le _ fun r _ => mean_le _ fun φ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun o _ => ?_
  rw [pick, chance_closing (F := flagged F) _ _ _ _ _ calls hc]
  refine mean_le _ fun D _ => ?_
  simp only [clear]
  obtain ⟨r, _ | _⟩ := r
  · simp [coinTest, mean_biased, Seen.finish]
  · simp

/-- The form in three rounds meets its premises. -/
theorem three_ok {m : ℕ} (hm : m + 1 ≤ mostSeeds) : (three m).Ok := threeOk (verdict coinTail knownErrors) knownErrors m hm
/-- Some public key has a matrix that spreads the candidates. -/
theorem some_spread : ∃ k : Public, Spread k.1.2 := by
  by_contra c
  have := mostSpread
  rw [MostSpread, ← mean_ind, mean_congr _ (g' := fun _ => 1) fun A _ => ind_pos fun h => c ⟨((0, A), 0), h⟩, mean_const, ENNReal.one_le_ofReal,
    bits_ofNat 300] at this
  norm_num at this
theorem pick_answer (o : Fin 16 → Out) : pickOf (fun _ => answer) o = some (sampleInBall answer) := by
  simp [pickOf, firstAdmitted, List.finRange_succ, answer_admitted.2]
/-- A profile with no party, on which the controls are played. The late games read its offsets alone. -/
def bare : Profile := ⟨0, 0, 0, 0, 0, 0, ∅, fun _ _ => ∅, fun _ _ => ∅, 0, fun _ _ j => j.castLE (by norm_num)⟩

/-- **Control: the factor is reached.** A caller that asks no verdict wins the first game for sure, and the second with the chance `1 - p̄₀`. This holds for each
form, profile, function on seeds and key. So the step is false with no factor. -/
theorem factor_needed :
    (∀ (F : Form) (p : Profile) ball k v₁ v₂, (kept (late ⟨1, 5⟩ ball k (clipTest F)) {}).odds (unreleased (quiet (p := p) v₁ v₂)) = 1 ∧
      (kept (late ⟨1, 5⟩ ball k (coinTest (flagged F))) {}).odds (unflagged (quiet (p := p) v₁ v₂)) = 1 - most F.row) ∧
    ¬ ∀ (F : Form) (p : Profile) (N : Counts) ball (k : Public) (D : Namer F p), F.Ok → Spread k.1.2 →
      (kept (late N ball k (clipTest F)) {}).odds (unreleased D) ≤
        (kept (late N ball k (coinTest (flagged F))) {}).odds (unflagged D) + 2 ^ 12 * N.calls ^ 2 * bits 500 := by
  refine ⟨fun F p ball k v₁ v₂ => ⟨quiet_left v₁ v₂ ball k le_rfl le_rfl _, quiet_right v₁ v₂ ball k le_rfl le_rfl _⟩, fun h => ?_⟩
  obtain ⟨k, hk⟩ := some_spread
  have := h (three 0) bare ⟨1, 5⟩ 0 k (quiet 0 0) (three_ok (by norm_num)) hk
  rw [quiet_left _ _ _ _ le_rfl le_rfl, quiet_right _ _ _ _ le_rfl le_rfl, bits_ofNat 500] at this
  have a : 1 - Row.three.level ≤ most .three := by linarith [Real.add_one_le_exp (-Row.three.level), show most .three = Real.exp (-Row.three.level) from rfl]
  have b := (Two.Honest.level_mem .three).2.1
  have c : (2 : ℝ) ^ 12 * ((5 : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 500) ≤ 0.1 := by norm_num
  linarith
/-- **Control: a shown pass must excuse the message.** In three rounds, a caller that names its candidate after a pass wins the first game with a chance of 0.3 or
more if the test on released messages is dropped, and never wins the second. So the step is false without this test. -/
theorem shown_verdict :
    (∀ (m : ℕ) (p : Profile) k, m + 1 ≤ mostSeeds → let D : Namer (three m) p := asking 0 0 (sampleInBall answer)
      (three m).Ok ∧ 0.3 ≤ (kept (late ⟨1, 7⟩ (fun _ => answer) k (clipTest (three m))) {}).odds ((·.1) <$> D) ∧
      (kept (late ⟨1, 7⟩ (fun _ => answer) k (coinTest (flagged (three m)))) {}).odds (unflagged D) = 0) ∧
    ¬ ∀ (F : Form) (p : Profile) (N : Counts) ball (k : Public) (D : Namer F p), F.Ok → Spread k.1.2 →
      (kept (late N ball k (clipTest F)) {}).odds ((·.1) <$> D) ≤
        (kept (late N ball k (coinTest (flagged F))) {}).odds (unflagged D) / (1 - most F.row) + 2 ^ 12 * N.calls ^ 2 * bits 500 := by
  have hc := fit_sampleInBall answer answer_admitted.2
  refine ⟨fun m p k hm => ⟨three_ok hm, asking_left _ _ _ k (three_ok hm) le_rfl le_rfl hc pick_answer, asking_right _ _ _ k le_rfl le_rfl hc pick_answer⟩,
    fun h => ?_⟩
  obtain ⟨k, hk⟩ := some_spread
  have ok : (three 0).Ok := three_ok (by norm_num)
  have := (asking_left (F := three 0) (p := bare) (N := ⟨1, 7⟩) 0 0 (fun _ => answer) k ok le_rfl le_rfl hc pick_answer).trans
    (h (three 0) bare ⟨1, 7⟩ (fun _ => answer) k (asking 0 0 (sampleInBall answer)) ok hk)
  rw [asking_right _ _ _ _ le_rfl le_rfl hc pick_answer, bits_ofNat 500] at this
  norm_num at this

end LateApproval.Witness
