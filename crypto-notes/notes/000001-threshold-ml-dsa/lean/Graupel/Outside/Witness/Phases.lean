import Graupel.Outside.Witness.PhasesSpec
import Graupel.Outside.Proof.Phases
/-! # Tests on phases: proofs of the witness, the figures and the controls -/
noncomputable section
namespace Graupel.Outside.Phases
open Classical Finset Function Common
open scoped ENNReal

/-! ## Hosts whose replies are fixed -/
section Sure
variable {n m : ℕ} {σ α β : Type} {h : (x : Fin n × Fin m) → σ → PMF (Bool × σ)} {cnt : σ → ℕ}
variable (h cnt) in
/-- The program returns a after c calls, for sure. -/
def Sure (X : Attack n m α) (a : α) (c : ℕ) : Prop := ∀ s, ∀ r ∈ (lawWith h X s).support, r.1 = a ∧ cnt r.2 = cnt s + c
theorem Sure.ret (a : α) : Sure h cnt (pure a) a 0 := fun s r hr => by rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
theorem Sure.bind {X : Attack n m α} {f : α → Attack n m β} {a b c c'} (k : Sure h cnt X a c) (k' : Sure h cnt (f a) b c') :
    Sure h cnt (X >>= f) b (c + c') := fun s r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨e1, e2⟩ := k s y hy
  rw [e1] at hr
  exact ⟨(k' _ r hr).1, by rw [(k' _ r hr).2, e2, add_assoc]⟩
theorem Sure.each {k : ℕ} {f : Fin k → Attack n m α} {a : Fin k → α} {c : Fin k → ℕ} (hf : ∀ j, Sure h cnt (f j) (a j) (c j)) :
    Sure h cnt (each k f) a (∑ j, c j) := by
  induction k with
  | zero => rw [Subsingleton.elim a Fin.elim0]; exact .ret _
  | succ k ih =>
    rw [each_succ, Fin.sum_univ_succ, ← add_zero (∑ j : Fin k, c j.succ)]
    refine (hf 0).bind ((ih fun j => hf j.succ).bind ?_)
    rw [show (Fin.cons (a 0) fun j => a j.succ : Fin (k + 1) → α) = a from Fin.cons_self_tail a]
    exact .ret _
variable (step : ∀ x s, ∀ r ∈ (h x s).support, cnt r.2 = cnt s + 1) {f : Fin n × Fin m → Bool}
  (hf : ∀ x s, ∀ r ∈ (h x s).support, r.1 = f x)
include step hf
theorem sure_call (x) : Sure h cnt (call x) (f x) 1 := fun s r hr => by
  rw [lawWith_call] at hr; exact ⟨hf x s r hr, step x s r hr⟩
theorem sure_scan (j : Fin n) (a : Fin m) (ha : f (j, a) = true) (l₁ l₂ : List (Fin m)) (hl : ∀ b ∈ l₁, f (j, b) = false) :
    Sure h cnt (scan j (l₁ ++ a :: l₂)) (some a) (l₁.length + 1) := by
  induction l₁ with
  | nil => exact (sure_call step hf (j, a)).bind (c' := 0) (by simpa [ha] using Sure.ret _)
  | cons b l ih =>
    rw [List.cons_append, scan, List.length_cons, show l.length + 1 + 1 = 1 + (l.length + 1) by ring]
    exact (sure_call step hf (j, b)).bind (by
      simpa [hl b (by simp)] using ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
theorem sure_cycling (a : Fin n → Fin m) (ha : ∀ j, f (j, a j) = true) (hb : ∀ j b, b < a j → f (j, b) = false) (K : ℕ) :
    Sure h cnt (cycling (K + 1)) (fun j => some (a j)) (∑ j, ((a j).val + 1)) := Sure.each fun j => by
  have e : List.finRange m = (List.finRange m).take (a j) ++ a j :: (List.finRange m).drop (a j + 1) := by
    conv_lhs => rw [← List.take_append_drop (a j) (List.finRange m), List.drop_eq_getElem_cons (by simp)]
    simp
  have := sure_scan step hf j (a j) (ha j) ((List.finRange m).take (a j)) ((List.finRange m).drop (a j + 1)) fun b hb' => by
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hb'
    exact hb j _ (by rw [Fin.lt_def]; simp; omega)
  rw [← e, show ((List.finRange m).take (a j)).length = a j by simp] at this
  exact this.bind (c' := 0) (.ret _)
end Sure
theorem outcome_sure {n m : ℕ} {Φ : Form n m} (S : Signers Φ) {α : Type} {X : Attack n m α} {a c}
    (k : Sure (host S) Prod.snd X a c) (w) : S.outcome X w = pure (a, c) := ext_mean fun g => by
  refine (mean_map _ _ _).trans ((mean_congr _ (g' := fun _ => g (a, c)) fun r hr => ?_).trans (by simp))
  obtain ⟨e1, e2⟩ := k (w, 0) r hr
  rw [e1, e2, zero_add]

/-! ## The toy form -/
variable {shift : ℤ → Fin 1280 → Fin 9 → Lin} (ν : PMF Lin) (x : Secrets) (verdict : Lin → Lin → PMF Bool)
theorem run_eq (hand w) : (signers (shift := shift) ν x verdict).run hand w =
    ν.bind fun u => (verdict (hand u 3) u).map (·, u) := by
  refine (PMF.bind_map _ _ _).trans (congrArg ν.bind (funext fun u => ?_))
  exact PMF.pure_bind _ _
theorem occurs {u R} : (signers (shift := shift) ν x verdict).Occurs u R ↔ u ∈ ν.support ∧ R = 3 := by
  refine and_congr ⟨fun ⟨_, w', e⟩ => ?_, fun e => ⟨0, u, (PMF.mem_support_map_iff _ _ _).2 ⟨u, e, rfl⟩⟩⟩ ?_
  · obtain ⟨v, hv, e⟩ := (PMF.mem_support_map_iff _ _ _).1 e
    exact (Prod.mk.inj e).1 ▸ hv
  · exact PMF.mem_support_pure_iff _ _
theorem chance_of {hand w} {l : PMF Bool} (e : ∀ u ∈ ν.support, verdict (hand u 3) u = l) :
    (signers (shift := shift) ν x verdict).chance hand w = (l true).toReal := by
  rw [Signers.chance, run_eq, ← mean_ind_eq, ← mean_ind_eq, mean_map, mean_bind]
  refine congrArg _ ((mean_congr _ fun u hu => ?_).trans (mean_const _ _))
  rw [mean_map, e u hu]
theorem reply_of {f : Fin 1280 × Fin 9 → Bool} (e : ∀ y u, verdict (u + shift 3 y.1 y.2) u = pure (f y)) (y s) :
    ∀ r ∈ (host (signers (shift := shift) ν x verdict) y s).support, r.1 = f y := fun r hr => by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rw [run_eq] at hz
  obtain ⟨u, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  rw [e y u] at hb
  exact (PMF.mem_support_pure_iff _ _).1 hb
theorem phase_shift (R j a) : phaseOf x (honestShift R j a) = (((x j).val - 4) - (a.val - 4)) * R := by
  simp [phaseOf, honestShift, Pi.single_apply]; ring
theorem linear : (signers (shift := honestShift) ν x verdict).Linear 1 := fun j a u R _ => by
  show ‖phaseOf x (honestShift R j a) - ((((x j).val : ℤ) - 4) - (a.val - 4)) • R‖ ≤ 1
  rw [phase_shift, smul_eq_mul, sub_self]; simp
theorem near_iff {d : ℤ} {hand} : (signers (shift := shift) ν x verdict).Near 1 d hand ↔
    ∀ u ∈ ν.support, |phaseOf x (hand u 3) - (phaseOf x u + d * 3)| ≤ 1 := by
  have e (z : ℤ) : ‖z‖ ≤ 1 ↔ |z| ≤ 1 := by rw [Int.norm_eq_abs]; exact_mod_cast Iff.rfl
  exact ⟨fun k u hu => (e _).1 (k u 3 ((occurs ..).2 ⟨hu, rfl⟩)), fun k u R o => by
    obtain ⟨hu, rfl⟩ := (occurs ..).1 o; exact (e _).2 (k u hu)⟩
theorem far {a a' : Fin 9} (ne : a ≠ a') {y z : ℤ} (k : |y - (z + ((a.val - 4) - (a'.val - 4)) * 3)| ≤ 1) : ¬ |y - z| ≤ 1 := by
  have : a.val ≠ a'.val := fun e => ne (Fin.ext e)
  rw [abs_le] at k ⊢; omega
variable (near' far' : PMF Bool)
theorem forgiving : (onPhases (shift := shift) ν x near' far').Forgiving 1 (near' true).toReal := fun hand w k =>
  (chance_of ν x _ fun u hu => if_pos (by simpa using (near_iff ..).1 k u hu)).ge
theorem sensitive : (onPhases (shift := shift) ν x near' far').Sensitive 1 (far' true).toReal := fun _ _ _ _ _ ne k =>
  (chance_of ν x _ fun u hu => if_neg (far ne ((near_iff ..).1 k u hu))).le
theorem met : Met := ⟨fun ν x near far => ⟨linear ν x _, forgiving ν x near far, sensitive ν x near far⟩, fun p hp =>
  ⟨PMF.ofFintype (fun c => if c then .ofReal p else .ofReal (1 - p)) (by
    rw [Fintype.sum_bool, if_pos rfl, if_neg (by simp), ← ENNReal.ofReal_add hp.1 (by linarith [hp.2])]; simp),
    by simp [ENNReal.toReal_ofReal hp.1]⟩⟩
theorem sure_true : ((pure true : PMF Bool) true).toReal = 1 := by show (PMF.pure true true).toReal = 1; simp
theorem sure_false : ((pure false : PMF Bool) true).toReal = 0 := by show (PMF.pure false true).toReal = 0; simp

theorem found (K w) : (onPhases (shift := honestShift) ν x (pure true) (pure false)).outcome (cycling (K + 1)) w =
    pure (fun j => some (x j), ∑ j, ((x j).val + 1)) := by
  refine outcome_sure _ (sure_cycling (host_step _) (f := fun y => decide (y.2 = x y.1)) (reply_of ν x _ fun y u => ?_) x
    (fun j => by simp) (fun j b hb => by simpa using hb.ne) K) w
  rw [map_add, add_sub_cancel_left, phase_shift]
  by_cases e : y.2 = x y.1
  · simp [e]
  · rw [if_neg, decide_eq_false e]
    have : y.2.val ≠ (x y.1).val := fun e' => e (Fin.ext e')
    rw [abs_le]; omega
theorem reached : Reached := fun ν x K w => ⟨found ν x K w, by
  show runs ((onPhases (shift := honestShift) ν (fun _ => 8) (pure true) (pure false)).outcome (cycling (K + 1)) w) = _
  rw [found, runs, mean_pure']
  simp only [sum_const, card_univ, Fintype.card_fin]
  norm_num⟩
theorem errs (hx : x ≠ 0) (e : ∀ (y : Fin 1280 × Fin 9) u, verdict (u + shift 3 y.1 y.2) u = pure true) (K w) :
    chance ((signers (shift := shift) ν x verdict).outcome (cycling (K + 1)) w) (fun y => ∃ j a, y j = some a ∧ a ≠ x j) = 1 := by
  rw [outcome_sure _ (sure_cycling (host_step _) (f := fun _ => true) (reply_of ν x _ e) 0 (fun _ => rfl)
    (fun j b hb => absurd hb (by simp)) K) w, chance, ← mean_ind, mean_pure']
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact ind_pos ⟨j, _, rfl, hj.symm⟩
theorem withoutS : WithoutS := fun ν x K w hx =>
  ⟨linear ν x _, sure_true ▸ forgiving (shift := honestShift) ν x (pure true) (pure true), errs ν x _ hx (fun _ _ => ite_self _) K w⟩
theorem withoutL : WithoutL := fun ν x K w hx =>
  ⟨sure_true ▸ forgiving (shift := fun _ _ _ => 0) ν x (pure true) (pure false),
    sure_false ▸ sensitive (shift := fun _ _ _ => 0) ν x (pure true) (pure false), errs ν x _ hx (fun _ _ => by simp) K w⟩
theorem guess {n m : ℕ} (l : PMF ((Fin n → Fin (m + 1)) × ℕ)) :
    mean (unif _) (fun x => chance l (· = x)) = (((m + 1 : ℕ) : ℝ≥0∞) ^ n)⁻¹ := by
  simp only [chance, ← mean_ind]
  rw [mean_comm]
  refine (mean_congr _ fun y _ => ?_).trans (mean_const _ _)
  simp only [eq_comm (a := y.1)]
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
theorem withoutF : WithoutF := fun ν w => by
  refine ⟨fun x => ⟨linear ν x _, fun j a a' hand w ne k => ?_, fun p hp k => ?_⟩, fun _ _ _ _ => rfl, fun X => ?_⟩
  · refine (chance_of ν x _ (l := pure false) fun u hu => ?_).trans_le sure_false.le
    have := far ne ((near_iff ..).1 k u hu)
    rw [decide_eq_false fun e => this (by simp [e])]
  · have := k (fun u _ => u + (0, 1)) w ((near_iff ..).2 fun u _ => by simp [phaseOf])
    rw [chance_of ν x _ (l := pure false) fun u _ => by rw [decide_eq_false (by simp)]] at this
    exact absurd (this.trans_eq sure_false) (not_le.2 hp)
  · exact (guess (m := 8) ((onBytes (shift := honestShift) ν 0).outcome X w)).trans (by
      rw [show ((8 + 1 : ℕ) : ℝ≥0∞) = 9 by norm_num])

/-! ## Figures -/
theorem miss {α : Type} (l : PMF ((Fin 1280 → Option α) × ℕ)) (x : Fin 1280 → α) : chance l (fun y => ∃ j, y j ≠ some (x j)) ≤
    chance l (fun y => ∃ j a, y j = some a ∧ a ≠ x j) + chance l fun y => ∃ j, y j = none := by
  simp only [chance, ← mean_ind]
  refine (mean_ind_mono _ fun y _ ⟨j, hj⟩ => ?_).trans (mean_ind_or_le _ _ _)
  rcases e : y.1 j with _ | a
  · exact .inr ⟨j, e⟩
  · exact .inl ⟨j, a, e, fun e' => hj (by rw [e, e'])⟩
theorem small {a : ℝ} {k : ℕ} (e : a ≤ 1 / 2 ^ k) : ENNReal.ofReal a ≤ 1 / 2 ^ k := by
  refine (ENNReal.ofReal_le_ofReal e).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
theorem whole {a : ℝ} {k : ℕ} (e : a ≤ k) : ENNReal.ofReal a ≤ k := (ENNReal.ofReal_le_ofReal e).trans (by simp)
theorem figures : Figures := by
  refine ⟨fun Φ S β w hL hS => ⟨fun hF K => ?_, fun hF => ⟨fun K => ?_, ?_, ?_⟩⟩, fun Φ S β K w => ⟨fun k => ?_, fun k => ?_⟩⟩
  · obtain ⟨k1, k2, k3⟩ := cycles _ _ Φ S β 1 _ (K + 1) w one_pos hL hF hS
    refine ⟨k1.trans (whole (k := 11520) (by norm_num)), (miss _ _).trans ((add_le_add k2 k3).trans ?_)⟩
    rw [sub_self, zero_pow K.succ_ne_zero, mul_zero, ENNReal.ofReal_zero, add_zero]
    exact small (by norm_num)
  · exact (cycles _ _ Φ S β _ _ K w one_half_pos hL hF hS).1.trans (whole (k := 23040) (by norm_num))
  · obtain ⟨_, k2, k3⟩ := cycles _ _ Φ S β _ _ 111 w one_half_pos hL hF hS
    refine (miss _ _).trans ((add_le_add k2 k3).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact small (by norm_num)
  · refine (votes _ _ Φ S β _ _ 800 w (by norm_num) hL hF hS).2.trans (small ?_)
    have e : Real.exp (-(800 : ℕ) * (1 / 2 - 1 / 2 ^ 199) ^ 2 / 2) ≤ 1 / 2 ^ 142 := by
      rw [one_div ((2 : ℝ) ^ 142), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 142), ← Real.exp_neg, Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      have : (0.4999 : ℝ) ^ 2 ≤ (1 / 2 - 1 / 2 ^ 199) ^ 2 := by gcongr; norm_num
      push_cast; nlinarith [Real.log_two_lt_d9]
    calc _ ≤ ((1280 : ℕ) * (9 : ℕ) : ℝ) * (1 / 2 ^ 142) := by gcongr
      _ ≤ _ := by norm_num
  · exact (uniform 1280 8 Φ S β 1 K w one_pos k).trans (whole (k := 6400) (by norm_num))
  · exact (uniform 1280 8 Φ S β _ K w one_half_pos k).trans (whole (k := 17920) (by norm_num))
end Graupel.Outside.Phases
