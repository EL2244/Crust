import Quantum.Weak.Proof.Thin
/-! # Counts and the two ends of the passes -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr ind pr_nonneg wsum_sum part_eq measure measure_keeps)
open scoped ENNReal
variable {Q G α β γ σ ε κ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) {mark : G → Bool}

/-! ## Counts -/
theorem calls_weak (hit stop : σ → Q → Prop) (w : ℝ) (t : Tree S Q R α) (s) {N}
    (c : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (weak h fin hit stop w t s).skel N := by
  induction t generalizing s N with
  | ret a => rw [weak, skel_after]; exact Law.calls_bind.2 ((Law.calls_iff.1 c).imp fun _ _ _ => trivial)
  | draw p k ih => exact fun b hb => ih b s (c b hb)
  | ask x k ih =>
    rw [weak]; split_ifs
    · trivial
    · trivial
    · rw [skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ c)).imp fun r _ u => ih r.1 r.2 u)
  | act m op k ih => exact fun o ho => ih o s (c o ho)
  | layer l f k ih =>
    intro o _
    match o with
    | 0 => exact ih s c
    | 1 => trivial
theorem calls_sample (hit stop : σ → Q → Prop) (t : Tree S Q R α) (s i) {N}
    (c : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (sample h hit stop t s i).skel N := by
  induction t generalizing s N i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s i (c b hb)
  | ask x k ih =>
    rw [sample]; split_ifs
    · trivial
    · rw [skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ c)).imp fun r _ u => ih r.1 r.2 _ u)
  | act m op k ih => exact fun o ho => ih o s i (c o ho)
  | layer l f k ih =>
    rw [sample]; split
    · exact fun _ _ => trivial
    · exact ih s _ c

theorem calls_survey (test halt : σ → Q → Prop) (w : ℝ) (t : Tree S Q R α) (s i) {N}
    (c : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (survey h test halt w t s i).skel N := by
  induction t generalizing s N i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s i (c b hb)
  | ask x k ih =>
    rw [survey]
    by_cases a : halt s x
    · rw [if_pos a]; trivial
    · rw [if_neg a, skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ c)).imp fun r _ u => ih r.1 r.2 _ u)
  | act m op k ih => exact fun o ho => ih o s i (c o ho)
  | layer l f k ih =>
    rw [survey]; split
    · exact fun _ _ => trivial
    · intro o _
      match o with
      | 0 => exact ih s _ c
      | 1 => trivial
theorem calls_wreport (cl : Bool) (hit stop : σ → Q → Prop) (w : ℝ) (t : Tree S Q R α) (s) {N}
    (c : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (wreport h cl hit stop w t s).skel N := by
  induction t generalizing s N with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s (c b hb)
  | ask x k ih =>
    rw [wreport]
    by_cases a : hit s x
    · rw [if_pos a]; trivial
    rw [if_neg a]; split_ifs
    · trivial
    · rw [skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ c)).imp fun r _ u => ih r.1 r.2 u)
  | act m op k ih => exact fun o ho => ih o s (c o ho)
  | layer l f k ih =>
    intro o _
    match o with
    | 0 => exact ih s c
    | 1 => exact fun _ _ => trivial

/-! ## The two ends -/
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
theorem asks_o {o : Q → Bool} {P : Q → Prop} {f : Prog Q R β} (u : Law.Plain o f 1) (a : Asks P f) : ∃ x, o x ∧ P x := by
  obtain ⟨x, k, rfl, px⟩ := a
  exact ⟨x, u.1, px⟩
/-- With full tests the run is a watched run, when the set rest stops nothing in a layer that hit does not. -/
theorem fm_weak_zero {hit stop rest : σ → Q → Prop} {o : Q → Bool} (hcl : ∀ s x, ¬ hit s x → (rest s x ↔ stop s x))
    (hl : ∀ s x, rest s x → o x → hit s x) {t : Tree S Q R α} {c q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (φ ψ s e) :
    fm E val (weak h fin hit stop 0 t s) φ ψ e = fm E val (watch h fin hit rest t s) φ ψ e := by
  induction t generalizing q d n ψ s e with
  | ret a => rfl
  | draw p k ih =>
    simp only [weak, watch, fm_draw]
    refine tsum_congr fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    · rw [ih b (ht b ((PMF.mem_support_iff _ _).2 hb))]
  | ask x k ih =>
    by_cases a : hit s x
    · simp [weak, watch, a]
    · by_cases b : stop s x
      · simp [weak, watch, a, b, (hcl s x a).2 b]
      · have r : ¬ rest s x := fun r => b ((hcl s x a).1 r)
        simp only [weak, watch, a, b, r, if_false, fm_after]
        exact tsum_congr fun y => by rw [ih _ (ht.2 _)]
  | act m op k ih => simp only [weak, watch, fm_act]; exact Finset.sum_congr rfl fun o _ => ih o (ht.2 o) _ s e
  | layer l f k ih =>
    have none : ∀ z, ¬ (¬ Meets (hit s) l f z ∧ Meets (rest s) l f z) := fun z ⟨p, u, hu, a⟩ =>
      p ⟨u, hu, by
        obtain ⟨x', k', e', rx⟩ := a
        have u1 := ht.1 (z.1 u); rw [e'] at u1
        exact ⟨x', k', e', hl s x' rx u1.1⟩⟩
    rw [fm_weak_layer E val h fin (by norm_num), fm_watch_layer, ih ht.2.2.2]
    have c1 : scale 0 (Meets (hit s) l f) ψ = cut (fun z => ¬ Meets (hit s) l f z ∧ ¬ Meets (rest s) l f z) ψ := by
      funext z; simp only [scale, cut]; by_cases p : Meets (hit s) l f z
      · simp [p]
      · have : ¬ Meets (rest s) l f z := fun q => none z ⟨p, q⟩
        simp [p, this]
    have c2 : cut (fun z => ¬ Meets (hit s) l f z ∧ Meets (rest s) l f z) ψ = 0 := funext fun z => by
      simp only [cut, Pi.zero_apply]; rw [if_neg (none z)]
    rw [c1, c2]
    simp [M]

/-- A classical find or a stop. -/
def halted : Verdict β → ℝ≥0∞ := Textbook.ind fun v => v = .found false ∨ v = .stopped
/-- With no test, the run is the game but for classical finds and stops. -/
theorem serve_between {hit stop : σ → Q → Prop} {t : Tree S Q R α} {c ok q d n} (ht : t.Caps c ok q d n) {φ : β → ℝ≥0∞}
    (hφ : ∀ b, φ b ≤ 1) (ψ s e) :
    fm E val (weak h fin hit stop 1 t s) (onDone φ) ψ e ≤ fm E val (t.serve h fin s) φ ψ e ∧
      fm E val (t.serve h fin s) φ ψ e ≤ fm E val (weak h fin hit stop 1 t s) (onDone φ) ψ e +
        fm E val (weak h fin hit stop 1 t s) halted ψ e := by
  induction t generalizing q d n ψ s e with
  | ret a =>
    simp only [weak, Tree.serve, fm_after, fm_ret, onDone, halted, Textbook.ind]
    simp
  | draw p k ih =>
    simp only [weak, Tree.serve, fm_draw, ← wsum_add]
    exact ⟨wsum_le fun b hb => (ih b (ht b hb) ψ s e).1, wsum_le fun b hb => (ih b (ht b hb) ψ s e).2⟩
  | ask x k ih =>
    by_cases a : hit s x ∨ stop s x
    · have top := fm_le E val (caps_serve (h := h) (ok' := fun _ => True) fin ht (fun _ _ _ => trivial) s) hφ ψ e
      rcases a with a | a
      · simp only [weak, a, if_true, fm_ret, onDone, zero_mul, zero_le, true_and, halted, Textbook.ind, true_or, if_true, one_mul,
          zero_add]
        exact top
      · by_cases b : hit s x
        · simp only [weak, b, if_true, fm_ret, onDone, zero_mul, zero_le, true_and, halted, Textbook.ind, true_or, if_true, one_mul,
            zero_add]
          exact top
        · simp only [weak, b, a, if_false, if_true, fm_ret, onDone, zero_mul, zero_le, true_and, halted, Textbook.ind, or_true, one_mul,
            zero_add]
          exact top
    · have b : ¬ hit s x := fun b => a (.inl b)
      have c : ¬ stop s x := fun c => a (.inr c)
      simp only [weak, b, c, if_false, Tree.serve, fm_after, ← wsum_add]
      exact ⟨wsum_le fun r _ => (ih _ (ht.2 _) ψ _ _).1, wsum_le fun r _ => (ih _ (ht.2 _) ψ _ _).2⟩
  | act m op k ih =>
    simp only [weak, Tree.serve, fm_act, ← Finset.sum_add_distrib]
    exact ⟨Finset.sum_le_sum fun o _ => (ih o (ht.2 o) _ s e).1, Finset.sum_le_sum fun o _ => (ih o (ht.2 o) _ s e).2⟩
  | layer l f k ih =>
    rw [fm_weak_layer E val h fin (by norm_num), fm_weak_layer E val h fin (by norm_num), Tree.serve, fm_layer, scale_one]
    simp only [onDone, halted, Textbook.ind, Verdict.found.injEq, Bool.true_eq_false, false_or, reduceCtorEq, if_false, zero_mul, add_zero]
    exact ih ht.2.2.2 _ s e

variable {hit stop : σ → Q → Prop}
theorem caps_survey {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s i) : (survey h hit stop w t s i).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s i
  | ask x k ih =>
    rw [survey]
    by_cases a : stop s x
    · rw [if_pos a]; trivial
    · rw [if_neg a]; exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2 i
  | act m op k ih => exact ⟨ht.1, fun j => ih j (ht.2 j) s i⟩
  | layer l f k ih =>
    rw [survey]; split
    · exact ⟨measure_keeps, fun _ => trivial⟩
    · refine ⟨trial_keeps h0 h1 _, fun j => ?_⟩
      match j with
      | 0 => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s _⟩
      | 1 => trivial
theorem caps_wreport {cl : Bool} {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s) : (wreport h cl hit stop w t s).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    rw [wreport]
    by_cases a : hit s x
    · rw [if_pos a]; trivial
    rw [if_neg a]; split_ifs
    · trivial
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih =>
    refine ⟨trial_keeps h0 h1 _, fun i => ?_⟩
    match i with
    | 0 => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
    | 1 => exact ⟨measure_keeps, fun _ => trivial⟩
/-- The reporter outputs a point of the set exactly when the run finds in a layer, or classically if cl is set. -/
theorem report_weak (cl : Bool) {w : ℝ} (hw : w ^ 2 ≤ 1) (t : Tree S Q R α) (ψ s e) :
    fm E val (wreport h cl hit stop w t s) (met hit) ψ e =
      fm E val (weak h fin hit stop w t s) (fun v => isFound true v + (if cl then 1 else 0) * isFound false v) ψ e := by
  induction t generalizing ψ s e with
  | ret a => simp [wreport, weak, fm_after, fm_ret, met_none]
  | draw p k ih => simp only [wreport, weak, fm_draw, ih]
  | ask x k ih =>
    by_cases a : hit s x
    · simp only [wreport, weak, a, if_true, fm_ret, isFound_found, Bool.false_eq_true, if_false, zero_add, if_true, mul_one]
      cases cl
      · simp [met_none]
      · rw [if_pos rfl, if_pos rfl, met, Textbook.ind, if_pos ⟨_, rfl, x, rfl, a⟩]
    · by_cases b : stop s x
      · simp [wreport, weak, a, b, fm_ret, met_none]
      · simp only [wreport, weak, a, b, if_false, fm_after, ih]
  | act m op k ih => simp only [wreport, weak, fm_act, ih]
  | layer l f k ih =>
    rw [fm_weak_layer E val h fin hw, wreport, fm_act, Fin.sum_univ_two, trial_zero]
    simp only [fm_layer, fm_act, fm_ret, ih, isFound_found, if_true]
    congr 1
    rw [← M_trial_one w hw]
    simp only [Bool.true_eq_false, if_false, add_zero, one_mul, mul_zero]
    have hc : cut (Meets (hit s) l f) (trial w (Meets (hit s) l f) 1 *ᵥ ψ) = trial w (Meets (hit s) l f) 1 *ᵥ ψ := by
      rw [trial_one]; funext z; simp only [cut, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp_all
    rw [← hc]
    exact measure_met hit l f s _

variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
section
variable {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'} {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
  (F : Sits L E A o c a k q d n)
include F
theorem at_weak (hit stop : L.σ → Q → Prop) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (φ : Verdict α' → ℝ≥0∞) (g e) :
    Term.at E ⟨(tested L A hit stop w).shadow i, φ⟩ g e =
      ∑' r, first L E i g e r * fm (tab E g) (sure E g) (weak L.host L.last hit stop w (A.tree r.1.1) r.1.2) φ A.start r.2 :=
  at_after F (fun y => caps_weak _ L.last hit stop h0 h1 (F.counts.2 y.1) (served F.pointwise) _) _ g e
theorem at_survey (hit stop : L.σ → Q → Prop) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (m) (φ : Option (Set Q × L.σ) → ℝ≥0∞) (g e)
    {h : Host L} (hp : Law.Pointwise o (Sum.elim a fun _ => true) k h) :
    Term.at E ⟨(surveyed (withHost L h) A hit stop w m).shadow i, φ⟩ g e =
      ∑' r, first L E i g e r * fm (tab E g) (sure E g) (survey h hit stop w (A.tree r.1.1) r.1.2 m) φ A.start r.2 :=
  at_after F (fun y => caps_survey _ h0 h1 (F.counts.2 y.1) (served hp) _ _) _ g e
theorem at_report (cl : Bool) (hit stop : L.σ → Q → Prop) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (φ : Option (Set Q × L.σ) → ℝ≥0∞) (g e) :
    Term.at E ⟨(reporter L A cl hit stop w).shadow i, φ⟩ g e =
      ∑' r, first L E i g e r * fm (tab E g) (sure E g) (wreport L.host cl hit stop w (A.tree r.1.1) r.1.2) φ A.start r.2 :=
  at_after F (fun y => caps_wreport _ h0 h1 (F.counts.2 y.1) (served F.pointwise) _) _ g e
end

theorem ends : Ends := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop P ns
  have done : onDone (Textbook.ind P) = Textbook.ind fun v => ∃ b, v = Verdict.done b ∧ P b := funext fun v => by
    rcases v with _ | _ | b <;> simp [onDone, Textbook.ind]
  have zero (rest : L.σ → Q → Prop) (hcl : ∀ s x, ¬ hit s x → (rest s x ↔ stop s x)) (hl : ∀ s x, rest s x → o x → hit s x)
      (φ : Verdict α' → ℝ≥0∞) : (⟨(tested L A hit stop 0).shadow i, φ⟩ : Term R' L.V).val E L.ν = (seen A i L.host hit rest φ).val E L.ν :=
    F.same _ _ fun E' F' g e => by
      rw [at_seen F' F'.pointwise, at_weak F' hit stop le_rfl zero_le_one]
      exact tsum_congr fun r => by rw [fm_weak_zero _ _ _ _ hcl hl (F'.counts.2 _)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := zero stop (fun _ _ _ => Iff.rfl) (fun s x hs ho => ((ns s x hs) ho).elim) (isFound true)
    rw [seen, isFound, val_pr, val_pr] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 this
  · intro V
    have := zero stop (fun _ _ _ => Iff.rfl) (fun s x hs ho => ((ns s x hs) ho).elim) (Textbook.ind V)
    rw [val_pr, seen, val_pr] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 this
  · have lifted := F.lift (∅ : Finset Unit) ⟨(tested L A hit stop 1).shadow i, isFound true⟩ (fun _ => ⟨.ret (), fun _ => 0⟩) 0 0 0
      fun E' F' g e => by
        rw [Finset.sum_empty, add_zero, add_zero, at_weak F' hit stop zero_le_one le_rfl]
        simp only [fm_found _ _ _ _ (by norm_num : (1 : ℝ) ^ 2 ≤ 1), one_pow, sub_self, ENNReal.ofReal_zero, zero_mul, mul_zero,
          tsum_zero, le_refl]
    rw [Finset.sum_empty, add_zero, add_zero, isFound, val_pr, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at lifted
    exact le_antisymm lifted (pr_nonneg _ _)
  · have lifted := F.lift3 ⟨(tested L A hit stop 1).shadow i, onDone (Textbook.ind P)⟩ (full A i L.host P) (full A i L.host P)
      (full A i L.host P) 1 0 0 0 0 fun E' F' g e => by
        rw [at_weak F' hit stop zero_le_one le_rfl, at_full F' F'.pointwise]
        simp only [zero_mul, add_zero, one_mul]
        exact wsum_le fun r _ => (serve_between _ _ _ _ (F'.counts.2 r.1.1) (fun b => Textbook.ind_le P b) _ _ _).1
    simp only [zero_mul, add_zero, one_mul] at lifted
    rw [done, val_pr, val_full F F.pointwise] at lifted
    exact (ENNReal.ofReal_le_ofReal_iff (pr_nonneg _ _)).1 lifted
  · have lifted := F.lift3 (full A i L.host P) ⟨(tested L A hit stop 1).shadow i, onDone (Textbook.ind P)⟩
      ⟨(tested L A hit stop 1).shadow i, halted⟩ (full A i L.host P) 1 1 0 0 0 fun E' F' g e => by
        rw [at_weak F' hit stop zero_le_one le_rfl, at_weak F' hit stop zero_le_one le_rfl, at_full F' F'.pointwise]
        simp only [zero_mul, add_zero, one_mul]
        rw [← wsum_add]
        exact wsum_le fun r _ => (serve_between _ _ _ _ (F'.counts.2 r.1.1) (fun b => Textbook.ind_le P b) _ _ _).2
    simp only [zero_mul, add_zero, one_mul] at lifted
    rw [done, val_pr, halted, val_pr, val_full F F.pointwise, ← ENNReal.ofReal_add (pr_nonneg _ _) (pr_nonneg _ _)] at lifted
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _))).1 lifted
  · intro cl w w0 w1
    have same := F.same ⟨(reporter L A cl hit stop w).shadow i, met hit⟩
      ⟨(tested L A hit stop w).shadow i, fun v => isFound true v + (if cl then 1 else 0) * isFound false v⟩ fun E' F' g e => by
        rw [at_report F' cl hit stop w0 w1, at_weak F' hit stop w0 w1]
        exact tsum_congr fun r => by rw [report_weak _ _ _ _ cl (by nlinarith)]
    cases cl
    · simp only [Bool.false_eq_true, if_false, zero_mul, add_zero] at same ⊢
      rw [met, val_pr, show (fun v => isFound true v) = isFound (β := α') true from rfl, isFound, val_pr] at same
      exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 same
    simp only [if_true, one_mul] at same ⊢
    have split : (⟨(tested L A hit stop w).shadow i, fun v => isFound true v + isFound false v⟩ : Term R' L.V).val E L.ν =
        (⟨(tested L A hit stop w).shadow i, isFound true⟩ : Term R' L.V).val E L.ν +
          (⟨(tested L A hit stop w).shadow i, isFound false⟩ : Term R' L.V).val E L.ν := by
      simp only [Term.val, avg, mul_add, ENNReal.tsum_add]
    rw [split, met, val_pr, isFound, val_pr, isFound, val_pr, ← ENNReal.ofReal_add (pr_nonneg _ _) (pr_nonneg _ _)] at same
    exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _))).1 same
theorem counts : Counts := fun _ _ _ _ _ _ _ _ L _ i A _ c _ _ _ _ _ F cl hit stop w m m' h0 h1 =>
  ⟨⟨⟨F.counts.1, fun _ => caps_after_none fun y => caps_weak _ _ hit stop h0 h1 (F.counts.2 y.1) (served F.pointwise) _⟩,
      fun _ _ hN => by
        simp only [tested, skel_after]
        exact Law.calls_bind.2 ((Law.calls_bind.1 hN).imp fun y _ u => calls_weak _ _ hit stop w _ _ u)⟩,
    ⟨⟨F.counts.1, fun _ => caps_after_none fun y => caps_wreport _ h0 h1 (F.counts.2 y.1) (served F.pointwise) _⟩,
      fun _ _ hN => by
        simp only [reporter, skel_after]
        exact Law.calls_bind.2 ((Law.calls_bind.1 hN).imp fun y _ u => calls_wreport _ _ cl hit stop w _ _ u)⟩,
    ⟨⟨F.counts.1, fun _ => caps_after_none fun y => caps_sample _ hit stop (F.counts.2 y.1) (served F.pointwise) _ _⟩,
      fun _ _ hN => by
        simp only [sampled, skel_after]
        exact Law.calls_bind.2 ((Law.calls_bind.1 hN).imp fun y _ u => calls_sample _ _ hit stop _ _ _ u)⟩,
    ⟨⟨F.counts.1, fun _ => caps_after_none fun y => caps_survey _ h0 h1 (F.counts.2 y.1) (served F.pointwise) _ _⟩,
      fun _ _ hN => by
        simp only [surveyed, skel_after]
        exact Law.calls_bind.2 ((Law.calls_bind.1 hN).imp fun y _ u => calls_survey _ _ hit stop w _ _ _ u)⟩⟩
end Quantum.Weak
