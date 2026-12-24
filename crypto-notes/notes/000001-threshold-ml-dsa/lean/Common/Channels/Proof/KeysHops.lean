import Common.Channels.Statement.Keys
import Common.Channels.Proof.Joint
/-! # From real secrets to uniform ones -/
noncomputable section
namespace Common.Channels
open Classical Function Suite
open scoped ENNReal
variable {O Q Q' K Y X : Type} {RO : O → Type} {R : Q → Type} {R' : Q' → Type} {κ : Capsule K} {σ : Slots} [AddCommGroup Y]
  (F : K → Half κ σ X → Y) (D : Network κ σ O RO X Y) (E : Env O RO)

theorem exchange_via (ct : Fin σ.n → κ.CT) (ora : (y : O) → Prog Q R (RO y)) (mine : Fin σ.n → Half κ σ X → Prog Q R Y) (theirs)
    (g : (x : Q) → Prog Q' R' (R x)) (y) : (exchange ct ora mine theirs y).via g =
      exchange ct (fun y => (ora y).via g) (fun s x => (mine s x).via g) (fun j c t x => (theirs j c t x).via g) y := by
  rcases y with y | s | ⟨s, c⟩ | ⟨j, c, x⟩ <;> simp only [exchange, via_bind, via_pure]
/-- The game in which honest ciphertexts are spared, and slot `s` has the secret `sec s`. -/
def sparedGame (keys : Fin σ.U → κ.EK × κ.DK) (ct : Fin σ.n → κ.CT) (sec : Fin σ.n → K) : Prog O RO Prop :=
  (D fun j => (keys j).1).via (exchange ct call (fun s x => pure (F (sec s) x))
    (spared F ct (fun s x => pure (F (sec s) x)) fun j c => pure (κ.decaps (keys j).2 c)))
theorem slotOf_some {ct : Fin σ.n → κ.CT} {j c t s} (h : slotOf ct j c t = some s) : ct s = c ∧ (t = some s ∨ σ.host s = j) := by
  unfold slotOf at h
  split_ifs at h with a b
  · obtain ⟨s', e, e'⟩ := a
    cases h.symm.trans e; exact ⟨e', .inl h⟩
  · cases h; exact ⟨b.choose_spec.2, .inr b.choose_spec.1⟩
theorem slotOf_none {ct : Fin σ.n → κ.CT} {j c t} (h : slotOf ct j c t = none) (s) (hs : σ.host s = j) : ct s ≠ c := fun e => by
  unfold slotOf at h
  split_ifs at h with a b
  · obtain ⟨s', e, -⟩ := a; cases h.symm.trans e
  · exact b ⟨s, hs, e⟩
theorem law_sample {β : Type} (l : PMF β) (f : β → Prog O RO Prop) : E.law (sample l >>= f) True = mean l fun a => E.law (f a) True := by
  rw [Env.law_sample_seq, PMF.bind_apply]; rfl
theorem mean_drawAll (φ : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K) → ℝ≥0∞) : mean drawAll φ =
    mean (each σ.U fun _ => κ.keygen) fun keys => mean (each σ.n fun s => κ.encaps (keys (σ.host s)).1) fun cap => φ (keys, cap) := by
  refine (mean_bind ..).trans (mean_congr _ fun _ _ => (mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..))
theorem fails (s : Fin σ.n) : mean drawAll (fun w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K) =>
    ind (κ.decaps (w.1 (σ.host s)).2 (w.2 s).1 ≠ (w.2 s).2)) = .ofReal κ.failure := by
  rw [Capsule.failure, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true, mean_drawAll, mean_each_update _ (σ.host s)]
  refine (mean_congr _ fun k _ => ?_).trans (mean_bind ..).symm
  refine Eq.trans ?_ (mean_bind ..).symm
  refine (mean_congr _ fun keys _ => ?_).trans (mean_const ..)
  rw [mean_each_update _ s]
  simp only [update_self, mean_const]
  exact mean_congr _ fun c _ => (mean_pure _ ind).symm
theorem real_le : E.law (realKeys F D) True ≤
    mean drawAll (fun w => E.law (sparedGame F D w.1 (fun s => (w.2 s).1) fun s => (w.2 s).2) True) + σ.n * .ofReal κ.failure := by
  rw [realKeys, law_sample]
  refine (mean_le_add_bad _ (B := fun w => ∃ s ∈ Finset.univ, κ.decaps (w.1 (σ.host s)).2 (w.2 s).1 ≠ (w.2 s).2)
    (fun _ => PMF.coe_le_one _ _) fun w _ ok => le_of_eq ?_).trans (add_le_add le_rfl ((mean_ind_exists_le ..).trans_eq ?_))
  · obtain ⟨keys, cap⟩ := w
    push_neg at ok
    refine congrArg (fun h => E.law (Prog.via h _) True) (funext fun y => ?_)
    have e (j c t x) (ht : ∀ s ∈ t, σ.host s = j) : spared (Q := O) (R := RO) F (fun s => (cap s).1)
        (fun s x => pure (F (cap s).2 x)) (fun j c => pure (κ.decaps (keys j).2 c)) j c t x = pure (F (κ.decaps (keys j).2 c) x) := by
      unfold spared
      cases h : slotOf (fun s => (cap s).1) j c t with
      | none => rfl
      | some s =>
        obtain ⟨a, b⟩ := slotOf_some h
        rw [← a, ← b.elim (ht s) id, ok s (Finset.mem_univ _)]; rfl
    rcases y with y | s | ⟨s, c⟩ | ⟨j, c, x⟩ <;> simp only [exchange]
    · rw [e _ _ _ _ fun _ h => by cases h; rfl]
    · rw [e _ _ none _ fun _ h => by cases h]
  · simp only [fails, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

variable [Fintype K] [Inhabited K]
/-- Slots below `m` have uniform secrets. -/
def stage (m : ℕ) : ℝ≥0∞ := mean drawAll fun w => mean (unif (Fin σ.n → K)) fun u =>
  E.law (sparedGame F D w.1 (fun s => (w.2 s).1) fun s => if s.val < m then u s else (w.2 s).2) True
theorem mean_unif_update (i : Fin σ.n) (g : (Fin σ.n → K) → ℝ≥0∞) :
    mean (unif (Fin σ.n → K)) g = mean (unif K) fun a => mean (unif (Fin σ.n → K)) fun v => g (update v i a) := by
  rw [unif_pi, mean_each_update _ i]
theorem toCca_via (m : Fin σ.n) (k : κ.EK × κ.DK) (c : κ.CT) (b : K)
    (g : (x : O ⊕ κ.CT) → Prog O RO (Two RO (fun _ => Option K) x)) (g1 : ∀ y, g (.inl y) = call y)
    (g2 : ∀ y ≠ c, g (.inr y) = pure (some (κ.decaps k.2 y))) : E.law ((toCca F D m (k.1, c, b)).via g) True =
    mean (each σ.U fun _ => κ.keygen) fun keys => mean (each σ.n fun s => κ.encaps (update keys (σ.host m) k (σ.host s)).1) fun cap =>
      mean (unif (Fin σ.n → K)) fun u => E.law (sparedGame F D (update keys (σ.host m) k) (update (fun s => (cap s).1) m c)
        fun s => if s < m then u s else if s = m then b else (cap s).2) True := by
  have ek (keys : Fin σ.U → κ.EK × κ.DK) : update (fun j => (keys j).1) (σ.host m) k.1 = fun j => (update keys (σ.host m) k j).1 :=
    (comp_update Prod.fst keys _ k).symm
  simp only [toCca, via_bind, via_sample, law_sample, ek, via_via, exchange_via]
  refine mean_congr _ fun keys _ => mean_congr _ fun cap _ => mean_congr _ fun u _ => ?_
  refine congrArg (fun h => E.law (Prog.via h _) True) (funext fun y => ?_)
  congr 1
  · funext y; simp only [Prog.via, g1]; exact bind_pure (m := Prog O RO) _
  · funext j c' t x
    unfold spared
    cases h : slotOf (update (fun s => (cap s).1) m c) j c' t with
    | some s => rfl
    | none =>
      simp only [Option.elim, via_map]
      split_ifs with e
      · have := slotOf_none h m e.symm
        rw [update_self] at this
        simp only [Prog.via, g2 _ this.symm, e, update_self]; rfl
      · rw [update_of_ne e]; rfl
theorem stage_eq (m : Fin σ.n) (i : ℕ) : stage F D E i = mean κ.keygen fun k => mean (κ.encaps k.1) fun c =>
    mean (each σ.U fun _ => κ.keygen) fun keys => mean (each σ.n fun s => κ.encaps (update keys (σ.host m) k (σ.host s)).1) fun cap =>
      mean (unif (Fin σ.n → K)) fun u => E.law (sparedGame F D (update keys (σ.host m) k) (update (fun s => (cap s).1) m c.1)
        fun s => if s.val < i then u s else (update cap m c s).2) True := by
  rw [stage, mean_drawAll, mean_each_update _ (σ.host m)]
  refine mean_congr _ fun k _ => (mean_congr _ fun keys _ => ?_).trans (mean_comm ..)
  rw [mean_each_update _ m, update_self]
  refine mean_congr _ fun c _ => mean_congr _ fun cap _ => ?_
  rw [show (fun s => (update cap m c s).1) = update (fun s => (cap s).1) m c.1 from comp_update Prod.fst cap m c]
theorem cca_eq (m : Fin σ.n) : κ.kem.cca E (toCca F D m) = (stage F D E m).toReal - (stage F D E (m + 1)).toReal := by
  rw [stage_eq F D E m m, stage_eq F D E m (m + 1)]
  simp only [Kem.cca, Env.Pr, Capsule.kem, law_sample, if_true, Bool.false_eq_true, if_false]
  congr 2 <;> refine mean_congr _ fun k _ => mean_congr _ fun c _ => ?_
  · refine (mean_congr _ fun _ _ => toCca_via F D E m k c.1 c.2 _ (fun _ => rfl) fun _ h => if_neg h).trans ((mean_const ..).trans ?_)
    refine mean_congr _ fun keys _ => mean_congr _ fun cap _ => mean_congr _ fun u _ => ?_
    congr 3; funext s
    by_cases e : s = m
    · simp [e]
    · simp only [e, if_false, update_of_ne e, Fin.lt_def]
  · refine (mean_congr _ fun b _ => toCca_via F D E m k c.1 b _ (fun _ => rfl) fun _ h => if_neg h).trans ((mean_comm ..).trans (mean_congr _ fun keys _ =>
      (mean_comm ..).trans (mean_congr _ fun cap _ => ?_)))
    rw [mean_unif_update m]
    refine mean_congr _ fun b _ => mean_congr _ fun u _ => ?_
    congr 3; funext s
    by_cases e : s = m
    · simp [e]
    · have : s.val ≠ m.val := fun x => e (Fin.ext x)
      simp only [e, if_false, update_of_ne e, Fin.lt_def]
      exact if_congr (by omega) rfl rfl
theorem stage_zero : stage F D E 0 =
    mean drawAll fun w => E.law (sparedGame F D w.1 (fun s => (w.2 s).1) fun s => (w.2 s).2) True :=
  mean_congr _ fun _ _ => (mean_congr _ fun _ _ => by simp only [Nat.not_lt_zero, if_false]).trans (mean_const ..)
/-- The PRF under the keys of the table `T`, and under `u` where it has none. -/
def filled {X' : Type} (F : K → X' → Y) (T : Fin σ.n → Option K) (u : Fin σ.n → K) :
    (c : O ⊕ Fin σ.n × X') → Prog O RO (Two RO (fun _ => Y) c)
  | .inl y => call y | .inr y => pure (F ((T y.1).getD (u y.1)) y.2)
/-- Keys that are drawn at first use may be drawn at the start. -/
theorem eager {X' : Type} (F : K → X' → Y) (p : Prog (O ⊕ Fin σ.n × X') (Two RO fun _ => Y) Prop) (T e) :
    wins (under E.answer (underKeys F)) p (T, e) = mean (unif (Fin σ.n → K)) fun u => wins E.answer (p.via (filled F T u)) e := by
  simp only [wins, lawWith_via]
  induction p generalizing T e with
  | ret a => simp only [mean_lawWith_ret, mean_const]
  | draw q k ih => simp only [mean_lawWith_draw]; rw [mean_comm]; exact mean_congr q fun b _ => ih b T e
  | ask x k ih =>
    simp only [mean_lawWith_ask]
    rcases x with y | y
    · simp only [under, underKeys, filled, lawWith_map, lawWith_call, mean_map]
      rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 T r.2
    · simp only [under, underKeys, lawWith_map, lawWith_lookup, mean_map]
      have f (T u) : lawWith E.answer (filled (RO := RO) F T u (.inr y)) e = .pure (F ((T y.1).getD (u y.1)) y.2, e) := rfl
      simp only [f, mean_pure]
      cases c : T y.1 with
      | some v => rw [peek_some c, mean_pure]; exact ih _ T e
      | none =>
        rw [peek_none c, mean_map, mean_unif_update y.1]
        refine mean_congr _ fun a _ => (ih _ _ e).trans (mean_congr _ fun u _ => ?_)
        have (i i' : DecidableEq (Fin σ.n)) :
            filled (RO := RO) F (@update _ _ i T y.1 (some a)) u = filled F T (@update _ _ i' u y.1 a) := by
          funext z
          rcases z with z | z
          · rfl
          · by_cases q : z.1 = y.1
            · simp only [filled, q, update_self, c, Option.getD]
            · simp only [filled, ne_eq, q, not_false_eq_true, update_of_ne]
        simp only [update_self, Option.getD]
        rw [this _ (instDecidableEqFin _)]
theorem stage_last : stage F D E σ.n = E.law (Prod.fst <$> (toPrfOfSlots F D).serve (underKeys F) fun _ => none) True := by
  rw [Env.law_true, stage]
  simp only [toPrfOfSlots, serve_seq, serve_sample, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_sample]
  rw [mean_comm E.start]
  refine mean_congr _ fun w _ => ?_
  simp only [mean_lawWith_serve, Env.law_true]
  rw [mean_comm]
  refine mean_congr _ fun e _ => Eq.trans (mean_congr _ fun u _ => ?_) (eager E F _ _ e).symm
  rw [via_via, wins]
  simp only [exchange_via, Fin.is_lt, if_true, sparedGame]
  congr 4
  funext j c t x
  unfold spared
  cases slotOf (fun s => (w.2 s).1) j c t <;> rfl
end Common.Channels
