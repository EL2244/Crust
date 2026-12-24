import Common.Threshold.Refused.Witness.Spec
import Common.Threshold.Refused.Main
import Common.Threshold.Proof.Idle
/-! # The toys as functions: answers, chances and logs -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function
open scoped ENNReal

/-! ## Chances of programs with no calls -/
def val (p : Prog Empty (fun _ => Unit) Prop) : ℝ≥0∞ := (lawWith Env.closed.answer p ()).map Prod.fst True
theorem pr_val (p) : Env.closed.Pr p = (val p).toReal := congrArg (fun q : PMF Prop => (q True).toReal) (PMF.pure_bind _ _)
theorem val_ret (P : Prop) : val (.ret P) = if P then 1 else 0 := by
  simp [val, lawWith, PMF.pure_map, PMF.pure_apply]
theorem val_draw {β : Type} (q : PMF β) (k) : val (.draw q k) = ∑' b, q b * val (k b) := by
  simp only [val, lawWith, PMF.map_bind, PMF.bind_apply]

variable {step : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool} {α : Type}
/-- Static corruption with a rule on steps. -/
abbrev ruled (al : Log (scheme step) → Bool → ℕ → Command toy ⊕ Unit → Prop) : Model (scheme step) :=
  { static step with allows := al }
variable {al : Log (scheme step) → Bool → ℕ → Command toy ⊕ Unit → Prop}
/-- The game lets the step run. -/
def Runs (al : Log (scheme step) → Bool → ℕ → Command toy ⊕ Unit → Prop) (w : Log (scheme step)) (i : Bool) (run : ℕ)
    (x : Command toy ⊕ Unit) : Prop := ¬ w.Corrupt i ∧ al w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
/-- The state after a step. -/
def next (g : Config (scheme step)) (i : Bool) (run : ℕ) (x : Command toy ⊕ Unit) : Config (scheme step) :=
  ⟨g.log.add (.step i run x (step x (g.state i)).1 []), update g.state i (step x (g.state i)).2, ()⟩
theorem answer_step (g : Config (scheme step)) (i run x) : (ruled al).answer (.step i run x) g =
    if Runs al g.log i run x then .draw (pure ()) fun _ => .ret (some ((step x (g.state i)).1, []), next g i run x)
    else .ret (none, g) := by
  rw [Model.answer]
  by_cases h : Runs al g.log i run x
  · rw [if_pos h]
    refine (if_pos h).trans ?_
    refine congrArg (Prog.draw (pure ())) (funext fun _ => congrArg Prog.ret (congrArg (Prod.mk _) ?_))
    unfold next
    congr
    exact Subsingleton.elim _ _
  · rw [if_neg h]; exact if_neg h
theorem answer_corrupt (g : Config (scheme step)) (i) : (ruled al).answer (.corrupt i) g = .ret (none, g) := by
  rw [Model.answer, if_neg fun h => h.1]; rfl
/-- The chance of the goal for the rest of a play. -/
def rest (M : Model (scheme step)) (win : Goal (scheme step) α) (p : Prog (Move (scheme step)) Move.Reply α)
    (g : Config (scheme step)) : ℝ≥0∞ := val ((p.serve M.answer g).bind fun r => win r.1 r.2)
variable {win : Goal (scheme step) α} {g : Config (scheme step)}
theorem rest_ret {M} (a : α) : rest M win (.ret a) g = val (win a g) := rfl
theorem rest_draw {M} {β : Type} (q : PMF β) (k) : rest M win (.draw q k) g = ∑' b, q b * rest M win (k b) g := val_draw ..
theorem rest_corrupt (i k) : rest (ruled al) win (.ask (.corrupt i) k) g = rest (ruled al) win (k none) g := by
  unfold rest; rw [Prog.serve, answer_corrupt]; rfl
theorem rest_barred {i run x} (h : ¬ Runs al g.log i run x) (k) :
    rest (ruled al) win (.ask (.step i run x) k) g = rest (ruled al) win (k none) g := by
  unfold rest; rw [Prog.serve, answer_step, if_neg h]; rfl
theorem rest_runs {i run x} (h : Runs al g.log i run x) (k) : rest (ruled al) win (.ask (.step i run x) k) g =
    rest (ruled al) win (k (some ((step x (g.state i)).1, []))) (next g i run x) := by
  unfold rest; rw [Prog.serve, answer_step, if_pos h]
  refine (val_draw _ _).trans ?_
  rw [tsum_eq_single () (fun _ h => (h rfl).elim)]
  exact (congrArg (· * _) (PMF.pure_apply_self ())).trans (one_mul _)
/-- The state at the start, and what the adversary sees of it. -/
def start (step) (C : Finset Bool) (b : Bool → Bool) : Config (scheme step) :=
  ⟨⟨(), C.toList.map .corrupt⟩, fun i => (b i, false), ()⟩
def seen (C : Finset Bool) (b : Bool → Bool) : Unit × (Bool → Option (Bool × Bool)) :=
  ((), fun i => if i ∈ C then some (b i, false) else none)
theorem adv_eq (M : Model (scheme step)) (C) (A : Adversary (scheme step) α) :
    M.adv .closed C win A = (4⁻¹ * ∑ b, rest M win (A (seen C b)) (start step C b)).toReal := by
  rw [Model.adv, pr_val]
  refine congrArg _ ((val_draw _ _).trans ?_)
  rw [tsum_fintype, mul_sum]
  refine sum_congr rfl fun b _ => congrArg₂ _ (by simp [PMF.uniformOfFintype_apply]) ?_
  refine congrArg (fun y => rest M win (A ((), y)) (start step C b)) (funext fun i => ?_)
  by_cases h : i ∈ C <;> simp [h]
/-- A pair of bits as a function. -/
def bits (x y : Bool) (i : Bool) : Bool := if i then y else x
theorem sum_bits (f : (Bool → Bool) → ℝ≥0∞) : ∑ b, f b = ∑ x, ∑ y, f (bits x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _ _ fun b => congrArg f (funext fun i => by cases i <;> rfl))
/-- A bound on a sum over several states that the adversary cannot tell apart. -/
theorem sum_le {ι : Type} [Fintype ι] (Inv : (ι → Config (scheme step)) → Prop) (c : ℝ≥0∞)
    (log : ∀ g, Inv g → ∃ w, ∀ j, (g j).log = w)
    (ends : ∀ g a, Inv g → ∑ j, val (win a (g j)) ≤ c)
    (moves : ∀ g i run x, Inv g → (∀ j, Runs al (g j).log i run x) →
      ((∃ o, ∀ j, (step x ((g j).state i)).1 = o) ∧ Inv fun j => next (g j) i run x) ∨
      ∀ k : Option Bool → Prog (Move (scheme step)) Move.Reply α,
        ∑ j, rest (ruled al) win (k (step x ((g j).state i)).1) (next (g j) i run x) ≤ c)
    (p : Prog (Move (scheme step)) Move.Reply α) (g) (h : Inv g) : ∑ j, rest (ruled al) win p (g j) ≤ c := by
  induction p generalizing g with
  | ret a => exact ends g a h
  | draw q k ih =>
    simp only [rest_draw]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    calc _ ≤ ∑' b, q b * c := ENNReal.tsum_le_tsum fun b => by rw [← mul_sum]; exact mul_le_mul_right (ih b g h) _
      _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    rcases x with z | ⟨i, run, x⟩ | i | ⟨_, z⟩
    · exact z.elim
    · obtain ⟨w, e⟩ := log g h
      by_cases r : Runs al w i run x
      · have r' (j) : Runs al (g j).log i run x := (e j).symm ▸ r
        simp only [rest_runs (r' _)]
        rcases moves g i run x h r' with ⟨⟨o, eo⟩, h'⟩ | all
        · simp only [eo]; exact ih _ _ h'
        · exact all fun o => k (some (o, []))
      · have r' (j) : ¬ Runs al (g j).log i run x := (e j).symm ▸ r
        simp only [rest_barred (r' _)]; exact ih _ g h
    · simp only [rest_corrupt]; exact ih _ g h
    · exact z.elim

/-! ## Logs -/
variable {w : Log (scheme step)}
theorem honest_iff (h c) : (ruled al).Honest w h c ↔ ¬ w.Corrupt c :=
  ⟨fun u v => u.2 ⟨c, rfl, v, fun a => a.1⟩, fun u => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => u ((show _ = c from e) ▸ v)⟩⟩
/-- Each machine is corrupt or was told to leave. -/
def Lost (w : Log (scheme step)) : Prop := ∀ i, w.Corrupt i ∨ ∃ run, w.Started i run leave
theorem Lost.add (h : Lost w) (e) : Lost (w.add e) := fun i => (h i).imp (List.mem_cons_of_mem _)
  fun ⟨run, o, n, m⟩ => ⟨run, o, n, List.mem_cons_of_mem _ m⟩
theorem Lost.not_protects (h : Lost w) (strict) (one : ∃ i run, w.Started i run leave) : ¬ (ruled al).Protects w strict home := by
  rintro ⟨-, all⟩
  refine Nat.not_lt_zero _ (all ⟨(), 0, ∅, 0⟩ (.next .first ⟨(), ?_⟩)).1
  dsimp only
  split_ifs
  · refine le_trans (by simp [home]) (card_le_card (s := univ) fun j _ => mem_filter.2 ⟨mem_univ _, ?_⟩)
    exact (h j).symm.imp (fun u => ⟨j, rfl, u⟩) fun u v => (honest_iff ..).1 v u
  · obtain ⟨i, u⟩ := one; exact ⟨i, mem_univ _, i, rfl, u⟩
theorem Lost.not_strict (h : Lost w) : ¬ (ruled al).Protects w true home := fun p => by
  by_cases one : ∃ i run, w.Started i run leave
  · exact h.not_protects true one p
  · have := (p.2 _ .first).1
    rw [filter_true_of_mem (p := fun c => ¬ (ruled al).Honest w home c)
      fun j _ v => (honest_iff ..).1 v ((h j).resolve_right fun u => one ⟨j, u⟩)] at this
    simp [home] at this
theorem few {i : Bool} {P : Bool → Prop} (hi : ¬ w.Corrupt i) (hP : ¬ P i) :
    #{c ∈ home.com.parties | P c ∨ ¬ (ruled al).Honest w home c} ≤ 1 := by
  refine le_trans (card_le_card (t := {!i}) fun j hj => ?_) (by simp)
  have : j ≠ i := by
    rintro rfl
    exact (mem_filter.1 hj).2.elim hP fun v => v ((honest_iff ..).2 hi)
  cases i <;> cases j <;> simp_all
theorem not_enough {i : Bool} {P : Bool → Prop} (hi : ¬ w.Corrupt i) (hP : ¬ P i) : ¬ (ruled al).Enough w home P :=
  fun h => absurd (le_trans h (few hi hP)) (by simp [home])
/-- One honest machine that began no resharing keeps the key at home above level 0. -/
theorem protects {i : Bool} {strict : Bool} (hi : ¬ w.Corrupt i) (calm : ∀ j, strict → j = i → ∀ run h new aux, ¬ w.Started j run (.reshare h new aux))
    (calm' : ∀ j, ¬ strict → ∀ run h new aux, ¬ w.Started j run (.reshare h new aux)) :
    (ruled al).Protects w strict home := by
  have stay (h) (r : (ruled al).Reach w strict home h) : h = home := by
    induction r with
    | first => rfl
    | next _ a ih =>
      subst ih
      obtain ⟨aux, a⟩ := a
      dsimp only at a
      split_ifs at a with s
      · exact (not_enough hi (fun ⟨j, e, run, u⟩ => calm j s e _ _ _ _ u) a).elim
      · obtain ⟨_, -, j, -, run, u⟩ := a; exact (calm' j s _ _ _ _ u).elim
  refine ⟨.inl rfl, fun h r => ?_⟩
  rw [stay h r]
  have := few (al := al) (P := fun _ => False) hi id
  simp only [false_or] at this
  exact ⟨Nat.lt_succ_of_le this, this⟩
theorem val_named (a) : val (named (ruled al) a g) =
    if (ruled al).Protects g.log true home ∧ ∀ i, a i = (g.state i).1 then 1 else 0 :=
  (val_ret _).trans (by congr)
theorem rest_lost (h : Lost g.log) (p) : rest (ruled al) (named (ruled al)) p g = 0 := by
  have := sum_le (al := al) (win := named (ruled al)) (ι := Unit) (fun g => Lost (g ()).log) 0 (fun g _ => ⟨(g ()).log, fun _ => rfl⟩)
    (fun g a h => by simp [val_named, h.not_strict]) (fun g i run x h _ => .inl ⟨⟨(step x ((g ()).state i)).1, fun _ => rfl⟩, h.add _⟩) p (fun _ => g) h
  simpa using this
theorem start_corrupt (C b i) : (start step C b).log.Corrupt i ↔ i ∈ C := by simp [start, Log.Corrupt]
theorem start_started (C b i run t) : ¬ (start step C b).log.Started i run t := by simp [start, Log.Started]
/-- A gap between the stricter chance and all chances in the game as it stands shows that the condition fails. -/
theorem fails {M : Model (scheme step)} {C a b} (gap : b < a) (won : ∃ A, M.adv .closed C ((named M).heeded none) A = a)
    (bound : ∀ A, M.adv .closed C (named M) A ≤ b) : Fails M C a b :=
  ⟨fun told h => let ⟨A, e⟩ := won
    (gap.trans_eq e.symm).not_ge ((exact _ _ _ _ _ M ⟨none, told⟩ C h _ _ A).trans_le (bound _)), won, bound⟩
end Common.Threshold.Refused.Witness
