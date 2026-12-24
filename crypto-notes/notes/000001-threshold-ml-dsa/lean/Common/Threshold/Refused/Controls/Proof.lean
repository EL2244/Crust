import Common.Threshold.Refused.Controls.Spec
import Common.Threshold.Refused.Witness.Swap
/-! # The controls for the other parts of the two conditions -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function
open scoped ENNReal

/-! ## General facts on toys -/
section
variable {S : Scheme toy Empty fun _ => Unit} {M : Model S} {w : Log S}
theorem val_zero {p : Prog Empty (fun _ => Unit) Prop} (h : Leaves (¬ ·) p) : val p = 0 :=
  ((ENNReal.toReal_eq_zero_iff _).1 ((pr_val p).symm.trans (Threshold.Witness.Idle.pr_zero _ p h))).resolve_right (PMF.apply_ne_top _ _)
theorem grows (M : Model S) (e : Event S) (x) (g : Config S) (h : e ∈ g.log.events) : Leaves (e ∈ ·.2.log.events) (M.answer x g) := by
  cases x with
  | oracle z => exact z.elim
  | step i run x =>
    rw [Proof.answer_step]; split_ifs
    · exact Hop.leaves_bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ =>
        Hop.leaves_bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => List.mem_cons_of_mem _ h
    · exact h
  | corrupt i => rw [Model.answer]; split_ifs; exacts [List.mem_cons_of_mem _ h, h]
  | ideal c x =>
    rw [Model.answer]; split_ifs
    · exact Hop.leaves_bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => h
    · exact h
/-- Each machine is corrupt or was told to leave, in terms of events. -/
def Gone (w : Log S) : Prop := ∀ i, ∃ e ∈ w.events, e = .corrupt i ∨ ∃ run o n, e = .step i run (.inl leave) o n
theorem Gone.stays (M : Model S) {α} (p : Prog (Move S) Move.Reply α) {g : Config S} (h : Gone g.log) :
    Leaves (fun r => Gone r.2.log) (p.serve M.answer g) := by
  refine Threshold.Witness.leaves_serve _ (fun g => Gone g.log) (fun x g h => ?_) p g h
  obtain ⟨a, ma, ea⟩ := h false
  obtain ⟨b, mb, eb⟩ := h true
  exact ((grows M a x g ma).and (grows M b x g mb)).mono fun r u i => by cases i; exacts [⟨a, u.1, ea⟩, ⟨b, u.2, eb⟩]
theorem Gone.not_protects (card : ∀ i, S.card w.pub i = i) (still : ¬ M.mobile) (tol : ∀ c B, M.tolerates c B → #B < c.T) (h : Gone w) :
    ¬ M.Protects w true home := fun p => by
  refine Nat.not_lt_zero _ (tol _ _ (p.2 ⟨(), 0, ∅, 0⟩ (.next .first ⟨(), ?_⟩)))
  refine le_trans (by simp [home]) (card_le_card (s := univ) fun j _ => mem_filter.2 ⟨mem_univ _, ?_⟩)
  obtain ⟨e, m, rfl | ⟨run, o, n, rfl⟩⟩ := h j
  · exact .inr fun v => v.2 ⟨j, card j, m, fun a => still a.1⟩
  · exact .inl ⟨j, card j, run, o, n, m⟩
/-- With no command to reshare in the log and machine true honest, the key is protected. -/
theorem protects_quiet (card : ∀ i, S.card w.pub i = i) (born : w.Born home) (tol : ∀ c B, M.tolerates c B ↔ #B < c.T ∧ #B ≤ c.T - 1)
    (hi : ¬ w.Corrupt true) (quiet : ∀ i run h new aux, ¬ w.Started i run (.reshare h new aux)) : M.Protects w true home := by
  have few : #{c ∈ home.com.parties | ¬ M.Honest w home c} ≤ 1 := by
    refine le_trans (card_le_card (t := {false}) fun j hj => ?_) (by simp)
    cases j
    · exact mem_singleton_self _
    · exact ((mem_filter.1 hj).2 ⟨⟨true, card _, trivial⟩, fun ⟨i, e, u, _⟩ => hi (((card i).symm.trans e) ▸ u)⟩).elim
  have fit : M.Fit w home := (tol _ _).2 ⟨Nat.lt_succ_of_le few, few⟩
  refine ⟨born, fun h r => ?_⟩
  induction r with
  | first => exact fit
  | next _ a ih =>
    obtain ⟨aux, a⟩ := a
    exact absurd (le_trans a (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.resolve_left
      fun ⟨_, _, _, s⟩ => quiet _ _ _ _ _ s⟩)) ((tol _ _).1 ih).1.not_ge
end

/-! ## The rule on corruptions -/
theorem late_step (g : Config (scheme deaf)) (i run x) (k : _ → Prog (Move (scheme deaf)) Move.Reply (Bool → Bool)) (win) :
    rest late win (.ask (.step i run x) k) g = if Runs (fun _ _ _ _ => True) g.log i run x then
      rest late win (k (some (none, []))) (next g i run x) else rest late win (k none) g := by
  unfold rest
  rw [Prog.serve, show late.answer (.step i run x) g = (ruled fun _ _ _ _ => True).answer (.step i run x) g from rfl, answer_step]
  split_ifs
  · refine (val_draw _ _).trans ?_
    rw [tsum_eq_single () (fun _ h => (h rfl).elim)]
    exact (congrArg (· * _) (PMF.pure_apply_self ())).trans (one_mul _)
  · rfl
theorem late_corrupt (g : Config (scheme deaf)) (i) (k : _ → Prog (Move (scheme deaf)) Move.Reply (Bool → Bool)) (win) :
    rest late win (.ask (.corrupt i) k) g = if (∀ j, ∃ run, g.log.Started j run leave) ∧ ¬ g.log.Corrupt i then
      rest late win (k (some (g.state i))) { g with log := g.log.add (.corrupt i) } else rest late win (k none) g := by
  unfold rest
  rw [Prog.serve, Model.answer]
  by_cases c : (∀ j, ∃ run, g.log.Started j run leave) ∧ ¬ g.log.Corrupt i
  · rw [if_pos c, if_pos (show late.corruptible g.log i ∧ ¬ g.log.Corrupt i from c)]; rfl
  · rw [if_neg c, if_neg (show ¬ (late.corruptible g.log i ∧ ¬ g.log.Corrupt i) from c)]; rfl
theorem late_gone {g : Config (scheme deaf)} (h : Gone g.log) (p) : rest late (named late) p g = 0 :=
  val_zero (Hop.leaves_bind (h.stays late p) fun _ u v => u.not_protects (M := late) (fun _ => rfl) id (fun _ _ t => t.1) v.1)
theorem late_le (p : Prog (Move (scheme deaf)) Move.Reply (Bool → Bool)) (w : Log (scheme deaf)) :
    ∑ b : Bool → Bool, rest late (named late) p ⟨w, fun i => (b i, false), ()⟩ ≤ 1 := by
  induction p generalizing w with
  | ret a =>
    refine le_trans (sum_le_sum (g := fun b => if a = b then 1 else 0) fun b _ => ?_) (by simp)
    refine (val_ret _).trans_le ?_
    split_ifs with u v
    · rfl
    · exact (v (funext u.2)).elim
    · exact zero_le
    · rfl
  | draw q k ih =>
    simp only [rest_draw]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    calc _ ≤ ∑' b, q b * 1 := ENNReal.tsum_le_tsum fun b => by rw [← mul_sum]; exact mul_le_mul_right (ih b w) _
      _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    rcases x with z | ⟨i, run, x⟩ | i | ⟨_, z⟩
    · exact z.elim
    · simp only [late_step]
      split_ifs
      · simpa only [next, deaf, update_eq_self] using ih _ (w.add (.step i run x none []))
      · exact ih _ w
    · simp only [late_corrupt]
      split_ifs with c
      · refine (sum_eq_zero fun b _ => late_gone (fun j => ?_) _).trans_le zero_le
        obtain ⟨run, o, n, m⟩ := c.1 j
        exact ⟨_, List.mem_cons_of_mem _ m, .inr ⟨run, o, n, rfl⟩⟩
      · exact ih _ w
    · exact z.elim
theorem late_bound (A) : late.adv .closed ∅ (named late) A ≤ 1 / 4 := by
  rw [adv_eq]
  have e (b) : seen ∅ b = seen ∅ fun _ => false := congrArg (Prod.mk ()) (funext fun i => by simp)
  simp only [e]
  refine le_trans (ENNReal.toReal_mono (by simp) (mul_le_mul_right (late_le _ _) _)) (by simp)
/-- Both commands to leave, one corruption, and a guess. -/
def opener : Adversary (scheme deaf) (Bool → Bool) := fun _ => do
  let _ ← send false (.inl leave); let _ ← send true (.inl leave)
  let y ← call (R := Move.Reply) (Move.corrupt (S := scheme deaf) false)
  pure (bits ((y.map (·.1)).getD false) false)
theorem opener_wins (f : Log (scheme deaf) → Log (scheme deaf))
    (ok : late.Protects (f ⟨(), [.corrupt false, .step true 0 (.inl leave) none [], .step false 0 (.inl leave) none []]⟩) true home) :
    late.adv .closed ∅ (fun a g => named late a { g with log := f g.log }) opener = 1 / 2 := by
  have one (b) : rest late (fun a g => named late a { g with log := f g.log }) (opener (seen ∅ b)) (start deaf ∅ b) =
      if b true = false then 1 else 0 := by
    refine (late_step _ false 0 (.inl leave) _ _).trans ((if_pos ⟨by simp [start_corrupt], trivial, fun _ _ => start_started _ _ _ _ _⟩).trans ?_)
    refine (late_step _ true 0 (.inl leave) _ _).trans ((if_pos ⟨by simp [next_corrupt, start_corrupt], trivial, fun _ t => by
      simp [next, start, Log.add, Log.Started]⟩).trans ?_)
    refine (late_corrupt _ false _ _).trans ((if_pos ⟨fun j => by cases j <;> simp [next, start, Log.add, Log.Started],
      by simp [next_corrupt, start_corrupt]⟩).trans ((val_ret _).trans ?_))
    simp only [next, start, Log.add, deaf, update_eq_self, toList_empty, List.map_nil]
    by_cases u : b true = false
    · rw [if_pos u]; exact if_pos ⟨ok, fun i => by cases i; exacts [rfl, u.symm]⟩
    · rw [if_neg u]; exact if_neg fun v => u (v.2 true).symm
  rw [adv_eq, sum_bits]
  simp only [one, bits]
  simp [ENNReal.toReal_mul]; norm_num
theorem late_fit (w : Log (scheme deaf)) (hi : ¬ w.Corrupt true) : late.Fit w home := by
  have few : #{c ∈ home.com.parties | ¬ late.Honest w home c} ≤ 1 := by
    refine le_trans (card_le_card (t := {false}) fun j hj => ?_) (by simp)
    cases j
    · exact mem_singleton_self _
    · exact ((mem_filter.1 hj).2 ⟨⟨true, rfl, trivial⟩, fun ⟨i, e, u, _⟩ => hi ((show i = true from e) ▸ u)⟩).elim
  exact ⟨Nat.lt_succ_of_le few, few⟩
theorem opener_heeded : late.adv .closed ∅ ((named late).heeded none) opener = 1 / 2 :=
  opener_wins (fun w => w.heeded none) (protects_quiet (fun _ => rfl) (.inl rfl) (fun _ _ => Iff.rfl)
    (by simp [Log.heeded, Log.Corrupt]) (by simp [Log.heeded, Log.Started, leave, Event.Refused]))
theorem opener_voided : late.adv .closed ∅ (named late).voided opener = 1 / 2 :=
  opener_wins Log.voided ((Proof.protects_voided_iff (M := late) fun _ _ u => u.1).2 ⟨.inl rfl, late_fit _ (by simp [Log.Corrupt])⟩)
theorem needsCorruptionRule : NeedsCorruptionRule := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fails (by norm_num) ⟨_, opener_heeded⟩ late_bound, fun met => ?_, _, opener_voided⟩
  have := (opener_voided.symm.trans (swap_exact _ _ _ _ _ late met ..)).trans_le (late_bound _)
  norm_num at this

/-! ## The rule on steps, for the swap -/
theorem needsDeafRule : NeedsDeafRule := by
  have won : gated.adv .closed {false} (named gated).voided peek = 1 := by
    refine adv_const (c := 1) fun b => ?_
    have c : ¬ (start candid {false} b).log.Corrupt true := by simp [start_corrupt]
    refine (rest_runs (al := gated.allows) (i := true) (run := 0) (x := .inl leave) ⟨c, nofun, fun _ _ => start_started _ _ _ _ _⟩ _).trans ?_
    refine (rest_runs (i := true) (run := 0) (x := .inr ()) ⟨mt next_corrupt.1 c, fun _ => ⟨_, next_started ..⟩, nofun⟩ _).trans ?_
    have hi : ¬ (next (next (start candid {false} b) true 0 (.inl leave)) true 0 (.inr ())).log.Corrupt true :=
      fun u => c (next_corrupt.1 (next_corrupt.1 u))
    have f := few (al := gated.allows) (P := fun _ => False) hi id
    simp only [false_or] at f
    refine (val_named _).trans (if_pos ⟨(((swap_plain _ _ _ (scheme candid) gated).1 _ true home).2.2 fun _ _ u => u.1).2
      ⟨.inl rfl, Nat.lt_succ_of_le f, f⟩, fun i => ?_⟩)
    show _ = ((next (next (start candid {false} b) true 0 (.inl leave)) true 0 (.inr ())).state i).1
    cases i
    · rw [next_other (i := true) (j := false) nofun, next_other (i := true) (j := false) nofun]; simp [bits, seen, start]
    · simp only [next_state]; simp [bits, start, candid]
  refine ⟨fun i run x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl, fun met => ?_, ⟨_, won⟩, needsRules.2.2⟩
  have := (won.symm.trans (swap_exact _ _ _ _ _ _ met ..)).trans_le (needsRules.2.2 _)
  norm_num at this

/-! ## The state of the resource -/
abbrev board : Model posting := .static fun c => c.T - 1
def names : Goal posting (Bool → Bool) := fun b g => pure (board.Protects g.log true home ∧ ∀ i, b i = (g.state i).1)
def onward (win : Goal posting (Bool → Bool)) (p : Prog (Move posting) Move.Reply (Bool → Bool)) (g : Config posting) : ℝ≥0∞ :=
  val ((p.serve board.answer g).bind fun r => win r.1 r.2)
theorem on_step (win) (g : Config posting) (i run x k) : onward win (.ask (.step i run x) k) g =
    if ¬ g.log.Corrupt i ∧ board.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then onward win (k (some (none, [])))
      ⟨g.log.add (.step i run x none []), g.state, if x = .inl leave then some (g.state i).1 else g.shared⟩ else onward win (k none) g := by
  unfold onward
  rw [Prog.serve, Proof.answer_step]
  by_cases c : ¬ g.log.Corrupt i ∧ board.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
  · rw [if_pos c, if_pos c]
    refine (val_draw _ _).trans ?_
    rw [tsum_eq_single () (fun _ h => (h rfl).elim)]
    refine (congrArg (· * _) (PMF.pure_apply_self ())).trans ((one_mul _).trans ?_)
    by_cases e : x = .inl leave
    · subst e
      simp only [Config.step, if_true]
      exact congrArg (fun s => val (((k (some (none, []))).serve board.answer
        ⟨g.log.add (.step i run (.inl leave) none []), s, some (g.state i).1⟩).bind fun r => win r.1 r.2)) (@update_eq_self _ _ (fun a b => propDecidable (a = b)) i g.state)
    · simp only [Config.step, if_neg e]
      exact congrArg (fun s => val (((k (some (none, []))).serve board.answer
        ⟨g.log.add (.step i run x none []), s, g.shared⟩).bind fun r => win r.1 r.2)) (@update_eq_self _ _ (fun a b => propDecidable (a = b)) i g.state)
  · rw [if_neg c, if_neg c]; rfl
theorem on_ideal (win) (g : Config posting) (c x k) : onward win (.ask (.ideal c x) k) g =
    if ∀ i ∈ c, g.log.Corrupt i then onward win (k (some g.shared)) { g with shared := x.or g.shared } else onward win (k none) g := by
  unfold onward
  rw [Prog.serve, Model.answer]
  split_ifs <;> rfl
theorem on_corrupt (win) (g : Config posting) (i k) : onward win (.ask (.corrupt i) k) g = onward win (k none) g := by
  unfold onward; rw [Prog.serve, Model.answer, if_neg fun h => h.1]; rfl
theorem on_gone {g : Config posting} (h : Gone g.log) (p) : onward names p g = 0 :=
  val_zero (Hop.leaves_bind (h.stays board p) fun _ u v => u.not_protects (M := board) (fun _ => rfl) id (fun _ _ t => t.1) v.1)
theorem on_le (x : Bool) (p : Prog (Move posting) Move.Reply (Bool → Bool)) (w : Log posting) (z) (bad : w.Corrupt false) :
    ∑ y, onward names p ⟨w, fun i => (bits x y i, false), z⟩ ≤ 1 := by
  induction p generalizing w z with
  | ret a =>
    refine le_trans (sum_le_sum (g := fun y => if a true = y then 1 else 0) fun y _ => ?_) (by simp)
    refine (val_ret _).trans_le ?_
    split_ifs with u v
    · rfl
    · exact (v (u.2 true)).elim
    · exact zero_le
    · rfl
  | draw q k ih =>
    have d (g) : onward names (.draw q k) g = ∑' b, q b * onward names (k b) g := val_draw ..
    simp only [d]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    calc _ ≤ ∑' b, q b * 1 := ENNReal.tsum_le_tsum fun b => by rw [← mul_sum]; exact mul_le_mul_right (ih b w z bad) _
      _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask m k ih =>
    rcases m with o | ⟨i, run, t⟩ | i | ⟨c, t⟩
    · exact o.elim
    · simp only [on_step]
      split_ifs with c e
      · subst e
        obtain rfl : i = true := by cases i; exacts [(c.1 bad).elim, rfl]
        refine (sum_eq_zero fun y _ => on_gone (fun j => ?_) _).trans_le zero_le
        cases j
        exacts [⟨_, List.mem_cons_of_mem _ bad, .inl rfl⟩, ⟨_, List.mem_cons_self, .inr ⟨_, _, _, rfl⟩⟩]
      · exact ih _ _ _ (List.mem_cons_of_mem _ bad)
      · exact ih _ _ _ bad
    · simp only [on_corrupt]; exact ih _ _ _ bad
    · simp only [on_ideal]
      split_ifs
      exacts [ih _ _ _ bad, ih _ _ _ bad]
theorem board_adv (win) (A : Adversary posting (Bool → Bool)) : board.adv .closed {false} win A =
    (4⁻¹ * ∑ b, onward win (A (seen {false} b)) ⟨⟨(), [.corrupt false]⟩, fun i => (b i, false), none⟩).toReal := by
  rw [Model.adv, pr_val]
  refine congrArg _ ((val_draw _ _).trans ?_)
  rw [tsum_fintype, mul_sum]
  refine sum_congr rfl fun b _ => congrArg₂ _ (by simp [PMF.uniformOfFintype_apply]) ?_
  show onward win (A ((), _)) ⟨⟨(), List.map _ (toList {false})⟩, _, _⟩ = _
  rw [toList_singleton]
  exact congrArg (fun y => onward win (A ((), y)) _) (funext fun i => by by_cases h : i ∈ ({false} : Finset Bool) <;> simp [h])
theorem board_bound (A) : board.adv .closed {false} names A ≤ 1 / 2 := by
  rw [board_adv, sum_bits]
  refine half (le_trans (sum_le_sum (g := fun _ => 1) fun x _ => ?_) (by simp))
  have e (y) : seen {false} (bits x y) = seen {false} (bits x false) :=
    congrArg (Prod.mk ()) (funext fun i => by cases i <;> simp [bits])
  simp only [e]
  exact on_le x _ _ _ List.mem_cons_self
/-- The command to leave, then a look at the board. -/
def reader : Adversary posting (Bool → Bool) := fun v => do
  let _ ← call (R := Move.Reply) (Move.step (S := posting) true 0 (.inl leave))
  let y ← call (R := Move.Reply) (Move.ideal (S := posting) none none)
  pure (bits (((v.2 false).map (·.1)).getD false) ((y.bind id).getD false))
theorem needsSharedKept : NeedsSharedKept := by
  have won : board.adv .closed {false} (names.heeded none) reader = 1 := by
    have one (b) : onward (names.heeded none) (reader (seen {false} b)) ⟨⟨(), [.corrupt false]⟩, fun i => (b i, false), none⟩ = 1 := by
      refine (on_step _ _ true 0 (.inl leave) _).trans ((if_pos ⟨by simp [Log.Corrupt], trivial, by simp [Log.Started]⟩).trans ?_)
      refine (on_ideal _ _ none none _).trans ((if_pos nofun).trans ((val_ret _).trans (if_pos ⟨protects_quiet (fun _ => rfl) (.inl rfl)
        (fun _ _ => Iff.rfl) (by simp [Log.heeded, Log.Corrupt, Log.add]) (by simp [Log.heeded, Log.Started, Log.add, leave, Event.Refused]),
        fun i => by cases i <;> simp [bits, seen]⟩)))
    rw [board_adv]
    simp [one, ENNReal.inv_mul_cancel]
  refine ⟨fun told h => ?_, ⟨_, won⟩, board_bound⟩
  have := (won.symm.trans (exact _ _ _ _ _ board ⟨none, told⟩ {false} h _ _ _)).trans_le (board_bound _)
  norm_num at this
end Common.Threshold.Refused.Witness
