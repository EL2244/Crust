import GyreHelped.Links.Proof.Places.Long
import GyreHelped.Engine.Proof.Carry.Counts
/-! # Calls at streams follow the processes that have started -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

section Costs
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool} {K n : ℕ}
/-- From a potential `n` to the potential `φ` of its result, the program makes at most `K` marked calls for each unit that it drops. -/
def Costs (o : Q → Bool) (K : ℕ) (c : Prog Q R α) (φ : α → ℕ) (n : ℕ) : Prop :=
  ∀ e, Budget o c (K * n + e) fun a k => K * φ a + e ≤ k
theorem budget_left {c : Prog Q R α} {a m : ℕ} (h : c.Calls o a) (hm : a ≤ m) : Budget o c m fun _ k => m - a ≤ k := by
  induction c generalizing a m with
  | ret x => exact Nat.sub_le _ _
  | draw l k ih => exact fun b => ih b (h b) hm
  | ask x k ih =>
    have := h.1
    exact ⟨this.trans hm, fun r => (ih r (h.2 r) (by omega)).mono fun _ _ v => by omega⟩
namespace Costs
variable {φ : α → ℕ} {ψ : β → ℕ}
theorem pure {a : α} (h : φ a ≤ n) : Costs o K (Pure.pure a : Prog Q R α) φ n := fun _ =>
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
theorem bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Costs o K c φ n) (hf : ∀ a, Costs o K (f a) ψ (φ a)) :
    Costs o K (c >>= f) ψ n := fun e => (h e).bind fun a k hk => by
  obtain ⟨e', rfl⟩ : ∃ e', k = K * φ a + e' := ⟨k - K * φ a, by omega⟩
  exact (hf a e').mono fun _ _ v => by omega
theorem quiet {c : Prog Q R α} (h : c.Calls o 0) : Costs o K c (fun _ => n) n := fun e =>
  (budget_left h (Nat.zero_le _)).mono fun _ _ v => by omega
theorem one {c : Prog Q R α} (h : c.Calls o K) : Costs o K c (fun _ => n) (n + 1) := fun e =>
  (budget_left h (by rw [Nat.mul_succ]; omega)).mono fun _ k v => by
    show K * n + e ≤ k
    rw [Nat.mul_succ] at v; omega
theorem before {c : Prog Q R α} {f : α → Prog Q R β} (h : c.Calls o 0) (hf : ∀ a, Costs o K (f a) ψ n) :
    Costs o K (c >>= f) ψ n := (quiet h).bind hf
theorem map {c : Prog Q R α} {f : α → β} (h : Costs o K c (fun a => ψ (f a)) n) : Costs o K (f <$> c) ψ n := fun e => Budget.map (h e)
theorem mapQuiet {c : Prog Q R α} {f : α → β} (h : c.Calls o 0) (hf : ∀ a, ψ (f a) ≤ n) : Costs o K (f <$> c) ψ n :=
  before h fun a => pure (hf a)
theorem ite {c : Prop} [Decidable c] {x y : Prog Q R α} (h : c → Costs o K x φ n) (h' : Costs o K y φ n) :
    Costs o K (if c then x else y) φ n := by split; exacts [h ‹_›, h']
theorem shift {c : Prog Q R α} {φ' : α → ℕ} {n' : ℕ} (h : Costs o K c φ n) (hn : n ≤ n') (hφ : ∀ a, φ' a + n ≤ φ a + n') :
    Costs o K c φ' n' := fun e => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := h (K * d + e)
  rw [← Nat.add_assoc, ← Nat.mul_add] at this
  refine this.mono fun a k v => ?_
  have := Nat.mul_le_mul_left K (show φ' a ≤ φ a + d by have := hφ a; omega)
  rw [Nat.mul_add] at this
  omega
theorem up {Z : Type} {V : Z → Type} {c : Prog Q R α} (h : Costs o K c φ n) :
    Costs (Sum.elim o fun _ => false) K (c.via fun x => call (R := Two R V) (.inl x)) φ n := fun e => by
  have h' := h e
  clear h
  revert h'
  generalize K * n + e = m
  intro h
  induction c generalizing m with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b _ (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem serve {X σ : Type} {Y : X → Type} {h : (x : X) → σ → Prog Q R (Y x × σ)} {Φ : σ → ℕ} {o₁ o₂ : X → Bool} {k₁ k₂ : ℕ}
    (hh : ∀ x s, Costs o K (h x s) (fun r => Φ r.2) (Φ s + (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat))) {A : Prog X Y α} {a b : ℕ}
    (h₁ : A.Calls o₁ a) (h₂ : A.Calls o₂ b) (s : σ) : Costs o K (A.serve h s) (fun _ => 0) (Φ s + (k₁ * a + k₂ * b)) := by
  induction A generalizing s a b with
  | ret x => exact pure (Nat.zero_le _)
  | draw l k ih => exact fun e x => ih x (h₁ x) (h₂ x) s e
  | ask x k ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    refine Costs.bind (φ := fun r => Φ r.2 + (k₁ * a + k₂ * b)) ((hh x s).shift (by nlinarith) fun r => by nlinarith) fun r => ?_
    exact ih r.1 (by simpa using h₁.2 r.1) (by simpa using h₂.2 r.1) r.2
theorem calls {c : Prog Q R α} (h : Costs o K c φ n) : c.Calls o (K * n) := (h 0).calls
end Costs
attribute [irreducible] Costs
theorem sum_set {γ : Type} (f : γ → ℕ) {l : List γ} {i : ℕ} {x : γ} (h : l[i]? = some x) (y : γ) :
    ((l.set i y).map f).sum + f x = (l.map f).sum + f y := by
  induction l generalizing i with
  | nil => cases h
  | cons z l ih =>
    cases i with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ i => have := ih h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
theorem le_sum {γ : Type} (f : γ → ℕ) {l : List γ} {i : ℕ} {x : γ} (h : l[i]? = some x) : f x ≤ (l.map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_of_getElem? h))
end Costs

/-- The dealings and takes that a process may still read streams for, and a weight of its party and run. -/
def val (w : Role p → Run p → ℕ) {k : ℕ} (x : Proc p L k) : ℕ :=
  (8 - x.core.dealNamed.length) + (8 - x.core.takeNamed.length) + w x.core.party x.core.run
/-- One while the party has stored no key of the run. -/
def waits (s : State p L) (a : Role p) (r : Run p) : ℕ := if ∀ y ∈ s.accepted, ¬ (.inr y.1 = a ∧ y.2.1 = r) then 1 else 0
/-- The potential of a state. -/
def left (s : State p L) : ℕ := (s.batches.map (val fun _ _ => 0)).sum + (s.keys.map (val (waits s))).sum

variable (sees : Role p → Prop) (w : Role p → Run p → ℕ)
theorem cStreams (r rid k a out) (n : ℕ) :
    Costs longCall (p.M + p.N) (streams sees r rid k a out : Code p L κ _) (fun _ => 8 - (k + 1) + n) (8 - k + n) := by
  by_cases h : k < 8
  · exact (Costs.one (n := 8 - (k + 1) + n) (lStreams sees r rid k a out)).shift (by omega) fun _ => by omega
  · rw [streams, dif_neg h]
    exact .pure (by omega)
theorem cPrepare {k : ℕ} (x : Proc p L k) (d) : Costs longCall (p.M + p.N) (prepare sees x d : Code p L κ _) (val w) (val w x) := by
  unfold prepare
  dsimp only
  split
  · refine ((cStreams sees _ _ _ _ _ (8 - x.core.takeNamed.length + w x.core.party x.core.run)).shift (n' := val w x)
      (φ' := fun _ => 8 - (x.core.dealNamed.length + 1) + (8 - x.core.takeNamed.length + w x.core.party x.core.run))
      (by unfold val; omega) fun _ => by unfold val; omega).bind fun _ => ?_
    repeat' first
      | exact Costs.pure (by simp only [val, List.length_append, List.length_singleton]; omega)
      | refine Costs.ite (fun _ => ?_) ?_ | refine Costs.before (lUse _ _ _ _ _ rfl) fun _ => ?_
  · refine ((cStreams sees _ _ _ _ _ (8 - x.core.dealNamed.length + w x.core.party x.core.run)).shift (n' := val w x)
      (φ' := fun _ => 8 - (x.core.takeNamed.length + 1) + (8 - x.core.dealNamed.length + w x.core.party x.core.run))
      (by unfold val; omega) fun _ => by unfold val; omega).bind fun _ => ?_
    exact Costs.pure (by simp only [val, List.length_append, List.length_singleton]; omega)
theorem cStep {k : ℕ} {α : Type} (n j node echo sent last) (c : Plan k Fq α) (st : Step p) (x : Proc p L k) :
    Costs longCall (p.M + p.N) (stepProc (κ := κ) sees n j node echo sent last c st x) (fun y => val w y.2) (val w x) := by
  have tg (r z) : (eachOf fun b : Role p => if b.isLeft ∧ b ≠ .inl j then tag r (.inl j) b z else pure 0 : Code p L κ _).Calls longCall 0 :=
    calls_eachOf fun _ => .ite (lTag ..) trivial
  unfold stepProc
  dsimp only
  refine .ite (fun _ => .pure le_rfl) ?_
  split
  all_goals
    try refine (cPrepare sees w _ _).bind fun _ => ?_
    repeat' first
      | exact Costs.pure le_rfl | exact Costs.mapQuiet (lSignal _) fun _ => le_rfl | refine Costs.ite (fun _ => ?_) ?_
      | refine Costs.bind (φ := val (k := k) w) ?_ fun _ => ?_
      | refine Costs.before (lSignal _) fun _ => ?_ | refine Costs.before (lHash _) fun _ => ?_
      | refine Costs.before (lAsk _) fun _ => ?_ | refine Costs.before (lTested _ _ _ _) fun _ => ?_
      | refine Costs.before (tg _ _) fun _ => ?_
variable (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
theorem cProc (n : PId) (st : Step p) (s : State p L) :
    Costs longCall (p.M + p.N) (procStep (κ := κ) sees E sl n st s) (fun y => left y.2) (left s) := by
  have kb {i x} (h : s.batches[i]? = some x) : val (fun _ _ => 0) x ≤ left s := (le_sum _ h).trans (Nat.le_add_right _ _)
  have kk {i x} (h : s.keys[i]? = some x) : val (waits s) x ≤ left s := (le_sum _ h).trans (Nat.le_add_left _ _)
  have sk {i x} (h : s.keys[i]? = some x) (s' : State p L) (e₁ : s'.batches = s.batches) (e₂ : s'.keys = s.keys)
      (e₃ : s'.accepted = s.accepted) (y) :
      left { s' with keys := s'.keys.set i y } + val (waits s) x ≤ val (waits s) y + left s := by
    have := sum_set (val (waits s)) h y
    have e : waits { s' with keys := s'.keys.set i y } = waits s := by funext a r; simp only [waits, e₃]
    unfold left
    rw [e]
    simp only [e₁, e₂]
    omega
  unfold procStep
  split
  · split
    · rename_i x hx
      split
      · refine .map ((cStep sees (fun _ _ => 0) ..).shift (kb hx) fun y => ?_)
        have := sum_set (val fun _ _ => 0) hx y.2
        show (List.map _ (s.batches.set _ y.2)).sum + (List.map (val (waits s)) s.keys).sum + _ ≤ _
        unfold left
        omega
      · exact .pure le_rfl
    · exact .pure le_rfl
  · split
    · rename_i x hx
      split
      · dsimp only
        split
        · refine .ite (fun _ => .pure le_rfl) (.before (lHash _) fun kid => .before (lSignal _) fun _ => ?_)
          refine Costs.bind (φ := fun y => left { s with keys := s.keys.set _ y.2 })
            ((cStep sees (waits s) ..).shift (kk hx :) fun y => (sk hx s rfl rfl rfl y.2 :)) fun y => ?_
          refine .before (calls_eachOf fun b => ?_) fun _ => .pure le_rfl
          cases b with
          | inl _ => trivial
          | inr _ => exact .ite trivial (lTag ..)
        · refine .map ((cStep sees (waits s) ..).shift (kk hx) fun y => sk hx _ ?_ ?_ ?_ y.2) <;>
            (split <;> first | rfl | (split <;> rfl))
      · split
        · refine .ite (fun _ => ?_) (.pure le_rfl)
          refine Costs.bind (φ := fun y => left { s with keys := s.keys.set _ y })
            ((cPrepare sees (waits s) ..).shift (kk hx) fun y => sk hx s rfl rfl rfl y) fun y => ?_
          exact .before (lSignal _) fun _ => .pure le_rfl
        · exact .pure le_rfl
    · exact .pure le_rfl
theorem left_stored (s : State p L) {i r} (v) (h₁ : ∃ x, s.keyProc (.inr i) r = some x)
    (h₂ : (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone) : left { s with accepted := s.accepted ++ [(i, r, v)] } + 1 ≤ left s := by
  obtain ⟨x, hx⟩ := h₁
  have hm := List.mem_of_find?_eq_some hx
  have hp := List.find?_some hx
  simp only [decide_eq_true_eq] at hp
  have le (y : Proc p L 1) : val (waits { s with accepted := s.accepted ++ [(i, r, v)] }) y ≤ val (waits s) y := by
    refine Nat.add_le_add_left ?_ _
    unfold waits
    split_ifs with a b
    exacts [le_rfl, absurd (fun z hz => a z (List.mem_append_left _ hz)) b, Nat.zero_le _, le_rfl]
  have lt : val (waits { s with accepted := s.accepted ++ [(i, r, v)] }) x < val (waits s) x := by
    refine Nat.add_lt_add_left ?_ _
    unfold waits
    rw [if_neg fun a => a _ (List.mem_append_right _ (List.mem_singleton_self _)) ⟨hp.1.symm, hp.2.symm⟩, if_pos]
    · exact one_pos
    · intro y hy e
      rw [hp.1, hp.2] at e
      have := List.find?_eq_none.1 (Option.isNone_iff_eq_none.1 h₂) y hy
      simp only [decide_eq_true_eq] at this
      exact this ⟨Sum.inr.inj e.1, e.2⟩
  exact Nat.add_lt_add_left (List.sum_lt_sum _ _ (fun y _ => le y) ⟨x, hm, lt⟩) _
def isStart (mv : Move p L κ) : Bool := mv matches .start ..
def isThird (mv : Move p L κ) : Bool := mv matches .third ..
/-- A start adds 16 to the potential and a step 3 adds 17, and each unit pays for `M + N` calls at streams. -/
theorem cAnswer (mv : Move p L κ) (hm : whole mv = false) (s : State p L) :
    Costs longCall (p.M + p.N) (answerWith sees cap H E sl mv s) (fun y => left y.2)
      (left s + (16 * (isStart mv).toNat + 17 * (isThird mv).toNat)) := by
  have dig (pk msg) : (digest (fun x => (pure (H x) : Code p L κ Out)) pk msg).Calls longCall 0 := by
    simpa using Prog.Calls.digest (o := longCall) (k := 0) (fun x => .pure (H x) 0) pk msg
  cases mv with
  | oracle x => exact .mapQuiet (lAsk _) fun _ => le_rfl
  | raw x => exact .mapQuiet (lLinks (.raw x) hm) fun _ => le_rfl
  | first => exact .mapQuiet (lLinks _ rfl) fun _ => le_rfl
  | second => exact .mapQuiet (lLinks _ rfl) fun _ => le_rfl
  | step n st => exact cProc sees E sl n st s
  | third x r c t =>
    refine .ite (fun _ => .before (lLinks _ rfl) fun _ => .ite (fun _ => .before (lHash _) fun _ => .before (lSignal _) fun _ =>
      .pure ?_) (.pure (Nat.le_add_right _ _))) (.pure (Nat.le_add_right _ _))
    have : waits s x r ≤ 1 := by unfold waits; split <;> omega
    show (List.map _ s.batches).sum + (List.map (val (waits s)) (s.keys ++ [_])).sum ≤ left s + (16 * 0 + 17 * 1)
    simp only [left, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, val, Engine.Proc.start, List.length_nil]
    omega
  | start j r t =>
    simp only [answerWith]
    split
    · refine .ite (fun _ => .before (lLinks _ rfl) fun _ => .before (lSignal _) fun _ => .pure ?_) (.pure (Nat.le_add_right _ _))
      show (List.map _ (s.batches ++ [_])).sum + (List.map (val (waits s)) s.keys).sum ≤ left s + (16 * 1 + 17 * 0)
      simp only [left, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, val, Engine.Proc.start, List.length_nil]
      omega
    · exact .pure (Nat.le_add_right _ _)
  | join n ns =>
    simp only [answerWith]
    split
    · rename_i x hx
      refine .ite (fun _ => .before (lHash _) fun rid => .before (lSignal _) fun _ => .pure ?_) (.pure le_rfl)
      have := sum_set (val fun _ _ => 0) hx { x with rid := some rid, dg := rid }
      exact Nat.add_le_add_right (Nat.le_of_add_le_add_right this.le) _
    · exact .pure le_rfl
  | receive i r kid pk y m τ =>
    refine .ite (fun h => .before (lTested ..) fun _ => .ite (fun _ => ?_) (.pure le_rfl)) (.pure le_rfl)
    have h₁ : ∃ x, s.keyProc (.inr i) r = some x := by
      cases e : s.keyProc (.inr i) r with
      | none => simp [e] at h
      | some x => exact ⟨x, rfl⟩
    have l (v) := left_stored s v h₁ h.2.2
    have l₀ := l (kid, 0, pk)
    refine ((Costs.one (n := left s - 1) (lStreams ..)).shift (n' := left s) (φ' := fun _ => left s - 1) (by omega)
      fun _ => by omega).bind fun _ => .before (lSignal _) fun _ => .pure (Nat.le_sub_one_of_lt (l _))
  | _ =>
    show Costs _ _ _ _ (left s)
    simp only [answerWith]
    repeat' split
    all_goals
      with_reducible_and_instances repeat' first
        | exact Costs.pure (le_of_eq (by with_unfolding_all rfl)) | refine Costs.ite (fun _ => ?_) ?_
        | exact Costs.mapQuiet (lSignal _) fun _ => le_of_eq (by with_unfolding_all rfl)
        | refine Costs.before ?_ fun _ => ?_
        | exact Prog.Calls.pure _ _ | refine Prog.Calls.ite ?_ ?_ | refine Prog.Calls.map ?_
        | refine calls_before ?_ fun _ => ?_ | exact lSignal _ | exact dig _ _
        | exact lHash _ | exact lTag _ _ _ _ | exact lAsk _ | exact lUse _ _ _ _ _ rfl | exact lLinks _ rfl
        | refine calls_each fun _ => ?_ | refine calls_mapM (fun _ => ?_) _ | refine lPad _ _ _ fun _ _ => ?_
end GyreHelped.Links.Places
