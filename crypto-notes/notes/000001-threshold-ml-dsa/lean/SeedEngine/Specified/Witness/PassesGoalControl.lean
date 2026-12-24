import SeedEngine.Specified.Witness.PassesGoal
/-! # Control: with no keys from the set-up the batch does not pass in the ideal world -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming
open SeedEngine.Setting (hiddenKeys asks engine inTurn)
open Setup.Setting (Serves Gate Look idealWith)
open Setup.Proof.Feed (Reader mem_leaves looked_same)
open Setup.Proof.Stored (empty)
open Keyed.Proof (Ends.via Ends.map Ends.seq Ends.pure Ends.bind Ends.mono)
open Proof.Join
open scoped ENNReal

section Given
variable {Q σ α β : Type} {R : Q → Type} (ok : (x : Q) → R x → Prop)

/-- The result meets `A` on each path whose answers meet `ok`. -/
def Given (A : α → Prop) : Prog Q R α → Prop
  | .ret a => A a
  | .draw _ k => ∀ b, Given A (k b)
  | .ask x k => ∀ r, ok x r → Given A (k r)

variable {ok}
theorem Given.bind {A : α → Prop} {A' : β → Prop} {q : Prog Q R α} {f : α → Prog Q R β} (h : Given ok A q)
    (k : ∀ a, A a → Given ok A' (f a)) : Given ok A' (q >>= f) := by
  induction q with
  | ret a => exact k a h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r o => ih r (h r o)

theorem Given.map {A : β → Prop} {q : Prog Q R α} {f : α → β} (h : Given ok (fun a => A (f a)) q) : Given ok A (f <$> q) :=
  h.bind fun _ => id

theorem Given.mono {A A' : α → Prop} {q : Prog Q R α} (h : Given ok A q) (k : ∀ a, A a → A' a) : Given ok A' q :=
  bind_pure q ▸ h.bind (f := pure) k

theorem Given.seq {A' : β → Prop} (q : Prog Q R α) {f : α → Prog Q R β} (k : ∀ a, Given ok A' (f a)) : Given ok A' (q >>= f) := by
  induction q with
  | ret a => exact k a
  | draw l g ih => exact fun b => ih b
  | ask x g ih => exact fun r _ => ih r

theorem Given.each {A : α → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Given ok A (f i)) : Given ok (∀ i, A <| · i) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a ha => (ih fun i => h i.succ).bind fun v hv => Fin.forall_fin_succ.2 ⟨ha, hv⟩

theorem Given.law {h : (x : Q) → σ → PMF (R x × σ)} {J : σ → Prop} {o : Q → Bool}
    (step : ∀ x s, o x = false → J s → ∀ r ∈ (h x s).support, ok x r.1 ∧ J r.2) {A : α → Prop} {q : Prog Q R α} (g : Given ok A q)
    (c : q.Calls o 0) {s} (hs : J s) : ∀ r ∈ (lawWith h q s).support, A r.1 := by
  induction q generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact g
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (g b) (c b) hs r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hx : o x = false := by have := c.1; cases e : o x <;> simp_all
    obtain ⟨a, b⟩ := step x s hx hs y hy
    exact ih y.1 (g _ a) (by simpa [hx] using c.2 y.1) b r hb
end Given

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {X : E.Profile}
  {I : Intake E} (F : P.Dg → S.short.Fn) {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} {B β : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) {C : Finset E.Sets}

/-- No party holds a salt, and no run has started. -/
def Idle (s : E.Real) : Prop := (∀ i, s.salt i = none) ∧ ∀ i n, s.runs i n = .unused

theorem asks_idle (c : E.Call) (hc : ¬ Void c) (s : E.Real) (h : Idle s) : Common.Leaves (fun r => Idle r.2) (asks X c s) := by
  cases c with
  | fix k => exact absurd (.inl ⟨_, rfl⟩) hc
  | draw i => exact absurd (.inr ⟨_, rfl⟩) hc
  | hash z => exact fun _ => h
  | start i x priv =>
    simp only [asks, engine]
    cases X.parse x with
    | none => exact h
    | some y =>
      dsimp only
      rw [if_neg fun f => Option.some_ne_none _ (f.2.1.symm.trans (h.1 i))]
      exact h
  | peek i n late =>
    simp only [asks]
    split
    exacts [Ends.seq _ fun _ => h, h]
  | store | result => exact h
  | _ => simp only [asks, engine, h.2]; exact h

/-- A read of a result gives nothing. -/
def noResult : (c : (B ⊕ P.Look) ⊕ Top S P) → Two (Two RB Look.Ans) Top.Ans c → Prop
  | .inr (.run (.result ..)), r => r = none
  | _, _ => True

theorem idle_step (rd : Reader E S.short P) (u) (c) (x : Gate E P × Below Y Z) (hc : (match c with | .inl (.inl _) => true | _ => false) = false)
    (h : x.1.runs = (fun _ => none) ∧ Idle x.2.1 ∧ x.2.2.2.2 = empty P) : ∀ r ∈ (hostL T X I opens Z rd u c x).support,
      noResult c r.1 ∧ r.2.1.runs = (fun _ => none) ∧ Idle r.2.2.1 ∧ r.2.2.2.2.2 = empty P := by
  obtain ⟨t, x⟩ := x
  intro r hr
  unfold hostL at hr
  rcases c with (c | c) | c
  · cases hc
  · rw [gate_look T t (lookedL X I opens Z rd u x), PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨trivial, (looked_same _ t c).2.trans h.1, h.2⟩
  rcases admit_or c with ⟨i, m, rfl⟩ | hc'
  · rw [gate_admit T t (lookedL X I opens Z rd u x), show x.2.2.2 = _ from h.2.2] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨trivial, h⟩
  by_cases res : ∃ i n, c = .run (.result i n)
  · obtain ⟨i, n, rfl⟩ := res
    have e : under (midL X I opens Z rd u) (gate T) (.inr (.run (.result i n))) (t, x) = .pure ((x.1.runs i n).result, t, x) :=
      (pass t _).trans ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..))
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 (e ▸ hr)
    exact ⟨congrArg Setting.Run.result (h.2.1.2 i n), h⟩
  have ok (a) : noResult (RB := RB) (.inr c) a := by
    rcases c with c | _ | _ | _ | _ | _
    · cases c <;> first | trivial | exact absurd ⟨_, _, rfl⟩ res
    all_goals trivial
  rcases gate_host (RB := RB) T hc' t with ⟨a, e⟩ | ⟨d, f, q, e⟩ <;> rw [e] at hr
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨ok _, h⟩
  · rw [midL_down, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨ok _, h.1, mem_leaves (code_keeps X I h.2.1 h.2.1 asks_idle fun i z _ e => absurd (q.draws i z e) (by
      rw [show t.runs = _ from h.1]; nofun)) y hy, h.2.2⟩

variable {known : β → S.short.Streams} {run : E.H → P.Id} {z : E.H → P.Dg → Y.Beside}

theorem jointRun_given (pre : Prog B RB β) : Given noResult (∀ j, ·.2.2 j = none) (jointRun X p wrap pre known run z) := by
  refine .seq _ fun b => .seq _ fun _ => .seq _ fun x => .seq _ fun t => ?_
  simp only [finishing, via_bind]
  refine .seq _ fun o => .seq _ fun y => ?_
  rcases y with ⟨a, _ | y⟩
  · exact fun _ => rfl
  · simp only [closing, via_map, via_bind]
    refine .map (.seq _ fun _ => ?_)
    simp only [Setting.Plan.ask, inTurn, via_map, via_each]
    refine .map (.mono (Given.each (A := (· = none)) fun i => ?_) fun v hv j => hv _)
    split_ifs
    exacts [fun _ h => h, rfl]

omit [E.Chosen] in
theorem low_none' (b : β) {o} : ((pure b : Prog B RB β).via fun c => .ask (.inl (.inl c)) .ret : Joint S P B RB β).Calls o 0 := trivial

/-- **Control: the keys of the set-up are needed.** Take the premises of the claims and a plan with an honest target. Let the coordinator send
no message to the set-up, so that each admission is refused. Then the batch passes in the ideal world with a chance of at most the price. -/
theorem goal_le {M : E.Program → E.Matching} {s : Sizes} (h : Premises S X M C s) (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) (hP : p.prog.Shape X)
    {j} (hj : p.Honest j) (b : β) {N n m} (hN : Counted (Done p <$> jointRun X p wrap (pure b : Prog B RB β) known run z) N n m) :
    goal T X I F opens Z C M (Done p <$> jointRun X p wrap (pure b) known run z) ≤ price Y X s N n m := by
  have a := (abs_le.1 ((abs_apply_sub_le _ _ True).trans (Proof.realizesUnkeyed E Y S X M C s h I (Classical.arbitrary _) _ _ N n m
    (keeps_beneath T F opens Z hN)))).1
  have b : keyed X I C (Classical.arbitrary _) (hiddenKeys C)
      (beneath T F opens Z (Done p <$> jointRun X p wrap (pure b) known run z)) True = 0 := by
    rw [keyed_beneath_map, ← mean_ind_true, mean_map, keyed_beneath T F opens Z hC]
    refine le_antisymm (mean_le _ fun a _ => ?_) zero_le
    rw [mean_above]
    refine mean_le _ fun s _ => mean_le _ fun u _ => mean_le _ fun _ _ => ((mean_ind_eq_zero _ _).2 fun r hr d => ?_).le
    have k := (jointRun_given (pure b)).law (idle_step T opens Z _ u) ((jointRun_count (a₀ := 0) (a := 0) (b := 0) (m := 0) hP (low_none' b)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (.inl rfl)).mono (by simp))
      ⟨rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, rfl⟩ r hr j
    simpa [k] using d.results j hj
  rw [b] at a
  unfold goal
  simp only [ENNReal.toReal_zero] at a
  linarith

end SeedEngine.Specified.Witness
