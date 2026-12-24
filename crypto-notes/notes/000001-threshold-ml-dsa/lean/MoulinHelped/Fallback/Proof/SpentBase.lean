import MoulinHelped.Fallback.Proof.TrueLife
import MoulinHelped.Fallback.Spent
/-! Paths on which the cheaters open no phase, and the programs that add no attempt. -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Spend
open Classical Finset Shared.Games Moulin.Proof Common Link
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)} {s : State G}

theorem settle_spent (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : (eval g (State.settle realHooks c p s)).2.attemptsSpent = s.attemptsSpent := by
  induction p generalizing s with
  | done b => rfl
  | fail => rfl
  | send f k => rw [State.settle]; cases s.runs[c]? <;> rfl
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.elim, realHooks, id, eval_bind, eval_serve]
      exact (ih (x.at g) _).trans (by cases x <;> rfl)
theorem padded_spent (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    ∀ r ∈ (fixed g (State.padded a f x s)).support, r.2.attemptsSpent = s.attemptsSpent := by
  intro r hr
  unfold State.padded at hr
  split_ifs at hr
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  · cases (PMF.mem_support_pure_iff ..).1 hr; rfl
theorem short_spent (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, u.2.attemptsSpent = s.attemptsSpent := by
  induction p generalizing s with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle] at hu
    cases ha : s.runs[c]? with
    | none => rw [ha, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; rfl
    | some a =>
      rw [ha, Option.elim] at hu
      simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a z), eval_serve, PMF.pure_bind] at hu
      exact (ih _ _ u hu).trans (by cases z <;> rfl)
  | send f k =>
    intro u hu
    rw [State.fastSettle] at hu
    cases ha : s.runs[c]? with
    | none => rw [ha, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; rfl
    | some a =>
      rw [ha, Option.elim, fixed_map, PMF.mem_support_map_iff] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      exact padded_spent a f x s r hr
  | done b =>
    intro u hu
    rw [show State.fastSettle realHooks c x (.done b) s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; rfl
  | fail =>
    intro u hu
    rw [show State.fastSettle realHooks c x .fail s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; rfl
theorem same {γ : Type} {y : γ} {u : γ × State G} (h : u ∈ (fixed g (pure (y, s) : X _)).support) : u.2.attemptsSpent = s.attemptsSpent := by
  cases (PMF.mem_support_pure_iff ..).1 h; rfl
theorem answer_spent (x : OnlineMove G) (hx : opensPhase (.online x) = false) (s : State G) :
    ∀ u ∈ (fixed g (State.answer realHooks x s)).support, u.2.attemptsSpent = s.attemptsSpent := by
  intro u hu
  cases x with
  | ora z => rw [State.answer, fixed_map, PMF.mem_support_map_iff] at hu; obtain ⟨y, -, rfl⟩ := hu; rfl
  | look => exact same hu
  | next c r p =>
    rw [fixed_eval g (noDraw_answer _ _), PMF.mem_support_pure_iff] at hu
    subst hu
    rw [answer_next]
    split
    · rfl
    · split
      exacts [rfl, rfl, settle_spent ..]
  | sign => cases hx
  | fastSign => cases hx
  | fastNext c r x =>
    rw [answer_onward] at hu
    split at hu
    · exact (short_spent _ _ _ _ u hu).trans rfl
    · exact same hu
  | peek c r =>
    simp only [State.answer] at hu
    split at hu
    · rw [fixed_map, PMF.mem_support_map_iff] at hu; obtain ⟨_, -, rfl⟩ := hu; rfl
    · exact same hu
theorem le_spent (a : OnlineRun G) (ts) : s.attemptsSpent ≤ s.spent a ts := Nat.le_add_right ..
theorem wave_spent {c a ts msg} (ha : s.runs[c]? = some a) : ∀ u ∈ (fixed g (State.answer realHooks (.sign c ts msg) s)).support, u.2.attemptsSpent ≤ s.spent a ts := by
  intro u hu
  simp only [answer_wave, ha] at hu
  split at hu
  · split_ifs at hu
    · rw [fixed_eval g (noDraw_settle ..), PMF.mem_support_pure_iff] at hu
      subst hu
      exact (settle_spent ..).le
    · exact (same hu).trans_le (le_spent ..)
  · exact (same hu).trans_le (le_spent ..)
theorem brief_spent {c a ts msg x} (ha : s.runs[c]? = some a) :
    ∀ u ∈ (fixed g (State.answer realHooks (.fastSign c ts msg x) s)).support, u.2.attemptsSpent ≤ s.spent a ts := by
  intro u hu
  simp only [answer_brief, ha] at hu
  split at hu
  · split_ifs at hu
    · exact (short_spent _ _ _ _ u hu).le
    · exact (same hu).trans_le (le_spent ..)
  · exact (same hu).trans_le (le_spent ..)
/-- The attempts that the game has counted. -/
def sp (z : St (later G g)) : ℕ := z.2.1.attemptsSpent
theorem step_spent {x : Move G} (hx : opensPhase x = false) {r} (h : r ∈ (step Task.plan (strict G g) x z).support) : sp r.2 = sp z := by
  have still (h : Still z r.2) : sp r.2 = sp z := by rw [sp, h.above]; rfl
  cases x with
  | online y => obtain ⟨u, hu, rfl⟩ := late_mem h; exact answer_spent y hx _ u hu
  | reply c r' p =>
    refine (strict_reply h).elim (still ·.1) fun ⟨_, _, _, _, h⟩ => ?_
    obtain ⟨u, -, e⟩ := enter_eval h.enter
    rw [sp, show r.2.2.1 = _ from congrArg Prod.snd e]
    exact settle_spent ..
  | look => cases (PMF.mem_support_pure_iff ..).1 (step_look (z := z) Task.plan ▸ h); rfl
  | abort c =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_stop] at h
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; rfl
  | start j t =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_start] at h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 hu
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; rfl
theorem spent_of_calls {p : Prog (Move G) Move.Reply α} (hp : Law.Calls opensPhase p 0) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) p z).support, sp r.2 = sp z := by
  induction p generalizing z with
  | ret a => intro r hr; rw [lawWith, PMF.support_pure] at hr; subst hr; rfl
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hx : opensPhase x = false := by have := hp.1; cases e : opensPhase x; exacts [rfl, by simp [e] at this]
    exact (ih y.1 (by simpa using hp.2 y.1) r hr).trans (step_spent hx hy)

variable (g) in
/-- As Wp, where the cheaters' moves leave the count of attempts as it is. -/
def Wq : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α → St (later G g) → (α → St (later G g) → Prop) → Prop
  | .ret a, z, Q => Q a z
  | .draw p k, z, Q => ∀ b ∈ p.support, Wq (k b) z Q
  | .ask (.inl x) k, z, Q => ∀ r ∈ (step Task.plan (strict G g) x z).support, Wq (k r.1) r.2 Q
  | .ask (.inr x) k, z, Q => ∀ a z', Free (strict G g) x.1 z z' → sp z' = sp z → Wq (k a) z' Q
section
variable {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {Q Q' Q'' : α → St (later G g) → Prop}
theorem Wq.join (h : Wq g p z Q) (h' : Wp (strict G g) p z Q') (hQ : ∀ a z', Q a z' → Q' a z' → Q'' a z') : Wq g p z Q'' := by
  induction p generalizing z with
  | ret a => exact hQ _ _ h h'
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r hr => ih _ (h r hr) (h' r hr)
    · exact fun a z' hf e => ih _ (h a z' hf e) (h' a z' hf)
theorem Wq.of (h : Wp (strict G g) p z Q) : Wq g p z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r hr => ih _ (h r hr)
    · exact fun a z' hf _ => ih _ (h a z' hf)
theorem Wq.bind {f : α → Prog _ _ β} {Q : β → St (later G g) → Prop} (h : Wq g p z fun a z' => Wq g (f a) z' Q) : Wq g (p.bind f) z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r hr => ih _ (h r hr)
    · exact fun a z' hf e => ih _ (h a z' hf e)
theorem Wq.sound (B : Cheaters G) (hB : ∀ x s, Law.Calls opensPhase (B.act x s) 0) (h : Wq g p z Q) (σ : B.σ) : ∀ r ∈ (lawWith (step Task.plan (strict G g))
    (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) σ) z).support, Q r.1.1 r.2 := by
  induction p generalizing z σ with
  | ret a => intro r hr; rw [Prog.serve, lawWith, PMF.support_pure] at hr; subst hr; exact h
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) σ r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have e : y = ((u.1, σ), u.2) := (PMF.mem_support_pure_iff ..).1 hy
      subst e
      exact ih _ (h u hu) σ r hr
    · exact ih _ (h y.1.1 y.2 (free_of_calls (B.apart x σ) y hy) (spent_of_calls (hB x σ) y hy)) _ r hr
end
variable (g) in
def Adds (p : Coordinator G α) (m : CoordRuns G) (z : St (later G g)) (Q : α → CoordRuns G → St (later G g) → Prop) : Prop := Wq g (p m) z fun r => Q r.1 r.2
namespace Adds
variable {p p' : Coordinator G α} {Q Q' Q'' : α → CoordRuns G → St (later G g) → Prop}
theorem of (h : Gives (strict G g) p m z Q) : Adds g p m z Q := Wq.of h
theorem join (h : Adds g p m z Q) (h' : Gives (strict G g) p m z Q') (hQ : ∀ a m' z', Q a m' z' → Q' a m' z' → Q'' a m' z') : Adds g p m z Q'' :=
  Wq.join h h' fun _ _ => hQ _ _ _
theorem mono (h : Adds g p m z Q) (hQ : ∀ a m' z', Q a m' z' → Q' a m' z') : Adds g p m z Q' := h.join gives_any fun _ _ _ h _ => hQ _ _ _ h
theorem pure {a : α} (h : Q a m z) : Adds g (Pure.pure a) m z Q := h
theorem bind {f : α → Coordinator G β} {Q : β → CoordRuns G → St (later G g) → Prop} (h : Adds g p m z fun a m' z' => Adds g (f a) m' z' Q) :
    Adds g (p >>= f) m z Q := Wq.bind h
theorem map {f : α → β} {Q : β → CoordRuns G → St (later G g) → Prop} (h : Adds g p m z fun a => Q (f a)) : Adds g (f <$> p) m z Q := Wq.bind h
theorem hear {v : View G} {Q : CorruptReply G → CoordRuns G → St (later G g) → Prop} (h : ∀ a z', Free (strict G g) m z z' → sp z' = sp z → Q a m z') :
    Adds g (askCorrupt v) m z Q := h
theorem ite {c : Prop} [Decidable c] (h : c → Adds g p m z Q) (h' : ¬ c → Adds g p' m z Q) : Adds g (if c then p else p') m z Q := by
  split_ifs with e; exacts [h e, h' e]
theorem gather {t : Task G} {v opens} {x : Party G → Coordinator G (Response G)} {n : ℕ} (I : St (later G g) → Prop) (Pre : Party G → CoordRuns G → St (later G g) → Prop)
    (turn : ∀ j ∈ t.parties \ G.corrupt, ∀ m z, I z → Pre j m z → Gives (strict G g) (MoulinHelped.visit (x j)) m z fun _ m' z' =>
      I z' ∧ ∀ j' ∈ t.parties \ G.corrupt, j' ≠ j → Pre j' m z → Pre j' m' z')
    (cap : ∀ z, I z → sp z ≤ n) (hI : I z) (hP : ∀ j ∈ t.parties \ G.corrupt, Pre j m z) : Adds g (MoulinHelped.gather t v opens x) m z fun _ _ z' => sp z' ≤ n := by
  refine bind ((of (Gives.each (f := fun j => if j ∈ t.parties \ G.corrupt then MoulinHelped.visit (x j) else Pure.pure (.quiet, 0))
    (fun _ z' => I z') (fun j m z => j ∈ t.parties \ G.corrupt → Pre j m z) (fun _ _ _ _ => True)
    (fun j m₁ z₁ h₁ h₂ => ?_) hI hP)).mono fun y m₁ z₁ h₁ => bind (hear fun a z₂ _ e => of (Gives.bind (Gives.modify (Gives.pure (e ▸ cap _ h₁.1))))))
  split_ifs with hj
  · exact (turn j hj m₁ z₁ h₁ (h₂ hj)).mono fun y m' z' h => ⟨h.1, trivial, fun j' e => ⟨fun p hj' => h.2 j' hj' e (p hj'), fun _ => id⟩⟩
  · exact Gives.pure ⟨h₁, trivial, fun _ _ => ⟨id, fun _ => id⟩⟩
end Adds

variable (g) in
/-- The program adds no attempt. -/
def Idle (p : Coordinator G α) : Prop := ∀ n m (z : St (later G g)), sp z ≤ n → Adds g p m z fun _ _ z' => sp z' ≤ n
variable (g) in
/-- The same for a step that does not hear the cheaters. -/
def Mild (p : Coordinator G α) : Prop := ∀ n m (z : St (later G g)), sp z ≤ n → Gives (strict G g) p m z fun _ _ z' => sp z' ≤ n
theorem Mild.move {x : Move G} (hx : opensPhase x = false := by rfl) : Mild g (move x) := fun _ _ _ h => Gives.move fun _ hr => (step_spent hx hr).trans_le h
theorem Mild.ite {p p' : Coordinator G α} {c : Prop} [Decidable c] (h : Mild g p) (h' : Mild g p') : Mild g (if c then p else p') := by
  split_ifs; exacts [h, h']
namespace Idle
variable {p p' : Coordinator G α}
theorem pure {a : α} : Idle g (Pure.pure a : Coordinator G α) := fun _ _ _ h => Adds.pure h
theorem bind {f : α → Coordinator G β} (h : Idle g p) (hf : ∀ a, Idle g (f a)) : Idle g (p >>= f) := fun n m z h' =>
  Adds.bind ((h n m z h').mono fun a m' z' e => hf a n m' z' e)
theorem map (f : α → β) (h : Idle g p) : Idle g (f <$> p) := fun n m z h' => Adds.map (h n m z h')
theorem ite {c : Prop} [Decidable c] (h : Idle g p) (h' : Idle g p') : Idle g (if c then p else p') := by split_ifs; exacts [h, h']
theorem hear (v : View G) : Idle g (askCorrupt v) := fun _ _ _ h => Adds.hear fun _ _ _ e => e ▸ h
theorem drawn (p : PMF α) : Idle g (MoulinHelped.drawn p : Coordinator G α) := fun _ _ _ h => .of (Gives.drawn fun _ => h)
theorem oracles (p : X α) : Idle g (MoulinHelped.oracles p : Coordinator G α) := fun n m z h => .of <| by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b
  | ask y k ih => intro r hr; rw [late_eq hr]; exact ih _
variable {t : Task G}
theorem gather {v opens} {y : Party G → Coordinator G (Response G)} (h : ∀ j, Mild g (y j)) : Idle g (MoulinHelped.gather t v opens y) := fun n m z h₀ =>
  Adds.gather (fun z => sp z ≤ n) (fun _ _ _ => True) (fun j _ m z hI _ => Gives.visit_late ((h j n m z hI).mono fun _ _ _ h => ⟨h, fun _ _ _ => id⟩))
    (fun _ => id) h₀ fun _ _ => trivial
theorem ending (h : RoundLog G) (c) : Idle g (h.discloseAndReplay t c) := by
  rw [ending_eq]; exact (gather fun _ => .move).bind fun _ => pure
theorem earlyAll (key) (p : PreCommit G (PrepResult G)) : ∀ h v c, Idle g (coordBeforeCommit t key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => pure
  | fail => exact fun h _ c => (ending h c).map _
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine (gather fun _ => .ite .move .move).bind fun y => ite pure (bind (ite (drawn _) pure) fun h₁ =>
      bind (ite ((oracles _).map _) (ite pure ?_)) fun r => ite pure (ite ((ending _ _).map _) (ih _ _ _ _ _)))
    rcases h.rounds.length with _ | _ | _ | _ | n
    exacts [pure, pure, drawn _, (oracles _).map _, pure]
end Idle
variable {t : Task G} {n : ℕ} {i : Party G} {S : Finset (Party G)}
variable (g t n) in
/-- The next gather of the moves x ends with at most n attempts counted. -/
def Door (x : Party G → Coordinator G (Response G)) (m : CoordRuns G) (z : St (later G g)) : Prop := ∀ v opens, Adds g (gather t v opens x) m z fun _ _ z' => sp z' ≤ n
theorem Door.mild {x : Party G → Coordinator G (Response G)} (h : ∀ j, Mild g (x j)) (hz : sp z ≤ n) : Door g t n x m z := fun _ _ => Idle.gather h n m z hz
theorem seen_spent (p : PostCommit G β) : ∀ {v x new opens c due m} {z : St (later G g)}, Door g t n x m z →
    Adds g (seenAfterCommit t i S p v x new opens c due) m z fun _ _ z' => sp z' ≤ n := by
  induction p with
  | ask y k ih =>
    intro v x new opens c due m z door
    rw [seenAfterCommit]
    exact Adds.bind (.of (Gives.oracles_eval (noDraw_serve' ..) (ih _ door)))
  | done b =>
    intro v x new opens c due m z door
    rw [seen_end t i S _ (some b) (.inr ⟨b, rfl, rfl⟩)]
    exact Adds.bind ((door _ _).mono fun _ _ _ h => .pure h)
  | fail =>
    intro v x new opens c due m z door
    rw [seen_end t i S _ none (.inl ⟨rfl, rfl⟩)]
    exact Adds.bind ((door _ _).mono fun _ _ _ h => .pure h)
  | send f k ih =>
    intro v x new opens c due m z door
    rw [seen_fly]
    refine Adds.bind ((door _ _).mono fun y m₁ z₁ h => .ite (fun _ => .pure h) fun _ => .ite (fun _ => .pure h) fun _ => ?_)
    cases tested t f (bodies y.2.1)
    · exact .pure h
    · exact .ite (fun _ => .pure h) fun _ => .bind ((ih _ _ (.mild (fun _ => .move) h)).mono fun _ _ _ h => .pure h)
theorem short_rounds {held} (p : PostCommit G β) : ∀ {v x new c m} {z : St (later G g)}, Door g (t.among t.signers) n x m z →
    Adds g (seenFourRounds t i S held p v x new c) m z fun _ _ z' => sp z' ≤ n := by
  induction p with
  | ask y k ih =>
    intro v x new c m z door
    rw [seenFourRounds]
    exact Adds.bind (.of (Gives.oracles_eval (noDraw_serve' ..) (ih _ door)))
  | done b => exact fun door => Adds.bind ((door _ _).mono fun _ _ _ h => .pure h)
  | fail => exact fun door => Adds.bind ((door _ _).mono fun _ _ _ h => .pure h)
  | send f k ih =>
    intro v x new c m z door
    rw [seenFourRounds]
    exact Adds.bind ((door _ _).mono fun y m₁ z₁ h => .ite (fun _ => .pure h) fun _ => .ite (fun _ => .pure h) fun _ =>
      .bind ((ih _ _ (.mild (fun _ => .move) h)).mono fun _ _ _ h => .pure h))
end MoulinHelped.Fallback.Spend
