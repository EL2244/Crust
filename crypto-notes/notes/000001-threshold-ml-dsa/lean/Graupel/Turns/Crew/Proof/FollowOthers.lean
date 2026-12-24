import Graupel.Turns.Crew.Proof.FollowOthersBase
/-! # Graupel by turns: a start or a message keeps the relation -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans}
  {table : Table} {handle : Digest} {c w : Config (scheme F Z)} {u : Late} {γ : Ghost E} {d : Low F Z} {side : Side E}
  {i : Party} {r : ℕ} {x : Command types ⊕ Graupel.Input} {m : Command Graupel.types ⊕ Graupel.Input}

/-! ## The relation after a step -/
theorem after_self (c : Config (scheme F Z)) (y) : (after F Z c i r x y).state i = y.2 := @update_self _ _ (_) _ _ _
theorem after_ne (c : Config (scheme F Z)) (y) {j : Party} (e : j ≠ i) : (after F Z c i r x y).state j = c.state j :=
  @update_of_ne _ _ (_) _ _ e _ _
theorem Rel.refuse (h : Rel F Z C g table handle c u γ d w side) (y) :
    Rel F Z C g table handle (after F Z c i r x (y, c.state i)) u γ d (after F Z w i r x (y, w.state i)) side := by
  have logs := h.logs.add (i := i) (r := r) (x := x) (c' := after F Z c i r x (y, c.state i)) (y := y) rfl rfl rfl (.inl rfl)
  have e : after F Z c i r x (y, c.state i) = ⟨c.log.add (.step i r x y []), c.state, ()⟩ :=
    congrArg (fun s => (⟨_, s, ()⟩ : Config (scheme F Z))) (@update_eq_self _ _ (_) _ _)
  have e' : after F Z w i r x (y, w.state i) = ⟨w.log.add (.step i r x y []), w.state, ()⟩ :=
    congrArg (fun s => (⟨_, s, ()⟩ : Config (scheme F Z))) (@update_eq_self _ _ (_) _ _)
  rw [e] at logs
  rw [e, e']
  exact ⟨congrArg (Log.add · _) h.log, logs, h.sound, h.sizes, h.lowered, h.copies, h.views, h.same, h.hashed, h.below, h.flipped, h.seen⟩
theorem Rel.step (h : Rel F Z C g table handle c u γ d w side) {y} {s' copy : State E} {G : Graupel.Output × State E} {l l' v}
    {view : Party → ℕ → Digest} (pass : Passes x m) :
    let γ' : Ghost E := { γ with hashed := l, under := update γ.under i v }
    Sound F Z C handle (after F Z c i r x (y, s')).state u γ' → s'.secrets = (c.state i : State E).secrets → G.2 = Follow.lowered s' v →
    copy = bare C G.2 → (∀ r', Shows (view i r') (s'.run r')) → (∀ j ≠ i, view j = side.view j) → l ⊆ l' →
    Apart F.toPrimitives l' → Stands F Z C table handle (after F Z c i r x (y, s')) u γ' i r m G.1 →
    Rel F Z C g table handle (after F Z c i r x (y, s')) u γ' (Out.after F.toPrimitives _ _ d i r m G)
      (after F Z w i r x (y, copy)) { side with view := view, hashed := l' } := by
  intro γ' sound keep low bare' shows others sub apart stands
  have secrets (j : Party) : State.secrets ((after F Z c i r x (y, s')).state j) = State.secrets (c.state j) := by
    by_cases e : j = i
    · subst e; exact (congrArg State.secrets (after_self c _)).trans keep
    · exact congrArg State.secrets (after_ne c _ e)
  have d₁ : (Out.after F.toPrimitives _ _ d i r m G).state i = G.2 := @update_self _ _ (_) _ _ _
  have d₂ {j : Party} (e : j ≠ i) : (Out.after F.toPrimitives _ _ d i r m G).state j = d.state j := @update_of_ne _ _ (_) _ _ e _ _
  have u₁ : γ'.under i = v := update_self i v γ.under
  have u₂ {j : Party} (e : j ≠ i) : γ'.under j = γ.under j := update_of_ne e v γ.under
  refine ⟨congrArg (Log.add · _) h.log, h.logs.add rfl rfl rfl (.inr ⟨m, G.1, pass, rfl, stands⟩), sound,
    fun j hj => by rw [secrets]; exact h.sizes j hj, fun j hj => ?_, fun j hj => ?_, fun j hj r' => ?_, h.same, ⟨sub, apart⟩,
    fun e mem => by rw [secrets]; exact h.below e mem, h.flipped, h.seen⟩ <;> by_cases e : j = i
  · subst e; exact d₁.trans (low.trans (congrArg₂ Follow.lowered (after_self c (y, s')).symm u₁.symm))
  · exact (d₂ e).trans ((h.lowered j hj).trans (congrArg₂ Follow.lowered (after_ne c _ e).symm (u₂ e).symm))
  · subst e; exact (after_self w _).trans (bare'.trans (congrArg (bare C) d₁.symm))
  · exact (after_ne w _ e).trans ((h.copies j hj).trans (congrArg (bare C) (d₂ e).symm))
  · subst e; exact (congrArg (fun s : State E => Shows (view j r') (s.run r')) (after_self c (y, s'))).mpr (shows r')
  · exact (congrArg₂ (fun (f : ℕ → Digest) (s : State E) => Shows (f r') (s.run r')) (others j e) (after_ne c _ e)).mpr (h.views j hj r')

/-! ## The wrapper's step -/
variable (C) in
def guardOf (s : State E) (u : Side E) (r : ℕ) (x : Graupel.Input) : Graupel.Input := let p := s.secrets; let i := p.id
  match s.run r, x with
  | .opened t rid _ μ .., .openers o =>
    if u.Open C p.handle ⟨u.view i r, i, rid, t.signers, u.signers i r, μ⟩ then .openers o else .openers fun _ _ => none
  | _, x => x
def moveOf : Graupel.Input → Command Graupel.types ⊕ Graupel.Input | .start t => .inl (.other (.inl t)) | x => .inr x
variable (C) in
def both (r : ℕ) (x : Graupel.Input) (s : State E) (u : Side E) (y : Graupel.Output) : Below F Z ((Output × State E) × Side E) := do
  let p := s.secrets; let i := p.id
  let (a, l) ← copied C p (Graupel.step (dressed s r (some (u.view i r)) x) r x) u.hashed
  let (b, l) ← copied C p (Graupel.step (dressed s r none x) r x) l
  pure ((.other (mend y a.1 b.1), settle b.2 r y),
    { u with view := update u.view i (update (u.view i) r (viewOf (a.2.run r))), hashed := l })
variable (C) in
def follow (r : ℕ) (x : Graupel.Input) (s : State E) (u : Side E) : Graupel.Output → Below F Z ((Output × State E) × Side E)
  | .refused => pure ((.other .refused, s), u)
  | .dropped => pure ((.other .dropped, halt s r), u)
  | y => both C r x s u y
theorem act_other (y) (s : State E) : act (F := F) (Z := Z) C r (.other y) s side = let y' := guardOf C s side r y
    pass s.secrets.id r (moveOf y') >>= follow C r y' s side := by
  rfl
theorem follow_pass {y x} {s : State E} (a : y ≠ .refused) (b : y ≠ .dropped) :
    follow (F := F) (Z := Z) C r x s side y = both C r x s side y := by
  cases y <;> first | rfl | contradiction
theorem guard_eq (h : Rel F Z C g table handle c u γ d w side) (hi : i ∉ C) {s : State E} (es : c.state i = s) (y) :
    guardOf C (bare C (lowered s (γ.under i))) side r y = u.guarded C s r y := by
  have id : s.secrets.id = i := es ▸ (h.sound.secrets i hi).1
  have shows : Shows (side.view i r) (s.run r) := es ▸ h.views i hi r
  unfold guardOf Late.guarded
  simp only [bare, Follow.lowered, bareSecrets, id, Side.Open, Late.Open, h.same.1, h.same.2.1]
  cases e : s.run r <;> cases y <;> try rfl
  rw [e] at shows
  obtain rfl : _ = side.view i r := shows
  rfl
/-- The guard changes a list of openers alone, and only for a session that is not open. -/
theorem guarded_cases (s : State E) (y) : u.guarded C s r y = y ∨ ∃ t rid view μ b kept o, s.run r = .opened t rid view μ b kept ∧
    y = .openers o ∧ u.guarded C s r y = .openers (fun _ _ => none) ∧
    ¬ u.Open C s.secrets.handle ⟨view, s.secrets.id, rid, t.signers, u.signers s.secrets.id r, μ⟩ := by
  unfold Late.guarded
  split
  · rename_i e
    dsimp only
    split_ifs with o
    exacts [.inl rfl, .inr ⟨_, _, _, _, _, _, _, e, rfl, rfl, o⟩]
  · exact .inl rfl
theorem input_other {p y} (e : input Z p x = some (.other y)) :
    (∃ t, x = .inl (.other (.start t)) ∧ y = .start t) ∨ x = .inr y ∧ (∀ t, y ≠ .start t) ∧ ∀ S rid I m, y ≠ .sign S rid I m := by
  unfold input at e
  split at e <;> first | (split_ifs at e; cases e; exact .inl ⟨_, rfl, rfl⟩) | (split_ifs at e; cases e) | cases e
  rename_i a b
  exact .inr ⟨rfl, fun t v => a t (v ▸ rfl), fun S rid I m v => b S rid I m (v ▸ rfl)⟩
theorem after_state (c : Config (scheme F Z)) (y) :
    (after F Z c i r x y).state = update (β := fun _ : Party => State E) c.state i y.2 := by
  funext j
  by_cases e : j = i
  · subst e; exact (after_self c y).trans (update_self (β := fun _ : Party => State E) ..).symm
  · exact (after_ne c y e).trans (update_of_ne (β := fun _ : Party => State E) e ..).symm
theorem ghost_other {s : State E} (id : s.secrets.id = i) (y) : let y' := u.guarded C s r y; let v := γ.under i r
    Ghost.act F Z C call lowCell r (.other y) s (u, γ) = (fun z => ((.other z.1.1, z.1.2), u, { γ with
      hashed := z.2, under := update γ.under i (update (γ.under i) r (match z.1.1 with | .valueShares _ => lowView F v y' 0 | _ => v)) })) <$>
      (Graupel.step s r y').serve (placing F C call lowCell s.secrets v y') γ.hashed := by
  subst id; rfl
section
variable {Q α β σ : Type} {R : Q → Type} {h : (x : Q) → σ → Here (R x × σ)}
theorem avg_done (a : α) (s : σ) (Φ) : avg (fixed g ((pure a : Prog Q R α).serve h s)) Φ = Φ (a, s) := avg_pure ..
theorem avg_drawn (q : PMF β) (k : β → Prog Q R α) (s : σ) (Φ) :
    avg (fixed g ((Prog.draw q k).serve h s)) Φ = avg q fun b => avg (fixed g ((k b).serve h s)) Φ := Key.avg_bind' ..
theorem avg_mapped (f : α → β) (p : Here α) (Φ) : avg (fixed g (f <$> p)) Φ = avg (fixed g p) fun a => Φ (f a) := by
  rw [fixed_map, avg_map]; rfl
theorem mem_mapped {f : α → β} {p : Here α} {a} (m : a ∈ (fixed g p).support) : f a ∈ (fixed g (f <$> p)).support := by
  rw [fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨a, m, rfl⟩
theorem mem_drawn {q : PMF β} {k : β → Prog Q R α} {s : σ} {b y} (m : b ∈ q.support) (m' : y ∈ (fixed g ((k b).serve h s)).support) :
    y ∈ (fixed g ((Prog.draw q k).serve h s)).support := (PMF.mem_support_bind_iff ..).2 ⟨b, m, m'⟩
end
theorem avg_listed (p : Secrets) {α : Type} {q : Graupel.Code E α} (n : NoDraw q) (l Φ) : let ans := told F C (oraOf g) (cellOf g) p
    avg (fixed g (q.serve (listing F.toPrimitives C oraCell prfCell p) l)) Φ = Φ (eval ans q, hashesOf (Hop.asked ans q) ++ l) := by
  intro ans
  rw [fixed_eval g (noDraw_serve n (noDraw_listing (ora := oraCell) (hidden := prfCell) (fun _ _ => trivial) (fun _ _ => trivial) _) l),
    avg_pure, eval_listing]
  rfl
theorem under_drawn {α β : Type} (p : Secrets) (q : PMF β) (k : β → Graupel.Code E α) (l) (s : Under F Z) (X) :
    under C g (copied C p (.draw q k) l) s X = avg q fun b => under C g (copied C p (k b) l) s X := under_draw C g q _ s X
theorem le_avg {β : Type} (q : PMF β) {a : ℝ≥0∞} {f : β → ℝ≥0∞} (h : ∀ b, a ≤ f b) : a ≤ avg q f :=
  (avg_const q a).ge.trans (avg_le_avg fun b _ => h b)
theorem avg_le_one {β : Type} (q : PMF β) {f : β → ℝ≥0∞} (h : ∀ b, f b ≤ 1) : avg q f ≤ 1 :=
  (avg_le_avg fun b _ => h b).trans (avg_const q 1).le

/-! ## The start of a batch -/
def startAt (s : State E) (r : ℕ) (t : Task) (string : Seed) : Graupel.Code E (Graupel.Output × State E) := do
  let p := s.secrets; let tid ← Graupel.hash (.task p.handle t)
  let o ← coins p string .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid p.id o)
  pure (.coinCommitment c.1, s.put r (.coinCommitted t string tid o c.1))
def Starts (s : State E) (r : ℕ) (t : Task) : Prop :=
  s.run r = .idle ∧ s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < s.secrets.N
theorem step_start (s : State E) (r t) :
    Graupel.step s r (.start t) = if Starts s r t then .draw (unif Seed) (startAt s r t) else pure (.refused, s) := by
  unfold Graupel.step Starts
  cases e : s.run r <;> simp only [reduceCtorEq, false_and, true_and, if_false]
  rfl
theorem noDraw_startAt (s : State E) (r t string) : NoDraw (startAt s r t string) := fun _ _ _ => trivial
theorem eval_startAt (ora hidden) (s : State E) (p : Secrets) (hp : s.secrets.id ∉ C) (r t string) :
    let i := s.secrets.id; let tid := F.hash (.task s.secrets.handle t)
    let o : Opener := hidden ((min p.id i, max p.id i), .coins i string .coinOpener ⟨tid, 0, 0⟩); let c := (ora (.coinCommit tid i o)).1
    eval (told F C ora hidden p) (startAt s r t string) = (.coinCommitment c, s.put r (.coinCommitted t string tid o c)) := by
  intro i tid o c
  have e : told F C ora hidden p (.prf i (.coins i string .coinOpener ⟨tid, 0, 0⟩)) = o := if_neg hp
  rw [show c = (ora (.coinCommit tid i _)).1 from congrArg (fun o => (ora (.coinCommit tid i o)).1) e.symm, ← e]
  rfl
theorem hashes_startAt (ans) (s : State E) (r t string) :
    hashesOf (Hop.asked ans (startAt s r t string)) = [.task s.secrets.handle t] := rfl
theorem starts_low {s : State E} {v t} : Starts (lowered s v) r t ↔ Starts s r t := by
  refine and_congr_left fun _ => ?_
  show lowRun _ _ = _ ↔ _
  cases s.run r <;> simp [lowRun]
theorem starts_bare {s : State E} {t} : Starts (bare C s) r t ↔ Starts s r t := by
  refine and_congr_left fun _ => ?_
  show bareRun _ = _ ↔ _
  cases s.run r <;> simp [bareRun]
theorem dressed_idle {s : State E} (h : s.run r = .idle) (v y) : dressed s r v y = s := by simp only [dressed, h]
end Graupel.Turns.Crew.Follow
