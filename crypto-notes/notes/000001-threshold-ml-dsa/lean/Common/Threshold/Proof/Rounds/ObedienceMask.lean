import Common.Threshold.Statement.Rounds.Obedience
import Common.Threshold.Proof.Rounds.Obey
import Common.Tools.Same
/-! # The run beside obedient corrupt parties is the run with nobody corrupt, with their steps masked -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α β γ δ : Type} {RO : O → Type} {S : Scheme τ O RO}

/-! ## Programs of one shape -/
/-- Two programs with the same draws and calls, whose results are related. -/
inductive Twin {Q : Type} {R : Q → Type} (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Twin Rel (.ret a) (.ret b)
  | draw {X : Type} (p : PMF X) {k k'} : (∀ x, Twin Rel (k x) (k' x)) → Twin Rel (.draw p k) (.draw p k')
  | ask (x : Q) {k k'} : (∀ y, Twin Rel (k y) (k' y)) → Twin Rel (.ask x k) (.ask x k')
namespace Twin
variable {Q : Type} {R : Q → Type} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {p : Prog Q R α} {q : Prog Q R β}
theorem bind (h : Twin Rel p q) {k : α → Prog Q R γ} {k' : β → Prog Q R δ} (hk : ∀ a b, Rel a b → Twin Rel' (k a) (k' b)) :
    Twin Rel' (p >>= k) (q >>= k') := by
  induction h with
  | ret r => exact hk _ _ r
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem refl (p : Prog Q R α) : Twin Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw p k ih => exact .draw p ih
  | ask x k ih => exact .ask x ih
theorem map (h : Twin Rel p q) {f : α → γ} {f' : β → δ} (i : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Twin Rel' (f <$> p) (f' <$> q) :=
  h.bind fun a b r => .ret (i a b r)
theorem mono {Rel'' : α → β → Prop} (h : Twin Rel p q) (i : ∀ a b, Rel a b → Rel'' a b) : Twin Rel'' p q := by
  induction h with
  | ret r => exact .ret (i _ _ r)
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem eq {p q : Prog Q R α} (h : Twin Eq p q) : p = q := by
  induction h with
  | ret r => rw [r]
  | draw p _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact congrArg _ (funext ih)
theorem le (h : Twin Rel p q) {k : α → Prog Q R Prop} {k' : β → Prog Q R Prop} (hk : ∀ a b, Rel a b → (k a).Below (k' b)) :
    (p >>= k).Below (q >>= k') := by
  induction h with
  | ret r => exact hk _ _ r
  | draw p _ ih =>
    intro σ h s
    exact (mean_lawWith_sample_seq h _ p _ s).trans_le ((mean_mono _ fun x _ => ih x σ h s).trans_eq
      (mean_lawWith_sample_seq h _ p _ s).symm)
  | ask x _ ih =>
    intro σ h s
    exact (mean_lawWith_call_seq h _ x _ s).trans_le ((mean_mono _ fun y _ => ih y.1 σ h y.2).trans_eq
      (mean_lawWith_call_seq h _ x _ s).symm)
theorem flip (h : Twin Rel p q) : Twin (fun b a => Rel a b) q p := by
  induction h with
  | ret r => exact .ret r
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem leaves (h : Twin Rel p q) : Leaves (fun b => ∃ a, Rel a b) q := by
  induction h with
  | ret r => exact ⟨_, r⟩
  | draw p _ ih => exact ih
  | ask x _ ih => exact ih
end Twin

/-! ## Steps over resources that do not read who is corrupt -/
variable (K : Coordinator S) (s : ℕ) (M : Model S) (pub : τ.Pub) (past : List (Frame S))
/-- The code of a step of machine `i`, as it runs with nobody corrupt. -/
def plain (i : τ.Id) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) (z : S.Shared) : Prog O RO (α × S.Shared) :=
  p.serve (S.link (fun _ => False) i) z
/-- A program of the cheaters under the guard, in the game. -/
def under (p : Prog (Move S) Move.Reply α) (u : Mail S) (c : Config S) : Prog O RO ((α × Mail S) × Config S) :=
  (p.serve (K.guard s pub past) u).serve M.answer c
variable {K s M pub past}
theorem under_bind (p : Prog (Move S) Move.Reply α) (f : α → Prog (Move S) Move.Reply β) (u c) :
    under K s M pub past (p >>= f) u c = under K s M pub past p u c >>= fun r => under K s M pub past (f r.1.1) r.1.2 r.2 := by
  simp only [under, serve_seq]
theorem under_map (f : α → β) (p : Prog (Move S) Move.Reply α) (u c) :
    under K s M pub past (f <$> p) u c = (fun r => ((f r.1.1, r.1.2), r.2)) <$> under K s M pub past p u c := by
  simp only [under, serve_map]
theorem under_sample (p : PMF α) (u : Mail S) (c : Config S) :
    under K s M pub past (sample p) u c = (fun a => ((a, u), c)) <$> sample p := rfl
theorem link_even (ev : Impartial S) (bad i) : S.link bad i = S.link (fun _ => False) i := by
  funext x z; cases x with
  | inl x => rfl
  | inr a => exact ev _ _ i a z
theorem under_obey (ev : Impartial S) (i : τ.Id) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) (u) (c : Config S) (hi : c.log.Corrupt i) :
    under K s M pub past (obey i p) u c = (fun r => ((some r.1, u), { c with shared := r.2 })) <$> plain i p c.shared := by
  induction p generalizing c with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b c hi)
  | ask x k ih =>
    cases x with
    | inl x => exact congrArg (Prog.ask x) (funext fun y => ih y c hi)
    | inr a =>
      rw [obey, Prog.ask_eq, under_bind, under, serve_call]
      simp only [Coordinator.guard, serve_map, serve_call, Model.answer, Option.mem_def, Option.some.injEq, forall_eq', hi, if_true,
        bind_map_left]
      rw [ev _ (fun _ => False) i a, plain, Prog.ask_eq, serve_seq, serve_call, map_bind]
      exact congrArg _ (funext fun r => ih r.1 { c with shared := r.2 } hi)
/-- The state after a step. -/
def stepped (c : Config S) (i : τ.Id) (x : Input S) (r : ((S.Out × List (Note τ)) × S.State) × S.Shared) : Config S :=
  ⟨c.log.add (.step i x.1 x.2 r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩
theorem under_carry (ev : Impartial S) (free : K.Free M s) {i : τ.Id} {x : Input S} {u : Mail S} {c : Config S} (hl : K.link x.1 = s)
    (hu : u (S.card pub i) = some (x, none)) (hi : ¬ c.log.Corrupt i) (hx : x.2.isLeft → ∀ t, ¬ c.log.Started i x.1 t) :
    under K s M pub past (call (Move.step i x.1 x.2)) u c = sample S.coins >>= fun k =>
      (fun r => ((some r.1.1, update u (S.card pub i) (some (x, some (some r.1.1)))), stepped c i x r)) <$>
        plain i (S.step i x.1 x.2 k (c.state i)) c.shared := by
  rw [under, serve_call]
  simp only [Coordinator.guard, hl, hu, and_self, if_true]
  rw [serve_map, serve_call]
  simp only [Model.answer]
  rw [if_pos ⟨hi, free _ _ _ _ hl, hx⟩, link_even ev]
  simp only [plain, ← bind_pure_comp, bind_assoc, pure_bind]
  rfl

/-! ## Masks -/
variable (C : Finset τ.Id) (pub) (init : τ.Id → S.State)
/-- The machine that serves the card is in `C`. -/
def Hid (d : τ.Card) : Prop := ∃ i ∈ machine S pub d, i ∈ C
def maskFrame (f : Frame S) : Frame S := if Hid (S := S) pub C f.card then { f with step := none } else f
def maskRounds (rs : List (List (Frame S))) : List (List (Frame S)) := rs.map (·.map (maskFrame pub C))
def maskRecord (r : Record S) : Record S := { r with rounds := maskRounds pub C r.rounds }
def maskMail (u : Mail S) : Mail S := fun d => if Hid (S := S) pub C d then (u d).map fun x => (x.1, none) else u d
def shown : Event S → Bool | .step i .. => decide (i ∉ C) | .corrupt _ => true
def maskLog (w : Log S) : Log S := ⟨w.pub, w.events.filter (shown C) ++ C.toList.map .corrupt⟩
def maskGame (c : Config S) : Config S := ⟨maskLog C c.log, fun i => if i ∈ C then init i else c.state i, c.shared⟩
def heldOf (c : Config S) : τ.Id → Option S.State := fun i => if i ∈ C then some (c.state i) else none
variable {C pub init}
theorem mask_step {w : Log S} {i run x o n} : .step i run x o n ∈ (maskLog C w).events ↔ .step i run x o n ∈ w.events ∧ i ∉ C := by
  simp [maskLog, shown]
theorem mask_corrupt {w : Log S} (h : ∀ i, ¬ w.Corrupt i) {i} : (maskLog C w).Corrupt i ↔ i ∈ C := by
  have := h i
  simp only [Log.Corrupt] at this
  simp [Log.Corrupt, maskLog, this]
theorem mask_started {w : Log S} {i run y} : (maskLog C w).Started i run y ↔ w.Started i run y ∧ i ∉ C := by
  simp only [Log.Started, mask_step, exists_and_right]
theorem mask_noted {w : Log S} {i run y} : (maskLog C w).Noted i run y ↔ w.Noted i run y ∧ i ∉ C := by
  simp only [Log.Noted, mask_step]
  exact ⟨fun ⟨x, o, n, ⟨a, b⟩, c⟩ => ⟨⟨x, o, n, a, c⟩, b⟩, fun ⟨⟨x, o, n, a, c⟩, b⟩ => ⟨x, o, n, ⟨a, b⟩, c⟩⟩
@[simp] theorem maskFrame_card (f : Frame S) : (maskFrame pub C f).card = f.card := by unfold maskFrame; split_ifs <;> rfl
@[simp] theorem maskFrame_input (f : Frame S) : (maskFrame pub C f).input = f.input := by unfold maskFrame; split_ifs <;> rfl
@[simp] theorem maskFrame_heard (f : Frame S) : (maskFrame pub C f).heard = f.heard := by unfold maskFrame; split_ifs <;> rfl
theorem flatten_mask (rs : List (List (Frame S))) : (maskRounds pub C rs).flatten = rs.flatten.map (maskFrame pub C) := by
  rw [maskRounds, List.map_flatten]
theorem frames_mask (r : Record S) : (maskRecord pub C r).frames = r.frames.map (maskFrame pub C) := flatten_mask _
theorem flatMap_mask (l : List (Record S)) :
    (l.map (maskRecord pub C)).flatMap (·.frames) = (l.flatMap (·.frames)).map (maskFrame pub C) := by
  simp only [List.flatMap_map, List.map_flatMap, frames_mask]
theorem bare_mask (r : Record S) : (maskRecord pub C r).bare = r.bare := by
  simp only [Record.bare, maskRecord, maskRounds, List.map_map]
  congr 2; funext fs
  simp only [comp_apply, List.map_map]
  congr 1; funext f
  simp only [comp_apply, maskFrame_card, maskFrame_input, maskFrame_heard]
theorem mask_stepped_in {c : Config S} {i x r} (h : i ∈ C) :
    maskGame C init (stepped c i x r) = { maskGame C init c with shared := r.2 } ∧
      heldOf C (stepped c i x r) = update (heldOf C c) i (some r.1.2) := by
  constructor
  · simp only [maskGame, maskLog, stepped, Log.add, List.filter_cons, shown, h, not_true, decide_false, Bool.false_eq_true, if_false]
    congr 1; funext j
    split_ifs with q
    · rfl
    · exact update_of_ne (fun e : j = i => q (e ▸ h)) _ _
  · funext j
    by_cases e : j = i
    · subst e; simp [heldOf, stepped, h]
    · simp only [heldOf, stepped, update_of_ne e]
theorem mask_stepped_out {c : Config S} {i x r} (h : i ∉ C) : maskGame C init (stepped c i x r) = stepped (maskGame C init c) i x r ∧
    heldOf C (stepped c i x r) = heldOf C c := by
  constructor
  · simp only [maskGame, maskLog, stepped, Log.add, List.filter_cons, shown, h, not_false_eq_true, decide_true, if_true,
      List.cons_append]
    congr 1; funext j
    by_cases e : j = i
    · subst e; simp [h]
    · simp only [update_of_ne e]
  · funext j
    by_cases e : j = i
    · subst e; simp [heldOf, h]
    · simp only [heldOf, stepped, update_of_ne e]
theorem maskMail_in {u : Mail S} {d x y} (h : Hid (S := S) pub C d) (hu : u d = some (x, none)) :
    maskMail pub C (update u d (some (x, y))) = maskMail pub C u := by
  funext e
  by_cases q : e = d
  · subst q; simp [maskMail, h, hu]
  · simp only [maskMail, update_of_ne q]
theorem maskMail_out {u : Mail S} {d v} (h : ¬ Hid (S := S) pub C d) : maskMail pub C (update u d v) = update (maskMail pub C u) d v := by
  funext e
  by_cases q : e = d
  · subst q; simp [maskMail, h]
  · simp only [maskMail, update_of_ne q]
variable {t : Task τ} {l : List (Record S)} {ask : τ.Card → Option (Input S)} {rs : List (List (Frame S))} {u : Mail S}
  {said : τ.Card → Option S.Out}
theorem sent_mask : sent K s t (l.map (maskRecord pub C)) ask (maskRounds pub C rs) = sent K s t l ask rs := by
  funext d
  simp only [sent, flatten_mask, flatMap_mask, ← List.map_append, Coordinator.Fits, List.forall_mem_map, maskFrame_card,
    maskFrame_input]
  congr 1; funext x; exact decide_eq_decide.2 Iff.rfl
theorem opened_mask : opened K s t (l.map (maskRecord pub C)) ask (maskRounds pub C rs) (maskMail pub C u) =
    maskMail pub C (opened K s t l ask rs u) := by
  funext d
  simp only [opened, sent_mask, maskMail]
  cases sent K s t l ask rs d <;> split_ifs <;> rfl
theorem due_mask : due K s t (l.map (maskRecord pub C)) ask (maskRounds pub C rs) (maskMail pub C u) =
    maskMail pub C (due K s t l ask rs u) := by
  funext d
  have : (∃ f ∈ rs.flatten.map (maskFrame pub C), f.card = d) ↔ ∃ f ∈ rs.flatten, f.card = d := by
    simp only [List.mem_map, exists_exists_and_eq_and, maskFrame_card]
  simp only [due, sent_mask, flatten_mask, this, maskMail]
  split_ifs <;> rfl
theorem heard_mask : heard K s t (l.map (maskRecord pub C)) ask (maskRounds pub C rs) (maskMail pub C u) said =
    heard K s t l ask rs u said := by
  funext d
  simp only [heard, due_mask, maskMail]
  cases due K s t l ask rs u d <;> split_ifs <;> rfl
theorem closed_mask : closed K s t (l.map (maskRecord pub C)) ask (maskRounds pub C rs) (maskMail pub C u) said =
    maskMail pub C (closed K s t l ask rs u said) := by
  funext d
  simp only [closed, heard_mask, maskMail]
  split_ifs <;> rfl
theorem framesOf_mask : framesOf K s t (l.map (maskRecord pub C)) ask (maskRounds pub C rs) (maskMail pub C u) said =
    (framesOf K s t l ask rs u said).map (maskFrame pub C) := by
  simp only [framesOf, due_mask, List.map_filterMap]
  congr 1; funext d
  simp only [maskMail, Option.map_map]
  cases due K s t l ask rs u d with
  | none => split_ifs <;> rfl
  | some x => simp only [maskFrame, Option.map_some, comp_apply]; split_ifs <;> rfl
end Common.Threshold.Rounds
