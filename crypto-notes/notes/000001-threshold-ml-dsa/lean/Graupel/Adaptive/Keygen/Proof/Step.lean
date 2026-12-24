import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.Step
/-! # The game with one party: the results of one answer under the random oracles -/
noncomputable section
namespace Graupel.Adaptive.Keygen.One
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View Reply Stream Message Reads Next through handed)
open Graupel.Keygen.Whole.Order (Takes Plain ro_keeps reads_mono take_plain takes_of_reads take_range)
open Graupel.Release (Entry)

/-! ## Tables -/
/-- The table t' holds all answers of the table t. -/
def Grows (t t' : Answers) : Prop := ∀ z a, t z = some a → t' z = some a
theorem Grows.refl (t : Answers) : Grows t t := fun _ _ h => h
theorem Grows.trans {t t' t'' : Answers} (h : Grows t t') (h' : Grows t' t'') : Grows t t'' := fun z a e => h' z a (h z a e)
theorem Grows.part {t t' : Answers} (h : Grows t t') : Keygen.Whole.Order.Grows (part t) (part t')
  | .inl z, a, e => h (.inl (.inl z)) a e
  | .inr z, a, e => h (.inr z) a e
theorem grows_ro {z : Ask} {t : Answers} {r} (hr : r ∈ (ro dist z t).support) : Grows t r.2 ∧ r.2 z = some r.1 := ro_keeps dist hr
/-- Each program only adds answers to the table. -/
theorem grows_law {α : Type} (p : Code α) (t : Answers) : ∀ r ∈ (lawWith (ro dist) p t).support, Grows t r.2 :=
  lawWith_inv (h := ro dist) (Inv := Grows t) (fun _ _ h _ hr => h.trans (grows_ro hr).1) p (Grows.refl t)
theorem takes_mono {t t' : Answers} (g : Grows t t') {v v' : View} {ι : ℕ} {x : Reply} (h : Takes (part t) v ι x v') :
    Takes (part t') v ι x v' := h.mono g.part
theorem next_mono {t t' : Answers} (g : Grows t t') {ι : ℕ} {v v' : View} : Next (part t) ι v v' → Next (part t') ι v v' :=
  Keygen.Whole.Order.next_mono g.part

/-! ## The code on views -/
section
variable {α β : Type}
theorem onViews_pure (a : α) : onViews (pure a) = pure a := rfl
theorem onViews_left (z : Oracle) (k : z.Ans → Keygen.Whole.Code α) :
    onViews (.ask (.inl z) k) = .ask (.inl (.inl z)) fun u => onViews (k u) := rfl
theorem onViews_right (z : Stream) (k : z.Ans → Keygen.Whole.Code α) :
    onViews (.ask (.inr z) k) = .ask (.inr z) fun u => onViews (k u) := rfl
theorem reads_of_mem {p : Keygen.Whole.Code α} (hp : Plain p) {t : Answers} {r : α × Answers}
    (hr : r ∈ (lawWith (ro dist) (onViews p) t).support) : Reads (part r.2) p r.1 := by
  induction p generalizing t with
  | ret b => rw [show r = (b, t) from mem_lawWith_pure.1 hr]; rfl
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    rcases z with z | z
    · rw [onViews_left] at hr
      obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ⟨y.1, grows_law _ _ r hb _ _ (grows_ro hy).2, ih y.1 (hp _) hb⟩
    · rw [onViews_right] at hr
      obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ⟨y.1, grows_law _ _ r hb _ _ (grows_ro hy).2, ih y.1 (hp _) hb⟩
/-- A program that reads its answers from the table returns that value and leaves the table alone. -/
theorem law_of_reads {p : Keygen.Whole.Code α} {t : Answers} {a : α} (h : Reads (part t) p a) :
    lawWith (ro dist) (onViews p) t = .pure (a, t) := by
  induction p with
  | ret b => rw [show b = a from h]; rfl
  | draw l k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨u, e, hu⟩ := h
    rcases z with z | z
    · rw [onViews_left]
      show (ro dist (.inl (.inl z)) t).bind _ = _
      rw [ro_some dist (z := .inl (.inl z)) e, PMF.pure_bind]; exact ih u hu
    · rw [onViews_right]
      show (ro dist (.inr z) t).bind _ = _
      rw [ro_some dist (z := .inr z) e, PMF.pure_bind]; exact ih u hu
/-- A reply moves the view by the answers of the table after it. -/
theorem takes_of_mem {v : View} {ι : ℕ} {x : Reply} {p : Keygen.Whole.Code View} (e : v.take ι x = some p) {t : Answers}
    {r : View × Answers} (hr : r ∈ (lawWith (ro dist) (onViews p) t).support) : Takes (part r.2) v ι x r.1 :=
  takes_of_reads e (reads_of_mem (take_plain e) hr)
/-- With the answers in the table, the code of a reply draws nothing. -/
theorem law_of_takes {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} {p : Keygen.Whole.Code View} (h : Takes (part t) v ι x v')
    (e : v.take ι x = some p) : lawWith (ro dist) (onViews p) t = .pure (v', t) := by
  obtain ⟨q, e', hq⟩ := h.reads
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact law_of_reads hq
end

/-! ## The fields after a note and after a message -/
section
variable (T N : ℕ) (h : Party) (C : Finset Party) (s : Solo) (x : Reply) (ι : ℕ) (v : View)
@[simp] theorem note_draw : (s.note T N h C x).draw = s.draw := by cases x <;> rfl
@[simp] theorem note_lift : (s.note T N h C x).lift = s.lift := by cases x <;> rfl
@[simp] theorem note_held : (s.note T N h C x).held = s.held := by cases x <;> rfl
@[simp] theorem note_round : (s.note T N h C x).round = s.round := by cases x <;> rfl
@[simp] theorem note_sent : (s.note T N h C x).sent = s.sent := by cases x <;> rfl
@[simp] theorem note_changed : (s.note T N h C x).changed = s.changed := by cases x <;> rfl
theorem note_eq : s.note T N h C x = { s with given := (s.note T N h C x).given } := by cases x <;> rfl
@[simp] theorem send_draw : (s.send T N h C ι v).2.draw = s.draw := rfl
@[simp] theorem send_given : (s.send T N h C ι v).2.given = s.given := rfl
@[simp] theorem send_lift : (s.send T N h C ι v).2.lift = s.lift := rfl
@[simp] theorem send_held : (s.send T N h C ι v).2.held = s.held := rfl
@[simp] theorem send_round : (s.send T N h C ι v).2.round = ι := rfl
@[simp] theorem send_sent : (s.send T N h C ι v).2.sent = update s.sent ι (some v) := rfl
@[simp] theorem send_changed : (s.send T N h C ι v).2.changed = s.changed := rfl
theorem send_view : (s.send T N h C ι v).2.view = v := by simp [Solo.view]
/-- The share in the message of round ι. -/
theorem send_padded : (s.send T N h C ι v).1.padded = v.share s.held s.draw.own (if h = 0 then 1 else 0) ι := by
  unfold Solo.send; dsimp only; split_ifs <;> rfl
@[simp] theorem holding_draw (n w) : (s.holding N h n w).draw = s.draw := rfl
@[simp] theorem holding_given (n w) : (s.holding N h n w).given = s.given := rfl
@[simp] theorem holding_lift (n w) : (s.holding N h n w).lift = s.lift := rfl
@[simp] theorem holding_round (n w) : (s.holding N h n w).round = s.round := rfl
@[simp] theorem holding_sent (n w) : (s.holding N h n w).sent = s.sent := rfl
@[simp] theorem holding_changed (n w) : (s.holding N h n w).changed = s.changed := rfl
@[simp] theorem holding_view (n w) : (s.holding N h n w).view = s.view := rfl
theorem holding_held (n w) : (s.holding N h n w).held = handed N (others N h) (n.getD 0) w h := rfl
end
/-- The points move on the reply to round 23 alone. -/
theorem note_given {t} {v v' : View} {ι : ℕ} {x : Reply} (e : Takes t v ι x v') (hι : ι ≠ 23) (T N h C) (s : Solo) :
    s.note T N h C x = s := by cases e <;> first | rfl | omega
/-- Party h is the least party outside the others. -/
theorem lead_others {N : ℕ} {h : Party} (l : h.val < N) : Keygen.Whole.lead N (others N h) = h := by
  have e : Keygen.Whole.honest N (others N h) = {h} := by
    ext j
    simp only [Keygen.Whole.honest, others, mem_filter, mem_univ, true_and, mem_singleton, not_and, not_not]
    exact ⟨fun a => a.2 a.1, fun a => ⟨a ▸ l, fun _ => a⟩⟩
  unfold Keygen.Whole.lead
  simp only [e, singleton_nonempty, dif_pos, min'_singleton]
/-- What h holds is the sum of all shares and a part that reads the names alone. -/
theorem handed_eq {N : ℕ} {h : Party} (l : h.val < N) (σ : Names) (w : Held) :
    handed N (others N h) σ w h = w + handed N (others N h) σ 0 h := by
  unfold handed
  rw [if_pos (lead_others l).symm, if_pos (lead_others l).symm]
  abel

/-! ## One step -/
variable {T N : ℕ} {h : Party} {C : Finset Party}
/-- The result of a step, once the reply has moved the view to v. -/
def after (T N : ℕ) (h : Party) (C : Finset Party) (s : Solo) (x : Reply) (v : View) : Option Message × Solo :=
  if s.Passes T v s.round then
    (some ((s.note T N h C x).send T N h C (s.round + 1) v).1, ((s.note T N h C x).send T N h C (s.round + 1) v).2)
  else (none, { s with round := 0 })
theorem step_last {s : Solo} (e : s.round = 31) (x : Reply) : s.step T N h C x = pure (none, s) := if_pos e
theorem step_none {s : Solo} {x : Reply} (e : s.view.take s.round x = none) : s.step T N h C x = pure (none, s) := by
  unfold Solo.step; rw [e]; exact ite_self _
theorem step_some {s : Solo} {x : Reply} {p : Keygen.Whole.Code View} (l : s.round ≠ 31) (e : s.view.take s.round x = some p) :
    s.step T N h C x = after T N h C s x <$> onViews p := by
  unfold Solo.step; rw [if_neg l, e]; rfl
/-- The results of a step of h on the reply x, where t' is the table after the step. -/
inductive Stepped (T N : ℕ) (h : Party) (C : Finset Party) (s : Solo) (x : Reply) (t' : Answers) : Option Message × Solo → Prop
  | ignored (e : s.round = 31 ∨ s.view.take s.round x = none) : Stepped T N h C s x t' (none, s)
  | failed (v) (e : Takes (part t') s.view s.round x v) (l : s.round ≠ 31) (hp : ¬ s.Passes T v s.round) :
      Stepped T N h C s x t' (none, { s with round := 0 })
  | sent (v) (e : Takes (part t') s.view s.round x v) (l : s.round ≠ 31) (hp : s.Passes T v s.round) :
      Stepped T N h C s x t' (some ((s.note T N h C x).send T N h C (s.round + 1) v).1,
        ((s.note T N h C x).send T N h C (s.round + 1) v).2)
theorem stepped {s : Solo} {x : Reply} {t : Answers} {r : (Option Message × Solo) × Answers}
    (hr : r ∈ (lawWith (ro dist) (s.step T N h C x) t).support) : Stepped T N h C s x r.2 r.1 := by
  by_cases l : s.round = 31
  · rw [step_last l, mem_lawWith_pure] at hr; rw [hr]; exact .ignored (.inl l)
  rcases e : s.view.take s.round x with _ | p
  · rw [step_none e, mem_lawWith_pure] at hr; rw [hr]; exact .ignored (.inr e)
  rw [step_some l e] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  unfold after
  split_ifs with hp
  exacts [.sent _ (takes_of_mem e hy) l hp, .failed _ (takes_of_mem e hy) l hp]
/-- A step leaves the draws, the lift, the shares and the mark of the change alone. -/
theorem Stepped.fixed {s : Solo} {x : Reply} {t' : Answers} {y : Option Message × Solo} (e : Stepped T N h C s x t' y) :
    y.2.draw = s.draw ∧ y.2.lift = s.lift ∧ y.2.held = s.held ∧ y.2.changed = s.changed := by
  cases e <;> simp

/-! ## Moves of signing -/
variable {E : Evaluator} {F : Primitives E}
theorem mem_fallen {g : Config (scheme F T N)} {j : Party} : j ∈ fallen T N F g ↔ g.log.Corrupt j := by
  simp only [fallen, mem_filter, mem_univ, true_and]
theorem fallen_first : fallen T N F (first T N F) = ∅ := eq_empty_of_forall_notMem fun _ e => nomatch mem_fallen.1 e
theorem fallen_seated (s : Solo) (K d) (g : Config (scheme F T N)) : fallen T N F (s.seated T N F K d g) = fallen T N F g := rfl
theorem fallen_corrupt (g : Config (scheme F T N)) (i : Party) :
    fallen T N F { g with log := g.log.add (.corrupt i) } = insert i (fallen T N F g) := by
  ext j
  simp only [mem_insert, mem_fallen, Log.Corrupt, Log.add, List.mem_cons, Event.corrupt.injEq]
/-- The answer to a fall draws nothing and calls no oracle. -/
theorem signing_corrupt (i : Party) (g : Config (scheme F T N)) (l : List Entry) : signing T N F (.corrupt i) (g, l) =
    pure (if #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g then (some (g.state i), { g with log := g.log.add (.corrupt i) }, l)
      else (none, g, l)) := by
  have e : ((model F T N).corruptible g.log i ∧ ¬ g.log.Corrupt i) ↔ #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g :=
    and_congr Iff.rfl (not_congr mem_fallen.symm)
  unfold signing
  rw [Model.answer]
  by_cases c : #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g
  · rw [if_pos c, if_pos (e.2 c)]; rfl
  · rw [if_neg c, if_neg (mt e.1 c)]; rfl
theorem signing_oracle (z : Query) (u : Config (scheme F T N) × List Entry) :
    signing T N F (.oracle z) u = (·, u) <$> (call (Sum.inl z) : Code _) := rfl
/-- How a move changes the set of fallen parties. -/
def Falls (x : Move (scheme F T N)) (g g' : Config (scheme F T N)) : Prop := fallen T N F g' = fallen T N F g ∨
  ∃ i, x = .corrupt i ∧ #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g ∧ fallen T N F g' = insert i (fallen T N F g)
theorem answer_falls (x : Move (scheme F T N)) (g : Config (scheme F T N)) :
    Leaves (fun r => Falls x g r.2 ∧ r.2.log.pub = g.log.pub) ((model F T N).answer x g) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact fun _ => ⟨.inl rfl, rfl⟩
  · rw [Model.answer]
    split_ifs
    · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun y _ => ⟨.inl ?_, rfl⟩
      ext j
      simp only [mem_fallen, Log.Corrupt, Log.add, List.mem_cons, reduceCtorEq, false_or]
    · exact ⟨.inl rfl, rfl⟩
  · rw [Model.answer]
    split_ifs with c
    · exact ⟨.inr ⟨i, rfl, c.1, mt mem_fallen.1 c.2, fallen_corrupt g i⟩, rfl⟩
    · exact ⟨.inl rfl, rfl⟩
  · exact x.elim
theorem leaves_onQuery {α : Type} {P : α → Prop} {p : Prog Query Query.Ans α} (hp : Leaves P p) : Leaves P (onQuery p) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact fun b => ih b (hp b)
theorem signing_falls {x : Move (scheme F T N)} {u : Config (scheme F T N) × List Entry} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) (signing T N F x u) t).support) : Falls x u.1 r.1.2.1 ∧ r.1.2.1.log.pub = u.1.log.pub := by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  exact lawWith_leaves (leaves_onQuery (answer_falls x u.1)) t y hy

/-! ## One answer of a run on fixed draws -/
variable {w : Held} {K : Party × Party → Key}
/-- The state with no shares in it. -/
def emptied (s : Solo) : Solo := { s with held := 0 }
theorem emptied_holding {s : Solo} (e : s.held = 0) (n : Option Names) : emptied (s.holding N h n w) = s := by
  cases s; cases e; rfl
theorem holding_emptied {s : Solo} {n : Option Names} (e : s.held = handed N (others N h) (n.getD 0) w h) :
    (emptied s).holding N h n w = s := by cases s; cases e; rfl
section
variable (n : Option Names) (s : Solo) (u : Config (scheme F T N) × List Entry)
theorem fixed_name (σ : Names) : fixed T N h F w K (.inr σ) (n, s, u) =
    pure ((), if n.isSome then (n, s, u) else (some σ, { s with round := 22 }, u)) := rfl
theorem fixed_move (x : Move (scheme F T N)) : fixed T N h F w K (.inl (.move x)) (n, s, u) = if s.Open T N h F x then
    (fun r => (r.1, n, emptied s, r.2)) <$> signing T N F x u else pure (refusal T N F x, n, emptied s, u) := by
  have e : (s.holding N h n w).Open T N h F x ↔ s.Open T N h F x := by cases x <;> rfl
  simp only [fixed, Solo.answer, e]
  split_ifs
  exacts [Functor.map_map .., rfl]
theorem fixed_stream (z : Stream) : fixed T N h F w K (.inl (.stream z)) (n, s, u) =
    (·, n, emptied s, u) <$> (call (Sum.inr z) : Code _) := rfl
theorem fixed_reply (x : Reply) : fixed T N h F w K (.inl (.reply x)) (n, s, u) =
    (fun y => (y.1, n, emptied y.2, u)) <$> (s.holding N h n w).step T N h (fallen T N F u.1) x := Functor.map_map ..
theorem fixed_list (i : Party) : fixed T N h F w K (.inl (.list i)) (n, s, u) = pure (s.list i, n, emptied s, u) := rfl
theorem fixed_point (i : Party) : fixed T N h F w K (.inl (.point i)) (n, s, u) =
    pure (if i ∈ fallen T N F u.1 then some (s.point i) else none, n, emptied s, u) := rfl
theorem fixed_change (d : Rest) : fixed T N h F w K (.inl (.change d)) (n, s, u) = pure ((), if (s.holding N h n w).Ready N h then
    (n, emptied { s with changed := true }, s.seated T N F K d u.1, u.2) else (n, emptied s, u)) := by
  obtain ⟨g, l⟩ := u
  simp only [fixed, Solo.answer]
  split_ifs <;> rfl
end
variable (T N h F w K) in
/-- How the answer to the call x moves the stage, where t' is the table after it. -/
inductive Moved (n : Option Names) (s : Solo) (u : Config (scheme F T N) × List Entry) (t' : Answers) :
    Solo.Call T N F ⊕ Names → Stage T N F → Prop
  | still (x) : Moved n s u t' x (n, s, u)
  | named (σ) (e : n = none) : Moved n s u t' (.inr σ) (some σ, { s with round := 22 }, u)
  | step (x y) (e : Stepped T N h (fallen T N F u.1) (s.holding N h n w) x t' y) : Moved n s u t' (.inl (.reply x)) (n, emptied y.2, u)
  | sign (x u') (o : s.Open T N h F x) (e : Falls x u.1 u'.1) (p : u'.1.log.pub = u.1.log.pub) :
      Moved n s u t' (.inl (.move x)) (n, s, u')
  | change (d) (e : (s.holding N h n w).Ready N h) :
      Moved n s u t' (.inl (.change d)) (n, { s with changed := true }, s.seated T N F K d u.1, u.2)
/-- Each answer on a stage with no shares in it has one of these forms. -/
theorem moved {x : Solo.Call T N F ⊕ Names} {u : Stage T N F × Answers} (e : u.1.2.1.held = 0) {r}
    (hr : r ∈ (served T N h F w K x u).support) :
    Moved T N h F w K u.1.1 u.1.2.1 u.1.2.2 r.2.2 x r.2.1 ∧ Grows u.2 r.2.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ⟨?_, grows_law _ _ y hy⟩
  obtain ⟨⟨n, s, u⟩, t⟩ := u
  have same : emptied s = s := by cases s; cases e; rfl
  dsimp only at hy ⊢
  rcases x with (x | z | x | i | i | d) | σ
  · rw [fixed_move, same] at hy
    split_ifs at hy with o
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      exact .sign x _ o (signing_falls hz).1 (signing_falls hz).2
    · rw [mem_lawWith_pure.1 hy]; exact .still _
  · rw [fixed_stream, same] at hy
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
    exact .still _
  · rw [fixed_reply] at hy
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact .step x _ (stepped hz)
  · rw [fixed_list, same] at hy; rw [mem_lawWith_pure.1 hy]; exact .still _
  · rw [fixed_point, same] at hy; rw [mem_lawWith_pure.1 hy]; exact .still _
  · rw [fixed_change, same] at hy
    rw [mem_lawWith_pure.1 hy]
    split_ifs with c
    · have : emptied { s with changed := true } = { s with changed := true } := by cases s; cases e; rfl
      rw [this]; exact .change d c
    · exact .still _
  · rw [fixed_name] at hy
    rw [mem_lawWith_pure.1 hy]
    cases n with
    | none => exact .named σ rfl
    | some _ => exact .still _
end Graupel.Adaptive.Keygen.One
