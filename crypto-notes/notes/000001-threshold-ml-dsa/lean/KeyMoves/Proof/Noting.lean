import KeyMoves.Proof.Plain

/-! # The course of an environment on one table is a fixed list of acts -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {α β σ σ' : Type}

def Hosts (h : Act T → σ → Tab T (Reply T × σ)) : Prop := ∀ x s, NoDraw (h x s)

theorem tabVal_map (t : Pos T → Val T) (f : α → β) (p : Tab T α) : tabVal t (f <$> p) = (tabVal t p).map f := by
  show tabVal t (p.bind fun a => .ret (f a)) = _
  rw [tabVal_bind]; cases tabVal t p <;> rfl
theorem Plain.tabVal_run (t : Pos T → Val T) {c : Code T α} (h : Plain c) : tabVal t c.run = some (val t c) := by
  obtain ⟨a, e⟩ := tabVal_some t h
  simp [val, e]
/-- What a step gives as a host. -/
theorem tabVal_host (t : Pos T → Val T) (logs : σ → Logs T) {f : Act T → σ → Code T (List (Val T) × σ)} {x s} (h : Plain (f x s)) :
    tabVal t (host logs f x s) = some ((val t (f x s)).elim (none, s) fun r => (some (r.1, logs r.2), r.2)) := by
  rw [host, tabVal_map, h.tabVal_run]; rfl
theorem real_hosts (D : Design T) (C : Picks T) (k : ℕ → T.V) : Hosts (real D C k) := fun x s => noDraw_map _ (plain_step D C k s x)
theorem mid_hosts (D : Design T) (C : Picks T) (k k₀ : ℕ → T.V) (own : Bool) : Hosts (mid D C k k₀ own) :=
  fun x z => noDraw_map _ (plain_midStep D C k k₀ own x z)
theorem stateAfter_real (D : Design T) (C : Picks T) (k : ℕ → T.V) (t) (xs : List (Act T)) : stateAfter (real D C k) {} t xs = after D C k t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [stateAfter, after, ih, real, tabVal_host t _ (plain_step ..)]
    cases val t (step D C k x (after D C k t xs)) <;> rfl
theorem ends_pure {P : α → Prop} {a : α} (h : P a) : ∀ r, Can (pure a : Code T α) r → P r := fun _ e => (can_pure ..).1 e ▸ h
theorem ends_bind {P : β → Prop} {c : Code T α} {f : α → Code T β} (h : ∀ a r, Can (f a) r → P r) : ∀ r, Can (c >>= f) r → P r :=
  fun r e => let ⟨a, _, e⟩ := (can_bind ..).1 e; h a r e
theorem ends_map {P : β → Prop} {c : Code T α} {f : α → β} (h : ∀ a, Can c a → P (f a)) : ∀ r, Can (f <$> c) r → P r :=
  fun _ e => let ⟨a, ha, e⟩ := (can_map ..).1 e; e ▸ h a ha
/-- The places take the same step in the worlds between, and the reads of the signer change no state of a place. -/
theorem midStep_state (D : Design T) (C : Picks T) (k k₀ : ℕ → T.V) (own : Bool) (t) (x : Act T) (z : State T × Named T) :
    ((val t (midStep D C k k₀ own x z)).map (·.2.1)).getD z.1 = ((val t (step D C k₀ x z.1)).map (·.2)).getD z.1 := by
  have same (h : ∀ r, Can (midStep D C k k₀ own x z) r → r.2.1 = z.1) (h' : ∀ r, Can (step D C k₀ x z.1) r → r.2 = z.1) :
      ((val t (midStep D C k k₀ own x z)).map (·.2.1)).getD z.1 = ((val t (step D C k₀ x z.1)).map (·.2)).getD z.1 := by
    rcases e : val t (midStep D C k k₀ own x z) with _ | r <;> rcases e' : val t (step D C k₀ x z.1) with _ | r' <;>
      simp only [Option.map, Option.getD]
    exacts [(h' _ (.of_val e')).symm, h _ (.of_val e), (h _ (.of_val e)).trans (h' _ (.of_val e')).symm]
  cases x
  case point | piece | stream | link =>
    refine same ?_ ?_ <;> simp only [midStep, idealStep, step] <;>
      repeat' first | exact ends_pure rfl | with_reducible refine ends_map ?_ | with_reducible refine ends_bind fun _ => ?_ | split
  all_goals simp only [midStep, val_map, Option.map_map]; rfl
theorem stateAfter_mid (D : Design T) (C : Picks T) (k k₀ : ℕ → T.V) (own : Bool) (t) (xs : List (Act T)) :
    (stateAfter (mid D C k k₀ own) ({}, {}) t xs).1 = after D C k₀ t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [stateAfter, after, ← ih, ← midStep_state D C k k₀ own]
    generalize stateAfter (mid D C k k₀ own) ({}, {}) t xs = z
    rw [mid, tabVal_host t _ (plain_midStep ..)]
    cases val t (midStep D C k k₀ own x z) <;> rfl

variable {h : Act T → σ → Tab T (Reply T × σ)} {h' : Act T → σ' → Tab T (Reply T × σ')}
theorem serve_noDraw {h : Act T → σ → Tab T (Reply T × σ)} (hh : Hosts h) {A : Environment T α} (hA : NoDraw A) (s : σ) (l : List (Act T × σ)) :
    NoDraw (A.serve (noting h) (s, l)) := by
  induction A generalizing s l with
  | ret a => trivial
  | draw p f ih => exact hA.elim
  | ask x f ih => exact noDraw_bind (noDraw_map _ (hh x s)) fun r => ih r.1 (hA _) r.2.1 r.2.2
theorem tabVal_noting (t : Pos T → Val T) (x : Act T) (f : Reply T → Environment T α) (s : σ) (l : List (Act T × σ)) :
    tabVal t (Prog.serve (noting h) (.ask x f : Environment T α) (s, l)) =
      (tabVal t (h x s)).bind fun r => tabVal t ((f r.1).serve (noting h) (r.2, (x, s) :: l)) := by
  rw [Prog.serve, tabVal_bind, noting, tabVal_map]; cases tabVal t (h x s) <;> rfl
theorem serve_noting (A : Environment T α) (s : σ) (l : List (Act T × σ)) :
    A.serve h s = (fun b => (b.1, b.2.1)) <$> A.serve (noting h) (s, l) := by
  induction A generalizing s l with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s l)
  | ask x f ih =>
    show (h x s >>= fun r => (f r.1).serve h r.2) = _ <$> (noting h x (s, l) >>= fun r => (f r.1).serve (noting h) r.2)
    simp only [noting, map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih _ _ _)
@[simp] theorem history_acts (s : σ) (t) (xs : List (Act T)) : (history h s t xs).map (·.1) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [history, ih]
theorem noting_grows {A : Environment T α} {s t a s₁ l l₀} (e : tabVal t (A.serve (noting h) (s, l₀)) = some (a, s₁, l)) : l₀ <:+ l := by
  induction A generalizing s l₀ with
  | ret a => cases e; exact List.suffix_rfl
  | draw p f ih => cases e
  | ask x f ih =>
    rw [tabVal_noting, Option.bind_eq_some_iff] at e
    obtain ⟨r, -, e⟩ := e
    exact (List.suffix_cons _ _).trans (ih _ e)
/-- One more act from the state after `ys`. -/
theorem noting_next {x : Act T} {f : Reply T → Environment T α} {s t ys r} (e : tabVal t (h x (stateAfter h s t ys)) = some r) :
    tabVal t (Prog.serve (noting h) (.ask x f : Environment T α) (stateAfter h s t ys, history h s t ys)) =
      tabVal t ((f r.1).serve (noting h) (stateAfter h s t (x :: ys), history h s t (x :: ys))) := by
  rw [tabVal_noting, e, stateAfter, e]; rfl
theorem noting_ask {x : Act T} {f : Reply T → Environment T α} {s t ys b}
    (e : tabVal t (Prog.serve (noting h) (.ask x f : Environment T α) (stateAfter h s t ys, history h s t ys)) = some b) :
    ∃ r, tabVal t (h x (stateAfter h s t ys)) = some r ∧
      tabVal t ((f r.1).serve (noting h) (stateAfter h s t (x :: ys), history h s t (x :: ys))) = some b := by
  obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 ((tabVal_noting ..).symm.trans e)
  exact ⟨r, hr, (noting_next hr).symm.trans e⟩

/-- What a course on one table is, and that equal replies give equal courses. -/
theorem noting_state {h : Act T → σ → Tab T (Reply T × σ)} (_hh : Hosts h) {A : Environment T α} {s t a s₁ l}
    (e : tabVal t (A.serve (noting h) (s, [])) = some (a, s₁, l)) : s₁ = stateAfter h s t (l.map (·.1)) ∧ l = history h s t (l.map (·.1)) := by
  suffices ∀ ys, tabVal t (A.serve (noting h) (stateAfter h s t ys, history h s t ys)) = some (a, s₁, l) →
    s₁ = stateAfter h s t (l.map (·.1)) ∧ l = history h s t (l.map (·.1)) from this [] e
  clear e
  induction A with
  | ret a => intro ys e; cases e; simp
  | draw p f ih => intro ys e; cases e
  | ask x f ih => intro ys e; obtain ⟨r, -, e⟩ := noting_ask e; exact ih _ _ e
theorem noting_calls {h : Act T → σ → Tab T (Reply T × σ)} {A : Environment T α} {s t a s₁ l} {m : Act T → Bool} {q : ℕ} (hq : Law.Calls m A q)
    (e : tabVal t (A.serve (noting h) (s, [])) = some (a, s₁, l)) : (l.map (·.1)).countP m ≤ q := by
  suffices ∀ l₀, tabVal t (A.serve (noting h) (s, l₀)) = some (a, s₁, l) → (l.map (·.1)).countP m ≤ (l₀.map (·.1)).countP m + q by
    simpa using this [] e
  clear e
  induction A generalizing s q with
  | ret a => intro l₀ e; cases e; simp
  | draw p f ih => intro l₀ e; cases e
  | ask x f ih =>
    intro l₀ e
    rw [tabVal_noting, Option.bind_eq_some_iff] at e
    obtain ⟨r, -, e⟩ := e
    have := ih _ (hq.2 _) _ e
    have h1 := hq.1
    simp only [List.map_cons, List.countP_cons] at this
    cases hx : m x <;> simp only [hx, Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false] at this h1 <;> omega
theorem replies_length (s : σ) (t) (xs : List (Act T)) : (replies h s t xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [replies, ih]
theorem replies_suffix {s s' t t' xs ys} (hr : replies h' s' t' xs = replies h s t xs) (hy : ys <:+ xs) : replies h' s' t' ys = replies h s t ys := by
  obtain ⟨l, rfl⟩ := hy
  induction l with
  | nil => exact hr
  | cons x l ih => exact ih (List.cons.inj hr).2
theorem suffix_of_history {s t} {xs ys : List (Act T)} (e : history h s t ys <:+ history h s t xs) : ys <:+ xs := by
  simpa using e.map (·.1)
theorem follow {h : Act T → σ → Tab T (Reply T × σ)} {h' : Act T → σ' → Tab T (Reply T × σ')} (_hh : Hosts h) (hh' : Hosts h') {A : Environment T α}
    {s s' t t' a s₁ xs} (e : tabVal t (A.serve (noting h) (s, [])) = some (a, s₁, history h s t xs)) (hr : replies h' s' t' xs = replies h s t xs) :
    tabVal t' (A.serve (noting h') (s', [])) = some (a, stateAfter h' s' t' xs, history h' s' t' xs) := by
  suffices ∀ ys, tabVal t (A.serve (noting h) (stateAfter h s t ys, history h s t ys)) = some (a, s₁, history h s t xs) →
    tabVal t' (A.serve (noting h') (stateAfter h' s' t' ys, history h' s' t' ys)) = some (a, stateAfter h' s' t' xs, history h' s' t' xs) from this [] e
  clear e
  induction A with
  | ret a =>
    intro ys e
    simp only [Prog.serve, tabVal, Option.some.injEq, Prod.mk.injEq] at e
    obtain rfl : ys = xs := by simpa using congrArg (List.map (·.1)) e.2.2
    rw [← e.1]; rfl
  | draw p f ih => intro ys e; cases e
  | ask x f ih =>
    intro ys e
    obtain ⟨r, hx, e⟩ := noting_ask e
    obtain ⟨r', hx'⟩ := tabVal_some t' (hh' x (stateAfter h' s' t' ys))
    have : r'.1 = r.1 := by
      simpa [replies, hx, hx'] using (List.cons.inj (replies_suffix hr (suffix_of_history (noting_grows e)))).1
    rw [noting_next hx', this]
    exact ih _ _ e

/-- The environment that stops before its marked call number `q` (from 0), and gives this call. -/
def upTo (m : Act T → Bool) : Environment T α → ℕ → Environment T (Option (Act T))
  | .ret _, _ => .ret none
  | .draw p f, q => .draw p fun b => upTo m (f b) q
  | .ask x f, q => if m x then (match q with | 0 => .ret (some x) | q + 1 => .ask x fun r => upTo m (f r) q) else .ask x fun r => upTo m (f r) q
theorem upTo_ask (m : Act T → Bool) (x : Act T) (f : Reply T → Environment T α) (q : ℕ) : upTo m (.ask x f) q =
    if m x then (match q with | 0 => .ret (some x) | q + 1 => .ask x fun r => upTo m (f r) q) else .ask x fun r => upTo m (f r) q := by
  rw [upTo.eq_def]
theorem upTo_noDraw (m : Act T → Bool) {A : Environment T α} (hA : NoDraw A) (q : ℕ) : NoDraw (upTo m A q) := by
  induction A generalizing q with
  | ret a => trivial
  | draw p f ih => exact hA.elim
  | ask x f ih =>
    rw [upTo_ask]; split
    · cases q
      · trivial
      · exact fun r => ih r (hA r) _
    · exact fun r => ih r (hA r) _
theorem upTo_val {h : Act T → σ → Tab T (Reply T × σ)} (_hh : Hosts h) {A : Environment T α} {s t a s₁} {m : Act T → Bool} {later xs : List (Act T)} {x}
    (e : tabVal t (A.serve (noting h) (s, [])) = some (a, s₁, history h s t (later ++ x :: xs))) (hx : m x = true) :
    tabVal t ((upTo m A (xs.countP m)).serve (noting h) (s, [])) = some (some x, stateAfter h s t xs, history h s t xs) := by
  suffices ∀ ys mid, xs = mid ++ ys →
      tabVal t (A.serve (noting h) (stateAfter h s t ys, history h s t ys)) = some (a, s₁, history h s t (later ++ x :: xs)) →
      tabVal t ((upTo m A (mid.countP m)).serve (noting h) (stateAfter h s t ys, history h s t ys)) =
        some (some x, stateAfter h s t xs, history h s t xs) from this [] xs (by simp) e
  clear e
  induction A with
  | ret a =>
    intro ys mid hxs e
    simp only [Prog.serve, tabVal, Option.some.injEq, Prod.mk.injEq] at e
    have := congrArg (fun l => (l.map (·.1)).length) e.2.2
    simp [hxs] at this; omega
  | draw p f ih => intro ys mid _ e; cases e
  | ask y f ih =>
    intro ys mid hxs e
    obtain ⟨r, hy, e⟩ := noting_ask e
    have suf := suffix_of_history (noting_grows e)
    rcases mid.eq_nil_or_concat with rfl | ⟨mid, y', rfl⟩
    · obtain rfl : xs = ys := hxs
      obtain rfl : y = x := by
        have := (List.suffix_of_suffix_length_le suf (List.suffix_append later _) (by simp)).eq_of_length (by simp)
        exact (List.cons.inj this).1
      simp only [upTo_ask, hx, List.countP_nil, if_true]; rfl
    · obtain rfl : y = y' := by
        have h2 : y' :: ys <:+ later ++ x :: xs := ⟨later ++ x :: mid, by simp [hxs]⟩
        have := (List.suffix_of_suffix_length_le suf h2 (by simp)).eq_of_length (by simp)
        exact (List.cons.inj this).1
      have := ih r.1 (y :: ys) mid (by simp [hxs]) e
      cases hm : m y <;> simp only [upTo_ask, hm, List.concat_eq_append, List.countP_append, List.countP_singleton, if_true, Bool.false_eq_true, if_false,
        add_zero] <;> rw [noting_next hy, this]

end KeyMoves
