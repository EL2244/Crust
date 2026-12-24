import KeyMoves.Witness.EchoPlay
import KeyMoves.Proof.StepsBase
import KeyMoves.Proof.Noting

/-! # Disclosure after the echo of round 6: rounds of acts on any table, in both worlds -/
namespace KeyMoves.Witness.Echo
open Finset Function Common
variable {σ α β : Type} {h : Act T₀ → σ → Tab T₀ (Reply T₀ × σ)} {view : σ → State T₀} {t : Pos T₀ → Val T₀}

/-- The acts of the play. They read no key. -/
def inPlay : Act T₀ → Bool
  | .deal .. | .bind .. | .openCoin .. | .combine .. | .commit .. | .openShare .. | .disclose .. | .look .. => true
  | _ => false
abbrev next (x : Act T₀) (st : State T₀) : Step T₀ := lateStep T₀ D₂ (picks D₂) 0 x st
/-- The host takes the steps of the places on these acts. -/
def Follows (h : Act T₀ → σ → Tab T₀ (Reply T₀ × σ)) (view : σ → State T₀) (t : Pos T₀ → Val T₀) : Prop :=
  ∀ x s o st', inPlay x → val t (next x (view s)) = some (o, st') → ∃ lg s', tabVal t (h x s) = some (some (o, lg), s') ∧ view s' = st'
theorem run_of_val {c : Code T₀ α} {a} (e : val t c = some a) : tabVal t c.run = some (some a) := Option.join_eq_some_iff.1 e
theorem host_val {logs : σ → Logs T₀} {f : Act T₀ → σ → Code T₀ (List (Val T₀) × σ)} {x s r} (e : val t (f x s) = some r) :
    tabVal t (host logs f x s) = some (some (r.1, logs r.2), r.2) := by rw [host, tabVal_map, run_of_val e]; rfl
theorem follows_real : Follows (world (lateStep T₀ D₂ (picks D₂))) (·.1) t := fun x s o st' hx e => by
  refine ⟨st'.logs, (st', s.2), ?_, rfl⟩
  cases x <;> first | cases hx; done | skip
  all_goals exact (tabVal_map ..).trans (congrArg (Option.map _) (host_val (f := lateStep T₀ D₂ (picks D₂) s.2) (s := s.1) (r := (o, st')) e))
theorem follows_ideal : Follows (idealIn D₂ (picks D₂) (lateStep T₀ D₂ (picks D₂))) (·.1.1) t := fun x s o st' hx e => by
  refine ⟨st'.logs, ((st', s.1.2), s.2), ?_, rfl⟩
  cases x <;> first | cases hx; done | skip
  all_goals exact (tabVal_map ..).trans (congrArg (Option.map _) (host_val (r := (o, st', s.1.2)) ((val_map ..).trans (congrArg (Option.map _) e))))

/-- The environment ends with a result and a state that meet `Q`. -/
def Ends (h : Act T₀ → σ → Tab T₀ (Reply T₀ × σ)) (t : Pos T₀ → Val T₀) (A : Environment T₀ α) (s : σ) (Q : α → σ → Prop) : Prop :=
  ∃ r ∈ tabVal t (A.serve h s), Q r.1 r.2
theorem serve_bind (A : Environment T₀ α) (f : α → Environment T₀ β) (s : σ) :
    tabVal t ((A >>= f).serve h s) = (tabVal t (A.serve h s)).bind fun r => tabVal t ((f r.1).serve h r.2) := by
  induction A generalizing s with
  | ret a => rfl
  | draw p k ih => rfl
  | ask x k ih =>
    refine (tabVal_bind ..).trans (Eq.trans ?_ (congrArg (Option.bind · _) (tabVal_bind ..).symm))
    cases tabVal t (h x s) with
    | none => rfl
    | some r => exact ih ..
theorem Ends.bind {A : Environment T₀ α} {f : α → Environment T₀ β} {s P Q} (a : Ends h t A s P) (b : ∀ x s', P x s' → Ends h t (f x) s' Q) :
    Ends h t (A >>= f) s Q := by
  obtain ⟨r, e, p⟩ := a
  obtain ⟨r', e', q⟩ := b _ _ p
  exact ⟨r', by rw [Option.mem_def, serve_bind, e]; exact e', q⟩
theorem Ends.pure {a : α} {s} {Q : α → σ → Prop} (q : Q a s) : Ends h t (pure a) s Q := ⟨(a, s), rfl, q⟩
theorem Ends.imp {A : Environment T₀ α} {s} {P Q : α → σ → Prop} (a : Ends h t A s P) (b : ∀ x s', P x s' → Q x s') : Ends h t A s Q :=
  let ⟨r, e, p⟩ := a; ⟨r, e, b _ _ p⟩
theorem Ends.map {A : Environment T₀ α} {f : α → β} {s} {Q : β → σ → Prop} (a : Ends h t A s fun x => Q (f x)) : Ends h t (f <$> A) s Q :=
  a.bind (f := fun x => Pure.pure (f x)) fun _ _ q => .pure q
theorem Follows.say (H : Follows h view t) {x s o st'} (hx : inPlay x) (e : val t (next x (view s)) = some (o, st')) :
    Ends h t (say x) s fun a s' => a = o ∧ view s' = st' := by
  obtain ⟨lg, s', e, v⟩ := H x s o st' hx e
  exact ⟨(o, s'), (tabVal_bind ..).trans (by rw [e]; rfl), rfl, v⟩
/-- Reads under a known key keep the state. -/
theorem Follows.looks (H : Follows h view t) {key s} (k : (view s).Knows D₂ key) (ws : List (Word T₀)) (hw : ∀ w ∈ ws, ∀ g, w ≠ .weights g) :
    Ends h t (looks key ws) s fun a s' => a = ws.map (fun w => t (some key, D₂.H w)) ∧ view s' = view s := by
  refine Ends.map ?_
  induction ws generalizing s with
  | nil => exact .pure ⟨rfl, rfl⟩
  | cons w ws ih =>
    rw [List.mapM_cons]
    refine (H.say (o := [t (some key, D₂.H w)]) (st' := view s) rfl ?_).bind fun a s' ⟨ea, es⟩ =>
      (ih (es ▸ k) fun w hw' => hw w (.tail _ hw')).bind fun b s'' ⟨eb, es'⟩ => .pure ⟨by simp [ea, eb], es'.trans es⟩
    simp only [next, lateStep, step, val_bind, val_guard, val_read, Option.bind_some, val_pure]
    rw [if_pos ⟨k, by have := hw w (.head _); cases w <;> first | rfl | exact absurd rfl (this _)⟩]; rfl

/-- The logs hold these tags and salts, and no key was shown. -/
structure Logged (st : State T₀) (ts : List (Key T₀ × Word T₀)) (bs : List (Key T₀)) : Prop where
  (tags : ∀ y ∈ ts, (y.1, D₂.H y.2) ∈ st.logs.tags) (salts : bs ⊆ st.bound.map Prod.fst) (shown : st.logs.shown = [])
/-- The four honest roles hold runs that meet `P`. -/
def Held (st : State T₀) (P : Role → Run T₀ → Prop) : Prop := ∀ j ∈ four, ∃ r, st.Live D₂ (pl j) 0 r ∧ P j r
/-- One role has taken a step to the run `r`, with new tags and salts. -/
structure Moved (st : State T₀) (j : Role) (r : Run T₀) (ts : List (Key T₀ × Word T₀)) (bs : List (Key T₀)) (st' : State T₀) : Prop where
  place : st'.place = (st.putRun (pl j) 0 (some r)).place
  tags : st'.logs.tags = st.logs.tags ++ ts.map fun y => (y.1, D₂.H y.2)
  salts : st'.bound.map Prod.fst = st.bound.map Prod.fst ++ bs
  shown : st'.logs.shown = st.logs.shown
theorem pl_inj : ∀ i ∈ four, ∀ j ∈ four, pl i = pl j → i = j := by decide
theorem Moved.live {st st' : State T₀} {i j r r' ts bs} (m : Moved st j r' ts bs st') (a : st.Live D₂ (pl i) 0 r) :
    st'.Live D₂ (pl i) 0 (if pl i = pl j then r' else r) := by
  obtain ⟨⟨K, u, s⟩, run⟩ := a
  refine ⟨⟨K, u, s.named, ?_, ?_⟩, ?_⟩ <;> rw [m.place, State.putRun_place] <;> split <;> rename_i e
  exacts [e ▸ s.gone, s.gone, e ▸ s.seat, s.seat, by simp, run]
/-- One act for each role of a list. -/
theorem Follows.round (H : Follows h view t) {P Q : Role → Run T₀ → Prop} {ts bs} {x : Role → Act T₀} {o : Role → List (Val T₀)}
    {T : Role → List (Key T₀ × Word T₀)} {B : Role → List (Key T₀)} (l : List Role) (sub : l ⊆ four) (nd : l.Nodup) (hx : ∀ j, inPlay (x j))
    (go : ∀ j ∈ l, ∀ st r, st.Live D₂ (pl j) 0 r → P j r → Logged st ts bs → ∃ st' r', val t (next (x j) st) = some (o j, st') ∧ Moved st j r' (T j) (B j) st' ∧ Q j r')
    {s} (held : Held (view s) P) {ts' bs'} (log : Logged (view s) (ts ++ ts') (bs ++ bs')) :
    Ends h t (round l x) s fun a s' => a = l.map o ∧ Held (view s') (fun j r => if j ∈ l then Q j r else P j r) ∧
      Logged (view s') (ts ++ ts' ++ l.flatMap T) (bs ++ bs' ++ l.flatMap B) := by
  induction l generalizing s P ts' bs' with
  | nil => exact .pure ⟨rfl, by simpa using held, by simpa using log⟩
  | cons j l ih =>
    obtain ⟨r, live, p⟩ := held j (sub (.head _))
    obtain ⟨st', r', e, m, q⟩ := go j (.head _) _ r live p ⟨fun y hy => log.tags y (by simp [hy]), fun y hy => log.salts (by simp [hy]), log.shown⟩
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    rw [Echo.round, List.mapM_cons]
    refine (H.say (hx j) e).bind fun a s' ⟨ea, es⟩ => (ih (P := fun i r => if i = j then Q i r else P i r) (ts' := ts' ++ T j) (bs' := bs' ++ B j)
      (fun i hi => sub (.tail _ hi)) nd (fun i hi st r a b => go i (.tail _ hi) st r a (by rwa [if_neg (by rintro rfl; exact hj hi)] at b)) ?_ ?_).bind
        fun b s'' ⟨eb, held', log'⟩ => .pure ⟨by simp [ea, eb], fun i hi => (held' i hi).imp fun r ⟨a, c⟩ => ⟨a, ?_⟩, by simpa using log'⟩
    · intro i hi
      obtain ⟨r₁, a, b⟩ := held i hi
      refine ⟨_, es ▸ m.live a, ?_⟩
      by_cases e : i = j
      · simpa [e] using q
      · simpa only [if_neg e, if_neg fun c => e (pl_inj i hi j (sub (.head _)) c)] using b
    · rw [es]
      refine ⟨fun y hy => ?_, fun y hy => ?_, m.shown.trans log.shown⟩
      · rw [m.tags]; rw [← List.append_assoc] at hy
        exact List.mem_append.2 ((List.mem_append.1 hy).imp (log.tags y) (List.mem_map_of_mem (f := fun y : Key T₀ × Word T₀ => (y.1, D₂.H y.2))))
      · rw [m.salts]; rw [← List.append_assoc] at hy
        exact List.mem_append.2 ((List.mem_append.1 hy).imp (fun c => log.salts c) id)
    · by_cases e : i = j
      · subst e; simpa [hj] using c
      · simpa [e] using c

end KeyMoves.Witness.Echo
