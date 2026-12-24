import MoulinMajority.Sealed.Adaptive.Keys.Witness.SignsStep
import MoulinMajority.Sealed.Adaptive.Witness.Falls
/-! # The network for batches runs alike on stored shares -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure calls_add)
open MoulinMajority.Adaptive.Sessions hiding Given
variable {G : Setup} {α β : Type} {o : Tables G} {W : Gear G} {i : Party G} {key : KeyInfo} {full : Prop}

/-! ## The programs of the network -/
/-- Calls read no run key of the identifier 0, each start is that of the batch, and commands come only if full holds. -/
def Fit' (key : KeyInfo) (full : Prop) : Threshold.Move (Sealed.layered (formOf W)) → Prop
  | .oracle z => Shared' z | .step _ _ x => Starts key x ∧ (x.isLeft → full) | _ => True
/-- All moves are fit, and the program does not read what a fall shows. -/
def Plays (key : KeyInfo) (full : Prop) : Sealed.Witness.Net (formOf W) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Plays key full (k b)
  | .ask x k => Fit' key full x ∧ (∀ y, Plays key full (k y)) ∧ ((∃ i, x = .corrupt i) → ∀ y y', k y = k y')
theorem Plays.bind {p : Sealed.Witness.Net (formOf W) α} {f : α → Sealed.Witness.Net (formOf W) β} (h : Plays key full p) (h' : ∀ a, Plays key full (f a)) : Plays key full (p >>= f) := by
  show Plays key full (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2.1 y), fun u y y' => congrArg (·.bind f) (h.2.2 u y y')⟩
theorem plays_each {n} {f : Fin n → Sealed.Witness.Net (formOf W) α} (h : ∀ c, Plays key full (f c)) : Plays key full (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun _ => h _).bind fun _ => trivial
theorem plays_tell {run x} (h : Starts key x) (h' : x.isLeft → full) : Plays key full (Sealed.Witness.tell (formOf W) i run x) := ⟨⟨h, h'⟩, fun _ => trivial, nofun⟩
theorem plays_point {x} (h : Shared' (.inr x)) : Plays key full (Sealed.Witness.point (formOf W) x) := ⟨h, fun _ => trivial, nofun⟩
theorem plays_hashing (p : Moulin.Proof.Box.X α) : Plays key full (Sealed.Witness.hashing (formOf W) p) := by
  unfold Sealed.Witness.hashing
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih, nofun⟩
theorem plays_turn (c : Sealed.Witness.Course G Unit) (s x n) :
    Plays c.key (n ≠ 0) (Sealed.Witness.before (formOf W) s n >>= fun _ => Sealed.Witness.turn (formOf W) c x n) := by
  have all (y) : Plays c.key (n ≠ 0) (Sealed.Witness.toAll (formOf W) y) := plays_each fun _ => plays_tell trivial nofun
  have tell {i run} (y) (h : Starts c.key (.inr y)) : Plays c.key (n ≠ 0) (discard (Sealed.Witness.tell (formOf W) i run (.inr y))) := (plays_tell h nofun).bind fun _ => trivial
  have fall (i) : Plays c.key (n ≠ 0) (discard (Sealed.Witness.fall (formOf W) i)) := ⟨trivial, fun _ => trivial, fun _ _ _ => rfl⟩
  refine (plays_each fun i => ?_).bind fun _ => ?_
  · dsimp only
    repeat' first | trivial | exact fall _ | exact tell _ trivial | refine Plays.bind ?_ fun _ => ?_ | split
  unfold Sealed.Witness.turn
  split_ifs with h0
  · exact (plays_each fun _ => by exact plays_tell rfl nofun).bind fun _ => trivial
  · exact Plays.bind (by exact plays_point trivial) fun _ => Plays.bind (by exact plays_point trivial) fun _ => Plays.bind (by exact plays_point trivial) fun _ => (all _).bind fun _ => trivial
  · refine (plays_each fun i => ?_).bind fun _ => (plays_hashing _).bind fun _ => Plays.bind ?_ fun _ => trivial
    · unfold Sealed.Witness.opened; split
      exacts [trivial, Plays.bind (by exact plays_point trivial) fun _ => trivial, trivial]
    · exact (plays_each fun _ => by exact plays_point trivial).bind fun _ => Plays.bind (by exact plays_point trivial) fun _ => (all _).bind fun _ => trivial
  · exact (plays_each fun _ => by exact plays_tell trivial fun _ => h0).bind fun _ => trivial
  all_goals exact (all _).bind fun _ => trivial
theorem plays_turns (c : Sealed.Witness.Course G Unit) (s) : ∀ n, Plays c.key True (Sealed.Witness.turns (formOf W) c s n) := by
  have more {α : Type} {P : Prop} {p : Sealed.Witness.Net (formOf W) α} (h : Plays c.key P p) : Plays c.key True p := by
    induction p with
    | ret a => trivial
    | draw q k ih => exact fun b => ih b (h b)
    | ask x k ih => exact ⟨by cases x <;> first | exact h.1 | exact ⟨h.1.1, fun _ => trivial⟩, fun y => ih y (h.2.1 y), h.2.2⟩
  intro n
  induction n with
  | zero => trivial
  | succ n ih => exact ih.bind fun x => more (plays_turn c s x n)
/-- A count that no fit move raises stays 0. -/
theorem Plays.calls {c : Threshold.Move (layered W) → Bool} (q : ∀ y, c (.oracle y) = false) (f : ∀ i, c (.corrupt i) = false)
    (s : ∀ i run x, Starts key x → c (.step i run (x.map id shifted)) = false) {p : Sealed.Witness.Net (formOf W) α} (h : Plays key full p) : Law.Calls c (p.via (relayed W)) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih =>
    refine calls_add (p := relayed W x) (n := 0) (m := 0) ?_ fun y => ih y (h.2.1 y)
    cases x with
    | oracle z => exact calls_look q _
    | ideal _ x => exact x.elim
    | step i run x => exact ⟨by rw [s i run x h.1.1]; rfl, fun _ => trivial⟩
    | corrupt i => exact ⟨by rw [f]; rfl, fun _ => trivial⟩
theorem relayed_moves {p : Sealed.Witness.Net (formOf W) α} {n} (h : Law.Calls (!·.isOracle) p n) : Law.Calls (!·.isOracle) (p.via (relayed W)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => cases x <;> first | exact (‹Empty›).elim | exact ⟨h.1, fun y => ih _ (h.2 _)⟩

/-! ## The two games side by side -/
variable (key) (v : Party G → Vals) (κ : Party G → Ring G) (K : Party G × Party G → Dig) (st : Party G → Store G) (z₀ : Both W) in
/-- The machines for batches are twins of the machines here, after the state z₀. Machines that had fallen in z₀ take no step in the game here. -/
structure Side (z : Sealed.Witness.Both (formOf W)) (z' : Both W) : Prop where
  taken : ∀ i, z.w.log.Corrupt i ↔ (z.d i).isSome
  taken' : z'.Taken
  corrupt : ∀ i, z'.w.log.Corrupt i ↔ z.w.log.Corrupt i ∨ z₀.w.log.Corrupt i
  held : ∀ i, Twins i key (v i) (κ i) (fun j => K (pairOf i j)) (st i) (z.held i) (z'.held i)
  state : ∀ i, if z₀.w.log.Corrupt i then z'.w.state i = z₀.w.state i else Twins i key (v i) (κ i) (fun j => K (pairOf i j)) (st i) (z.w.state i) (z'.w.state i)
  steps : ∀ i run x y l, .step i run x y l ∈ z'.w.log.events ↔ .step i run x y l ∈ z₀.w.log.events ∨
    ¬ z₀.w.log.Corrupt i ∧ ∃ x₁ y₁, .step i run x₁ y₁ l ∈ z.w.log.events ∧ x = x₁.map id shifted ∧ y = said y₁
  ages : ∀ i rid, ¬ z₀.w.log.Corrupt i → ages z'.w.log i rid = Sealed.ages z.w.log i rid ++ ages z₀.w.log i rid
  marks : ∀ i run x y l, .step i run x y l ∈ z.w.log.events → ∀ m ∈ y.2, m.2.1 ≠ 0
variable {v : Party G → Vals} {κ : Party G → Ring G} {K : Party G × Party G → Dig} {st : Party G → Store G} {z₀ z' : Both W} {z : Sealed.Witness.Both (formOf W)}
theorem runs_ask (x : Threshold.Move (layered W)) (k : x.Reply → Net W α) (z : Both W) : runs o (.ask x k) z =
    runs o (k (ran o (acting W x z.d) z.w).1.1) ⟨(ran o (acting W x z.d) z.w).1.2, (ran o (acting W x z.d) z.w).2⟩ := by
  unfold runs; rw [show (Prog.ask x k).serve (acting W) z.d = acting W x z.d >>= fun y => (k y.1).serve (acting W) y.2 from rfl, ran_bind]
theorem runs_ask₁ {o : Sealed.Witness.Tables G} {D : Form G Unit} (x : Threshold.Move (Sealed.layered D)) (k : x.Reply → Sealed.Witness.Net D α) (z : Sealed.Witness.Both D) :
    Sealed.Witness.runs o (.ask x k) z = Sealed.Witness.runs o (k (Sealed.Witness.ran o (Sealed.Witness.acting D x z.d) z.w).1.1)
      ⟨(Sealed.Witness.ran o (Sealed.Witness.acting D x z.d) z.w).1.2, (Sealed.Witness.ran o (Sealed.Witness.acting D x z.d) z.w).2⟩ := by
  unfold Sealed.Witness.runs
  rw [show (Prog.ask x k).serve (Sealed.Witness.acting D) z.d = Sealed.Witness.acting D x z.d >>= fun y => (k y.1).serve (Sealed.Witness.acting D) y.2 from rfl, Sealed.Witness.ran_bind]
/-- The state here after a step with the result y. -/
def Both.next (z : Both W) (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Order G) (y : Said G × Store G × Desk G) : Both W :=
  if (z.d i).isSome then ⟨update z.d i (some y.2), z.w⟩ else ⟨z.d, z.w.log.add (.step i run x y.1 []), update z.w.state i y.2, z.w.shared⟩
theorem step_here (t : z'.Taken) {run x} (h : ¬ z'.w.log.Corrupt i → x.isLeft → ∀ c, ¬ z'.w.log.Started i run c) (k : _ → Net W α) :
    runs o (.ask (.step i run x) k) z' = runs o (k (some ((stepAt W o (z'.held i) i x).1, []))) (z'.next i run x (stepAt W o (z'.held i) i x)) := by
  rw [runs_ask, acting, Both.next, Both.held]
  cases hd : z'.d i with
  | none =>
    have c : ¬ z'.w.log.Corrupt i := fun u => by simpa [hd] using (t i).1 u
    rw [Option.elim_none, ran_ask, answer_step, if_pos ⟨c, h c⟩]; rfl
  | some s => rw [Option.elim_some, ran_map, ran_oracles]; rfl
theorem step_there {o : Sealed.Witness.Tables G} {run x} (h : ¬ (z.d i).isSome → ¬ z.w.log.Corrupt i ∧ (x.isLeft → ∀ c, ¬ z.w.log.Started i run c)) (k : _ → Sealed.Witness.Net (formOf W) α) :
    Sealed.Witness.runs o (.ask (.step i run x) k) z = Sealed.Witness.runs o (k (some ((Sealed.Witness.stepAt (formOf W) o (z.held i) i x).1, []))) (z.after o i run x) := by
  rw [runs_ask₁, Sealed.Witness.acting, Sealed.Witness.Both.after, Sealed.Witness.Both.held]
  cases hd : z.d i with
  | none => rw [Option.elim_none, Sealed.Witness.ran_ask, Sealed.Witness.answer_step, if_pos (h (by simp [hd]))]; rfl
  | some s => rw [Option.elim_some, Sealed.Witness.ran_map, Sealed.Witness.ran_oracles]; rfl
theorem Side.started (h : Side key v κ K st z₀ z z') (mute : ∀ i run c y l, .step i run (.inl c) y l ∉ z₀.w.log.events) (u : ¬ z₀.w.log.Corrupt i) (run c) :
    z'.w.log.Started i run c ↔ z.w.log.Started i run c := by
  refine ⟨fun ⟨y, l, m⟩ => ?_, fun ⟨y, l, m⟩ => ⟨said y, l, (h.steps ..).2 (.inr ⟨u, _, _, m, rfl, rfl⟩)⟩⟩
  rcases (h.steps ..).1 m with m | ⟨-, x | x, y₁, m', e, -⟩
  exacts [(mute _ _ _ _ _ m).elim, by cases e; exact ⟨_, _, m'⟩, nomatch e]
theorem Side.step (h : Side key v κ K st z₀ z z') {o₁ run x} {y' : Said G × Store G × Desk G} (e : y'.1 = said (Sealed.Witness.stepAt (formOf W) o₁ (z.held i) i x).1)
    (tw : Twins i key (v i) (κ i) (fun j => K (pairOf i j)) (st i) ((z.held i).1, (Sealed.Witness.stepAt (formOf W) o₁ (z.held i) i x).2) y'.2)
    (mk : ∀ m ∈ (Sealed.Witness.stepAt (formOf W) o₁ (z.held i) i x).1.2, m.2.1 ≠ 0) : Side key v κ K st z₀ (z.after o₁ i run x) (z'.next i run (x.map id shifted) y') := by
  have held (j) : Twins j key (v j) (κ j) (fun k => K (pairOf j k)) (st j) ((z.after o₁ i run x).held j) ((z'.next i run (x.map id shifted) y').held j) := by
    have : (z'.next i run (x.map id shifted) y').held j = if j = i then y'.2 else z'.held j := by
      unfold Both.next
      by_cases u : j = i
      · subst u; rw [if_pos rfl]; split_ifs with c
        exacts [by simp [Both.held], (held_none (by exact c)).trans (update_self ..)]
      · rw [if_neg u]; split_ifs <;> simp only [Both.held, update_of_ne u]
    rw [this, Sealed.Witness.held_after]; split_ifs with u
    exacts [u ▸ tw, h.held j]
  revert held
  unfold Both.next Sealed.Witness.Both.after
  dsimp only
  generalize Sealed.Witness.stepAt (formOf W) o₁ (z.held i) i x = y at e tw mk
  have tk {γ : Type} {d : Party G → Option γ} (c : (d i).isSome) (a j) : (update d i (some a) j).isSome = (d j).isSome := by
    by_cases u : j = i
    · subst u; simp [c]
    · rw [update_of_ne u]
  have add {S : Scheme (types G Unit) (Sealed.Oracle G) (Sealed.Oracle.Ans G)} {w : Log S} {x y j} : (w.add (.step i run x y [])).Corrupt j ↔ w.Corrupt j := by simp [Log.Corrupt, Log.add]
  have add' {w : Log (layered W)} {x y j} : (w.add (.step i run x y [])).Corrupt j ↔ w.Corrupt j := by simp [Log.Corrupt, Log.add]
  by_cases c : (z.d i).isSome <;> by_cases c' : (z'.d i).isSome <;> simp only [c, c', if_true, if_false, Bool.false_eq_true] <;> intro held
  · exact ⟨fun j => by rw [tk c]; exact h.taken j, fun j => by dsimp only; rw [tk c']; exact h.taken' j, h.corrupt, held, h.state, h.steps, h.ages, h.marks⟩
  · exact (c' ((h.taken' i).1 ((h.corrupt i).2 (.inl ((h.taken i).2 c))))).elim
  · have old : z₀.w.log.Corrupt i := ((h.corrupt i).1 ((h.taken' i).2 c')).resolve_left fun u => c ((h.taken i).1 u)
    refine ⟨fun j => add.trans (h.taken j), fun j => by dsimp only; rw [tk c']; exact h.taken' j, fun j => by rw [add]; exact h.corrupt j, held, fun j => ?_,
      fun j _ _ _ _ => (h.steps ..).trans (or_congr_right (and_congr_right fun u => ?_)), fun j rid u => ?_, fun _ _ _ _ _ m => ?_⟩
    · have := h.state j
      split_ifs at this ⊢ with u
      exacts [this, by dsimp only; rwa [update_of_ne (by rintro rfl; exact u old)]]
    · simp only [Log.add, List.mem_cons, Event.step.injEq, show j ≠ i by rintro rfl; exact u old, false_and, false_or]
    · rw [Sealed.Witness.ages_cons, h.ages j rid u]
      cases y.1.2 <;> simp [Option.filter, show i ≠ j by rintro rfl; exact u old]
    · rcases List.mem_cons.1 m with m | m
      exacts [by cases m; exact mk, h.marks _ _ _ _ _ m]
  · have new : ¬ z₀.w.log.Corrupt i := fun u => c' ((h.taken' i).1 ((h.corrupt i).2 (.inr u)))
    refine ⟨fun j => add.trans (h.taken j), fun j => add'.trans (h.taken' j), fun j => by rw [add, add']; exact h.corrupt j, held, fun j => ?_,
      fun j run' x' y₂ l => ?_, fun j rid u => ?_, fun _ _ _ _ _ m => ?_⟩
    · have := h.state j
      by_cases u : j = i
      · subst u; rw [if_neg new]; dsimp only; rw [update_self, update_self]; exact tw
      · dsimp only; rwa [update_of_ne u, update_of_ne u]
    · simp only [Log.add, List.mem_cons, h.steps]
      constructor
      · rintro (m | m | ⟨u, x₁, y₁, m, a⟩)
        exacts [by cases m; exact .inr ⟨new, x, y.1, .inl rfl, rfl, e⟩, .inl m, .inr ⟨u, x₁, y₁, .inr m, a⟩]
      · rintro (m | ⟨u, x₁, y₁, m | m, a, b⟩)
        exacts [.inr (.inl m), by cases m; exact .inl (by rw [a, b, e]), .inr (.inr ⟨u, x₁, y₁, m, a, b⟩)]
    · rw [ages_step, Sealed.Witness.ages_cons, h.ages j rid u, List.append_assoc, e]
      refine congrArg (· ++ _) ?_
      unfold adds said
      by_cases a : i = j <;> cases y.1.2 <;> simp [Option.filter, a]
    · rcases List.mem_cons.1 m with m | m
      exacts [by cases m; exact mk, h.marks _ _ _ _ _ m]
theorem Side.fall (h : Side key v κ K st z₀ z z') (c : ¬ z.w.log.Corrupt i) : Side key v κ K st z₀ (z.fell i) (if z'.w.log.Corrupt i then z' else z'.fell i) := by
  have c₁ : ¬ (z.d i).isSome := fun u => c ((h.taken i).2 u)
  have tk (j) : (z.fell i).w.log.Corrupt j ↔ ((z.fell i).d j).isSome := by
    by_cases u : j = i
    · subst u; simp [Sealed.Witness.Both.fell, Log.Corrupt, Log.add]
    · simpa [Sealed.Witness.Both.fell, Log.Corrupt, Log.add, u] using h.taken j
  have cr (j) : (z.fell i).w.log.Corrupt j ↔ j = i ∨ z.w.log.Corrupt j := by simp [Sealed.Witness.Both.fell, Log.Corrupt, Log.add]
  have ev {j run x y l} : .step j run x y l ∈ (z.fell i).w.log.events ↔ .step j run x y l ∈ z.w.log.events := by simp [Sealed.Witness.Both.fell, Log.add]
  split_ifs with c'
  · refine ⟨tk, h.taken', fun j => ?_, fun j => Sealed.Witness.held_fell c₁ ▸ h.held j, h.state, fun _ _ _ _ _ => by simp only [ev]; exact h.steps .., h.ages,
      fun _ _ _ _ _ m => h.marks _ _ _ _ _ (ev.1 m)⟩
    rw [cr, h.corrupt]
    exact ⟨fun u => u.imp_left .inr, fun u => u.elim (fun u => u.elim (fun e => e ▸ (h.corrupt i).1 c') .inl) .inr⟩
  · have t : (z'.fell i).Taken := fun j => by
      by_cases u : j = i
      · subst u; simp [Both.fell, Log.Corrupt, Log.add]
      · simpa [Both.fell, Log.Corrupt, Log.add, u] using h.taken' j
    refine ⟨tk, t, fun j => ?_, fun j => Sealed.Witness.held_fell c₁ ▸ held_fell (fun u => c' ((h.taken' i).2 u)) ▸ h.held j, h.state,
      fun _ _ _ _ _ => by simp only [ev]; exact Iff.trans (by simp [Both.fell, Log.add]) (h.steps ..), h.ages, fun _ _ _ _ _ m => h.marks _ _ _ _ _ (ev.1 m)⟩
    rw [cr, or_assoc, ← h.corrupt]; simp [Both.fell, Log.Corrupt, Log.add]
theorem side_runs (hK : ∀ i j, keyAt o W i (st i) j (κ i j) = K (pairOf i j)) (named : ∀ S key K u, o (.inl (.inr (.hash (.rid (.batch S key K) u)))) ≠ (0 : Dig))
    (mute : ∀ i run c y l, .step i run (.inl c) y l ∉ z₀.w.log.events) {p : Sealed.Witness.Net (formOf W) α} (hp : Plays key full p) (h : Side key v κ K st z₀ z z')
    (hf : full → ∀ i, z₀.w.log.Corrupt i → z.w.log.Corrupt i) :
    ∃ z₁', runs o (p.via (relayed W)) z' = ((Sealed.Witness.runs (batchTable o) p z).1, z₁') ∧ Side key v κ K st z₀ (Sealed.Witness.runs (batchTable o) p z).2 z₁' := by
  induction p generalizing z z' with
  | ret a => exact ⟨z', rfl, h⟩
  | draw q k ih => exact ih _ (hp _) h hf
  | ask x k ih =>
    cases x with
    | ideal _ x => exact x.elim
    | oracle y =>
      have := ih (batchTable o y) (hp.2.1 _) h hf
      rw [← batch_at (show Shared' y from hp.1)] at this
      rw [show Sealed.Witness.runs (batchTable o) (.ask (.oracle y) k) z = Sealed.Witness.runs (batchTable o) (k (batchTable o y)) z from rfl, ← batch_at (show Shared' y from hp.1)]
      exact this
    | corrupt i =>
      by_cases c : z.w.log.Corrupt i
      · have c' := (h.corrupt i).2 (.inl c)
        have e : ran o (fall W i) z'.w = (none, z'.w) := by rw [fall, ran_ask, Model.answer, eval_pure, if_neg fun u => u.2 c']; rfl
        rw [show Prog.ask (.corrupt i) k = Sealed.Witness.fall (formOf W) i >>= k from rfl, Sealed.Witness.runs_then _ (Sealed.Witness.runs_fallen c), Hop.via_bind,
          show (Sealed.Witness.fall (formOf W) i).via (relayed W) = .ask (.corrupt i) fun _ => .ret none from rfl]
        rw [show ∀ f : _ → Net W α, (Prog.ask (.corrupt i) (fun _ => .ret none) >>= f) = .ask (.corrupt i) fun _ => f none from fun _ => rfl, runs_ask, acting, ran_map, e]
        exact ih none (hp.2.1 _) h hf
      · have s := h.fall c
        rw [show Prog.ask (.corrupt i) k = Sealed.Witness.fall (formOf W) i >>= k from rfl, Sealed.Witness.runs_then _ (Sealed.Witness.runs_fall c), hp.2.2 ⟨i, rfl⟩ _ none]
        obtain ⟨z₁, r, s'⟩ := ih none (hp.2.1 _) s fun u j m => List.mem_cons_of_mem _ (hf u j m)
        refine ⟨z₁, Eq.trans ?_ r, s'⟩
        rw [Hop.via_bind, show (Sealed.Witness.fall (formOf W) i).via (relayed W) = .ask (.corrupt i) fun _ => .ret none from rfl,
          show ∀ f : _ → Net W α, (Prog.ask (.corrupt i) (fun _ => .ret none) >>= f) = .ask (.corrupt i) fun _ => f none from fun _ => rfl, runs_ask, acting, ran_map]
        by_cases c' : z'.w.log.Corrupt i
        · rw [if_pos c', show ran o (fall W i) z'.w = (none, z'.w) by rw [fall, ran_ask, Model.answer, eval_pure, if_neg fun u => u.2 c']; rfl]; rfl
        · rw [if_neg c', ran_fall o c']; rfl
    | step i run x =>
      have via : (Prog.ask (.step i run x) k).via (relayed W) = .ask (.step i run (x.map id shifted)) fun y => (k (y.map fun y => ((y.1.word, y.1.mark), y.2))).via (relayed W) := rfl
      rw [via]
      by_cases go : ¬ (z.d i).isSome → x.isLeft → ∀ c, ¬ z.w.log.Started i run c
      · obtain ⟨e, tw, mk⟩ := (h.held i).step (hK i) named hp.1.1
        rw [step_there fun u => ⟨fun c => u ((h.taken i).1 c), go u⟩, step_here h.taken' fun c l t => ?_]
        · obtain ⟨z₁, r, s⟩ := ih (some (_, [])) (hp.2.1 _) (h.step (run := run) e tw mk) fun u j m => Sealed.Witness.later_after.events.subset (hf u j m)
          exact ⟨z₁, by rw [← r, e]; rfl, s⟩
        · have a := not_or.1 ((h.corrupt i).not.1 c)
          exact (h.started mute a.2 ..).not.2 (go (fun u => a.1 ((h.taken i).2 u)) (by cases x; exacts [rfl, nomatch l]) t)
      · push Not at go
        obtain ⟨u, l, t, m⟩ := go
        have c : ¬ z.w.log.Corrupt i := fun c => by simp [(h.taken i).1 c] at u
        have c₀ : ¬ z₀.w.log.Corrupt i := fun a => c (hf (hp.1.2 l) i a)
        have d : z.d i = none := by simpa using u
        have d' : z'.d i = none := Option.not_isSome_iff_eq_none.1 fun a => ((h.corrupt i).1 ((h.taken' i).2 a)).elim c c₀
        rw [runs_ask, runs_ask₁, acting, Sealed.Witness.acting, d, d', Option.elim_none, Option.elim_none, ran_ask, Sealed.Witness.ran_ask, answer_step, Sealed.Witness.answer_step,
          if_neg fun a => a.2 (by cases x; exacts [rfl, nomatch l]) t ((h.started mute c₀ ..).2 m), if_neg fun a => a.2 l t m]
        exact ih none (hp.2.1 _) h hf
end MoulinMajority.Adaptive.Sealed.Keys.Witness
