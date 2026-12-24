import MoulinMajority.Sealed.Adaptive.Witness
import MoulinMajority.Sealed.Witness.Eval
/-! # The network at a fixed table, with the machines that it has taken -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {V α β : Type} {D : Form G V} (o : Tables G)

/-- The result of a program of the network. -/
def ran (p : Net D α) (w : Config (layered D)) : α × Config (layered D) := eval o (p.serve (model D).answer w)
theorem ran_mem (p : Net D α) (w) : ran o p w ∈ outcomes o p w := MoulinMajority.Sealed.Seen.eval_mem o _
theorem ran_bind (p : Net D α) (f : α → Net D β) (c) : ran o (p >>= f) c = ran o (f (ran o p c).1) (ran o p c).2 := by
  unfold ran; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem ran_map (f : α → β) (p : Net D α) (c) : ran o (f <$> p) c = (f (ran o p c).1, (ran o p c).2) := ran_bind o p _ c
theorem ran_ask (x) (k : _ → Net D α) (w) : ran o (.ask x k) w = ran o (k (eval o ((model D).answer x w)).1) (eval o ((model D).answer x w)).2 := eval_bind ..
theorem ran_oracles (p : Prog (Oracle G) (Oracle.Ans G) α) (w : Config (layered D)) :
    ran o (p.via fun z => (.ask (.oracle z) .ret : Net D _)) w = (eval o p, w) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem eval_link (bad i) (p : Prog (Oracle G) (Oracle.Ans G) α) (z : (layered D).Shared) :
    eval o ((onOracles p).serve ((layered D).link bad i) z) = (eval o p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
variable (D) in
/-- The step of machine i from the state s. -/
def stepAt (s : Store G × Desk G V) (i : Party G) (x : Command (types G V) ⊕ Order G V) : Said G × Desk G V :=
  eval o ((s.2.step i D s.1.1 x).via (Want.real i s.1.2.1 s.1.2.2))
theorem answer_step (w : Config (layered D)) (i run x) : eval o ((model D).answer (.step i run x) w) =
    if ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then (some ((stepAt D o (w.state i) i x).1, []),
      ⟨w.log.add (.step i run x (stepAt D o (w.state i) i x).1 []), update w.state i ((w.state i).1, (stepAt D o (w.state i) i x).2), w.shared⟩) else (none, w) := by
  split_ifs with h
  · rw [Model.answer, if_pos ⟨h.1, trivial, h.2⟩, eval_bind, eval_bind, eval_link, eval_map]; dsimp only [eval_pure, stepAt]; congr!
  · rw [Model.answer, if_neg fun u => h ⟨u.1, u.2.2⟩]; rfl
theorem answer_falls (w : Config (layered D)) (i) : eval o ((model D).answer (.corrupt i) w) =
    if w.log.Corrupt i then (none, w) else (some (w.state i), { w with log := w.log.add (.corrupt i) }) := by
  rw [Model.answer, eval_pure]
  by_cases h : w.log.Corrupt i
  · rw [if_neg fun u => u.2 h, if_pos h]
  · rw [if_pos ⟨trivial, h⟩, if_neg h]

/-- The machines that the network runs itself, and the game. -/
structure Both (D : Form G V) where (d : Party G → Option (Store G × Desk G V)) (w : Config (layered D))
/-- The result of a program behind the host that runs these machines. -/
def runs (p : Net D α) (z : Both D) : α × Both D := let y := ran o (p.serve (acting D) z.d) z.w; (y.1.1, ⟨y.1.2, y.2⟩)
theorem runs_pure (a : α) (z : Both D) : runs o (pure a) z = (a, z) := rfl
theorem runs_bind (p : Net D α) (f : α → Net D β) (z) : runs o (p >>= f) z = runs o (f (runs o p z).1) (runs o p z).2 := by
  unfold runs; rw [show (p >>= f).serve (acting D) z.d = p.serve (acting D) z.d >>= fun r => (f r.1).serve (acting D) r.2 from Prog.serve_bind .., ran_bind]
theorem runs_then {p : Net D α} {f : α → Net D β} {z a z'} (h : runs o p z = (a, z')) : runs o (p >>= f) z = runs o (f a) z' := by rw [runs_bind, h]
theorem runs_map (f : α → β) (p : Net D α) (z) : runs o (f <$> p) z = (f (runs o p z).1, (runs o p z).2) := runs_bind o p _ z
theorem runs_point (x : Point G) (z : Both D) : runs o (point D x) z = (o (.inr x), z) := rfl
theorem runs_hashing (p : Moulin.Proof.Box.X α) (z : Both D) : runs o (hashing D p) z = (eval (fun z => o (.inl z)) p, z) := by
  unfold hashing
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem runs_each {n : ℕ} {f : Fin n → Net D α} {v : Fin n → α} {z} (h : ∀ i, runs o (f i) z = (v i, z)) : runs o (each n f) z = (v, z) := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih => rw [each_succ, runs_then o (h 0), runs_then o (ih fun i => h i.succ), runs_pure]; exact congrArg (·, z) (Fin.cons_self_tail v)
theorem runs_mapM {ι : Type} {f : ι → Net D α} {v : ι → α} {z} (h : ∀ i, runs o (f i) z = (v i, z)) (l : List ι) : runs o (l.mapM f) z = (l.map v, z) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, runs_then o (h a), runs_then o ih]; rfl
/-- The state of machine i, at the network or in the game. -/
def Both.held (z : Both D) (i : Party G) : Store G × Desk G V := (z.d i).getD (z.w.state i)
/-- The state after a step of machine i. -/
def Both.after (z : Both D) (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Order G V) : Both D := let y := stepAt D o (z.held i) i x
  if (z.d i).isSome then ⟨update z.d i (some ((z.held i).1, y.2)), z.w⟩ else
    ⟨z.d, z.w.log.add (.step i run x y.1 []), update z.w.state i ((z.held i).1, y.2), z.w.shared⟩
/-- The state after the fall of machine i. -/
def Both.fell (z : Both D) (i : Party G) : Both D := ⟨update z.d i (some (z.w.state i)), { z.w with log := z.w.log.add (.corrupt i) }⟩
variable {o} {z : Both D} {i j : Party G} {run : ℕ} {x : Command (types G V) ⊕ Order G V}
theorem held_none (h : ¬ (z.d i).isSome) : z.held i = z.w.state i := by rw [Both.held, Option.not_isSome_iff_eq_none.1 h]; rfl
theorem runs_tell (h : ¬ (z.d i).isSome → ¬ z.w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ z.w.log.Started i run t)) :
    runs o (tell D i run x) z = ((stepAt D o (z.held i) i x).1.1, z.after o i run x) := by
  have e : runs o (tell D i run x) z = (((ran o (acting D (.step i run x) z.d) z.w).1.1).elim .nothing (·.1.1),
      ⟨(ran o (acting D (.step i run x) z.d) z.w).1.2, (ran o (acting D (.step i run x) z.d) z.w).2⟩) := by
    unfold runs; rw [show (tell D i run x).serve (acting D) z.d = acting D (.step i run x) z.d >>= fun y => pure (y.1.elim .nothing (·.1.1), y.2) from rfl, ran_bind]; rfl
  rw [e, acting, Both.after, Both.held]
  cases hd : z.d i with
  | none =>
    rw [Option.elim_none, ran_ask, answer_step, if_pos (h (by simp [hd]))]; rfl
  | some s => rw [Option.elim_some, ran_map, ran_oracles]; rfl
theorem runs_fall (h : ¬ z.w.log.Corrupt i) : runs o (fall D i) z = (some (z.w.state i), z.fell i) := by
  have e : ran o (fall D i) z.w = (some (z.w.state i), { z.w with log := z.w.log.add (.corrupt i) }) := by
    rw [fall, ran_ask, answer_falls, if_neg h]; rfl
  unfold runs
  rw [show (fall D i).serve (acting D) z.d = acting D (.corrupt i) z.d >>= fun y => pure (y.1, y.2) from rfl, ran_bind, acting, ran_map, e]; rfl
theorem runs_fallen (h : z.w.log.Corrupt i) : runs o (fall D i) z = (none, z) := by
  have e : ran o (fall D i) z.w = (none, z.w) := by rw [fall, ran_ask, answer_falls, if_pos h]; rfl
  unfold runs
  rw [show (fall D i).serve (acting D) z.d = acting D (.corrupt i) z.d >>= fun y => pure (y.1, y.2) from rfl, ran_bind, acting, ran_map, e]; rfl
theorem held_after : (z.after o i run x).held j = if j = i then ((z.held i).1, (stepAt D o (z.held i) i x).2) else z.held j := by
  unfold Both.after; dsimp only
  by_cases u : j = i
  · subst u
    rw [if_pos rfl]; split_ifs with h
    · simp only [Both.held, update_self, Option.getD_some]
    · rw [held_none (by exact h)]; exact update_self ..
  · rw [if_neg u]; split_ifs <;> simp only [Both.held, update_of_ne u]
theorem taken_after : ((z.after o i run x).d j).isSome = (z.d j).isSome := by
  unfold Both.after; dsimp only; split_ifs with h
  · by_cases u : j = i
    · subst u; simp [h]
    · simp only [update_of_ne u]
  · rfl
theorem events_after : (z.after o i run x).w.log.events =
    if (z.d i).isSome then z.w.log.events else .step i run x (stepAt D o (z.held i) i x).1 [] :: z.w.log.events := by
  unfold Both.after; dsimp only; split_ifs <;> rfl
theorem held_fell (h : ¬ (z.d i).isSome) : (z.fell i).held j = z.held j := by
  by_cases u : j = i
  · subst u; rw [held_none h]; simp [Both.held, Both.fell]
  · simp only [Both.held, Both.fell, update_of_ne u]

/-- The log grows, and the game keeps the state of a machine that the network has taken. -/
structure Later (z z' : Both D) : Prop where
  events : z.w.log.events <:+ z'.w.log.events
  frozen : ∀ i, (z.d i).isSome → z'.w.state i = z.w.state i ∧ (z'.d i).isSome
theorem Later.refl (z : Both D) : Later z z := ⟨List.suffix_rfl, fun _ h => ⟨rfl, h⟩⟩
theorem Later.trans {z' z'' : Both D} (h : Later z z') (h' : Later z' z'') : Later z z'' :=
  ⟨h.1.trans h'.1, fun i u => ⟨(h'.2 i (h.2 i u).2).1.trans (h.2 i u).1, (h'.2 i (h.2 i u).2).2⟩⟩
theorem later_after : Later z (z.after o i run x) := by
  refine ⟨by rw [events_after]; split_ifs; exacts [List.suffix_rfl, List.suffix_cons ..], fun j u => ⟨?_, by rwa [taken_after]⟩⟩
  unfold Both.after; dsimp only; split_ifs with h
  · rfl
  · exact update_of_ne (by rintro rfl; exact h u) ..
theorem later_fell : Later z (z.fell i) := by
  refine ⟨List.suffix_cons .., fun j u => ⟨rfl, ?_⟩⟩
  by_cases e : j = i
  · subst e; simp [Both.fell]
  · simpa only [Both.fell, update_of_ne e] using u
/-- Machines step one after another, and each step keeps I. -/
theorem runs_tells {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (run : ℕ) (x : Fin n → Command (types G V) ⊕ Order G V) {I : Both D → Prop}
    (hI : ∀ z j, I z → (z.w.log.Corrupt (e j) → (z.d (e j)).isSome) ∧ I (z.after o (e j) run (x j))) (z : Both D) (h : I z)
    (h' : ∀ j, (x j).isLeft → ∀ t, ¬ z.w.log.Started (e j) run t) :
    ∃ z', runs o (each n fun j => tell D (e j) run (x j)) z = (fun j => (stepAt D o (z.held (e j)) (e j) (x j)).1.1, z') ∧ I z' ∧ Later z z' ∧
      (∀ i, (z'.d i).isSome = (z.d i).isSome) ∧ (∀ j, z'.held (e j) = ((z.held (e j)).1, (stepAt D o (z.held (e j)) (e j) (x j)).2) ∧
        (¬ (z.d (e j)).isSome → .step (e j) run (x j) (stepAt D o (z.held (e j)) (e j) (x j)).1 [] ∈ z'.w.log.events)) ∧
      ∀ i, (∀ j, e j ≠ i) → z'.held i = z.held i := by
  induction n generalizing z with
  | zero => exact ⟨z, Prod.ext (Subsingleton.elim _ _) rfl, h, .refl z, fun _ => rfl, nofun, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    have same (j : Fin n) : (z.after o (e 0) run (x 0)).held (e j.succ) = z.held (e j.succ) := by rw [held_after, if_neg (ne j)]
    obtain ⟨z', r, i', lt, tk, st, off⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) (fun j => x j.succ) (fun z j => hI z j.succ)
      (z.after o (e 0) run (x 0)) (hI z 0 h).2 fun j l t ⟨y, n, u⟩ => by
        rw [events_after] at u
        split_ifs at u
        · exact h' _ l t ⟨y, n, u⟩
        rcases List.mem_cons.1 u with u | u
        · exact ne j (by injection u)
        · exact h' _ l t ⟨y, n, u⟩
    refine ⟨z', ?_, i', later_after.trans lt, fun i => (tk i).trans taken_after, fun j => ?_, fun i u => ?_⟩
    · rw [each_succ, runs_then o (runs_tell fun u => ⟨fun v => u ((hI z 0 h).1 v), h' 0⟩), runs_then o r, runs_pure]
      refine congrArg (·, z') (funext fun j => ?_)
      refine Fin.cases rfl (fun j => ?_) j
      simp only [Fin.cons_succ, same]
    · refine Fin.cases ⟨?_, fun u => lt.events.subset ?_⟩ (fun j => ?_) j
      · rw [off _ fun j => ne j, held_after, if_pos rfl]
      · rw [events_after, if_neg u]; exact .head _
      · have := st j
        rwa [same, taken_after] at this
    · rw [off _ fun j => u j.succ, held_after, if_neg (u 0).symm]
/-- While the network takes no machine, the host changes nothing. -/
theorem runs_idle (p : Net D α) (w : Config (layered D)) (h : ∀ i, ¬ ((runs o p ⟨fun _ => none, w⟩).2.d i).isSome) :
    ran o p w = ((runs o p ⟨fun _ => none, w⟩).1, (runs o p ⟨fun _ => none, w⟩).2.w) := by
  have step (x : Threshold.Move (layered D)) (k : x.Reply → Net D α) (z : Both D) : runs o (.ask x k) z =
      runs o (k (ran o (acting D x z.d) z.w).1.1) ⟨(ran o (acting D x z.d) z.w).1.2, (ran o (acting D x z.d) z.w).2⟩ := by
    unfold runs; rw [show (Prog.ask x k).serve (acting D) z.d = acting D x z.d >>= fun y => (k y.1).serve (acting D) y.2 from rfl, ran_bind]
  have keep (p : Net D α) : ∀ (z : Both D) i, (z.d i).isSome → ((runs o p z).2.d i).isSome := by
    induction p with
    | ret a => exact fun _ _ u => u
    | draw q k ih => exact ih _
    | ask x k ih =>
      intro z i u
      rw [step]; refine ih _ _ i ?_
      have up (j y) : (update z.d j (some y) i).isSome := by
        by_cases e : i = j
        · subst e; simp
        · rwa [update_of_ne e]
      cases x with
      | oracle y => exact u
      | ideal _ y => exact y.elim
      | corrupt j =>
        rw [acting, ran_map]; dsimp only
        cases (ran o (fall D j) z.w).1
        exacts [u, up ..]
      | step j run y =>
        rw [acting]
        cases z.d j
        · rw [Option.elim_none, ran_ask]; exact u
        · rw [Option.elim_some, ran_map]; exact up ..
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact ih _ _ h
  | ask x k ih =>
    rw [step] at h ⊢
    rw [ran_ask]
    cases x with
    | oracle y => exact ih _ _ h
    | ideal _ y => exact y.elim
    | step j run y => rw [acting, Option.elim_none, ran_ask] at h ⊢; exact ih _ _ h
    | corrupt j =>
      rw [acting, ran_map, fall, ran_ask] at h ⊢
      generalize eval o ((model D).answer (.corrupt j) w) = y at h ⊢
      obtain ⟨_ | s, w'⟩ := y
      · exact ih _ _ h
      · exact (h j (keep _ _ j (by simp [ran, Prog.serve]))).elim
end MoulinMajority.Adaptive.Sealed.Witness
