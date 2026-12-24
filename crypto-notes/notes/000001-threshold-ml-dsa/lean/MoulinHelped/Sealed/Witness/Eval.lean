import MoulinHelped.Sealed.Witness
import Common.Hops.Proof.Eval
import Common.Tools.Prog
/-! # The game and the network at a fixed table -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf)
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem eval_mem {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (p : Prog Z W α) : eval g p ∈ (fixed g p).support := by
  induction p with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw q k ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, q.support_nonempty.some_mem, ih _⟩
  | ask z k ih => exact ih _
theorem eval_mapM {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (f : α → Prog Z W β) (l : List α) : eval g (l.mapM f) = l.map fun a => eval g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, eval_bind, eval_bind, ih]; rfl
abbrev Tables (G : Setup) := (z : Oracle G) → Oracle.Ans G z
variable (o : Tables G)
theorem eval_link (bad i) (p : Prog (Oracle G) (Oracle.Ans G) α) (z : (layered D).Shared) :
    eval o ((onOracles p).serve ((layered D).link bad i) z) = (eval o p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
/-- The answers to party i from its store. -/
def wants (i : Party G) (s : Store G) (x : Want G) : x.Ans := eval o (x.real i s.2.1 s.2.2)
/-- The result of a program of the network. -/
def ran (p : Net D α) (c : Config (layered D)) : α × Config (layered D) := eval o (p.serve (model D).answer c)
theorem ran_pure (a : α) (c) : ran o (pure a : Net D α) c = (a, c) := rfl
theorem ran_bind (p : Net D α) (f : α → Net D β) (c) : ran o (p >>= f) c = ran o (f (ran o p c).1) (ran o p c).2 := by
  unfold ran; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem ran_then {p : Net D α} {f : α → Net D β} {c a c'} (h : ran o p c = (a, c')) : ran o (p >>= f) c = ran o (f a) c' := by rw [ran_bind, h]
theorem ran_map (f : α → β) (p : Net D α) (c) : ran o (f <$> p) c = (f (ran o p c).1, (ran o p c).2) := ran_bind o p _ c
theorem ran_point (x : Point G) (c) : ran o (point D x) c = (o (.inr x), c) := rfl
theorem ran_each {n : ℕ} {f : Fin n → Net D α} {v : Fin n → α} {c} (h : ∀ i, ran o (f i) c = (v i, c)) : ran o (each n f) c = (v, c) := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih => rw [each_succ, ran_then o (h 0), ran_then o (ih fun i => h i.succ), ran_pure]; exact congrArg (·, c) (Fin.cons_self_tail v)
theorem ran_lift (p : Moulin.Proof.Box.X α) (c) : ran o (p.via fun z => (.ask (.oracle (.inl z)) .ret : Net D _)) c = (eval (fun z => o (.inl z)) p, c) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
/-- The step of machine i on the input x. -/
def stepAt (c : Config (layered D)) (i : Party G) (x : Command (types G V) ⊕ Order G V) : Said G × Desk G V :=
  eval (wants o i (c.state i).1) ((c.state i).2.step i D (c.state i).1.1 x)
theorem ran_tell {c : Config (layered D)} {i run x} (h : ¬ c.log.Corrupt i) (h' : x.isLeft → ∀ t, ¬ c.log.Started i run t) :
    ran o (tell D i run x) c = ((stepAt o c i x).1.1,
      ⟨c.log.add (.step i run x (stepAt o c i x).1 []), update c.state i ((c.state i).1, (stepAt o c i x).2), ()⟩) := by
  have e : eval o ((model D).answer (.step i run x) c) = (some ((stepAt o c i x).1, []),
      ⟨c.log.add (.step i run x (stepAt o c i x).1 []), update c.state i ((c.state i).1, (stepAt o c i x).2), ()⟩) := by
    rw [Model.answer, if_pos ⟨h, trivial, h'⟩, eval_bind, eval_bind, eval_link, eval_map, eval_via]
    dsimp only [eval_pure, stepAt]; unfold wants; congr!
  exact (eval_bind ..).trans (by rw [e]; rfl)
/-- Machines step one after another. -/
theorem ran_tells {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (run : ℕ) (x : Fin n → Command (types G V) ⊕ Order G V) (f : Word G → α)
    (c : Config (layered D)) (h : ∀ i, ¬ c.log.Corrupt i) (h' : ∀ j, (x j).isLeft → ∀ t, ¬ c.log.Started (e j) run t) :
    ∃ c', ran o (each n fun j => f <$> tell D (e j) run (x j)) c = (fun j => f (stepAt o c (e j) (x j)).1.1, c') ∧ c'.log.pub = c.log.pub ∧
      c'.log.events = (List.ofFn fun j => Event.step (e j) run (x j) (stepAt o c (e j) (x j)).1 []).reverse ++ c.log.events ∧
      (∀ j, c'.state (e j) = ((c.state (e j)).1, (stepAt o c (e j) (x j)).2)) ∧ ∀ i, (∀ j, e j ≠ i) → c'.state i = c.state i := by
  induction n generalizing c with
  | zero => exact ⟨c, Prod.ext (Subsingleton.elim _ _) rfl, rfl, rfl, nofun, fun _ _ => rfl⟩
  | succ n ih =>
    let c₁ : Config (layered D) := ⟨c.log.add (.step (e 0) run (x 0) (stepAt o c (e 0) (x 0)).1 []),
      update c.state (e 0) ((c.state (e 0)).1, (stepAt o c (e 0) (x 0)).2), ()⟩
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    have same (j : Fin n) : stepAt o c₁ (e j.succ) (x j.succ) = stepAt o c (e j.succ) (x j.succ) := by
      simp only [stepAt, c₁, update_of_ne (ne j)]
    obtain ⟨c', r, p, ev, st, off⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) (fun j => x j.succ) c₁
      (fun i u => h i (by simpa [c₁, Log.Corrupt, Log.add] using u)) fun j l t ⟨y, n, u⟩ => by
        rcases List.mem_cons.1 u with u | u
        · exact ne j (by injection u)
        · exact h' _ l t ⟨y, n, u⟩
    refine ⟨c', ?_, p, ?_, fun j => ?_, fun i u => ?_⟩
    · rw [each_succ, ran_bind, ran_map, ran_tell o (h _) (h' 0), ran_then o r, ran_pure]
      refine congrArg (·, c') (funext fun j => ?_)
      refine Fin.cases rfl (fun j => ?_) j
      simp only [Fin.cons_succ, same]
    · rw [ev, List.ofFn_succ, List.reverse_cons, List.append_assoc]; simp only [same]; rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [off _ fun j => ne j]; exact update_self ..
      · rw [st, same]; simp only [c₁, update_of_ne (ne j)]
    · rw [off _ fun j => u j.succ]; exact update_of_ne (u 0).symm ..

/-- Each machine holds its store, a process 0 and the processes tw from place 2 on, all marks name the task t, and the numbers of the steps of party 1 rise. -/
structure At (c : Config (layered D)) (st : Party G → Store G) (ar : List (Request (types G V))) (t : Task G) (a : Party G → Proc G)
    (tw : Party G → ℕ → Option (Proc G) := fun _ _ => none) : Prop where
  clean : ∀ i, ¬ c.log.Corrupt i
  state : ∀ i, (c.state i).1 = st i ∧ (c.state i).2.armed = ar ∧ (c.state i).2.procs 0 = some (a i)
  quiet : ar = [] → ∀ i run x, ¬ c.log.Started i run x
  marks : ∀ i run x y t' rid n l, .step i run x (y, some (t', rid, n)) l ∈ c.log.events → t' = t
  line : ∀ j : Party G, j.val = 1 → ∀ rid, (ages c.log j rid).Nodup ∧ ∀ n ∈ ages c.log j rid, n < (a j).age
  mute : ∀ i run x y l, .step i run x y l ∈ c.log.events → l = [] ∧ ∀ z, x = .inl z → ∃ r, z = .sign r
  spare : ∀ i p, 2 ≤ p → (c.state i).2.procs p = tw i p
theorem At.budget {c st ar t a tw} (h : At (D := D) c st ar t a tw) {g} (u : g ∈ t.signers) (u' : g.val = 1) : Budget c.log := fun _ _ _ _ _ rid _ _ m =>
  ⟨g, h.marks _ _ _ _ _ _ _ _ m ▸ u, h.clean g, (h.line g u' rid).1⟩
theorem ages_round (w w' : Log (layered D)) (run) (x : Party G → Command (types G V) ⊕ Order G V) (y : Party G → Said G)
    (e : w'.events = (List.ofFn fun j => Event.step j run (x j) (y j) []).reverse ++ w.events) (j rid) :
    ages w' j rid = ((y j).2.filter (·.2.1 = rid)).toList.map (·.2.2) ++ ages w j rid := by
  have key (F : Event (layered D) → Option ℕ) (v : Option ℕ) (hF : ∀ i, F (.step i run (x i) (y i) []) = if i = j then v else none) :
      (List.ofFn fun j => Event.step j run (x j) (y j) []).reverse.filterMap F = v.toList := by
    have (l : List (Party G)) (nd : l.Nodup) : l.filterMap (F ∘ fun i => Event.step i run (x i) (y i) []) = if j ∈ l then v.toList else [] := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.filterMap_cons, ih (List.nodup_cons.1 nd).2, Function.comp_apply, hF]
        by_cases u : i = j
        · subst u
          have : i ∉ l := (List.nodup_cons.1 nd).1
          cases v <;> simp [this]
        · simp [u, Ne.symm u]
    rw [List.filterMap_reverse, List.ofFn_eq_map, List.filterMap_map, this _ (List.nodup_finRange _), if_pos (List.mem_finRange j)]
    cases v <;> rfl
  unfold ages
  rw [e, List.filterMap_append, key _ (((y j).2.filter (·.2.1 = rid)).map (·.2.2)) fun i => ?_, Option.toList_map]
  by_cases u : i = j
  · subst u
    rcases hy : y i with ⟨_, _ | ⟨_, r, n⟩⟩
    · simp
    · by_cases v : r = rid <;> simp [v, Option.filter]
  · rcases hy : y i with ⟨_, _ | ⟨_, r, n⟩⟩ <;> simp [u]
/-- A round in which each process takes its input. -/
theorem At.toAll {c st ar t a} (h : At (D := D) c st ar t a) (x : Party G → Input G V) (w : Party G → Word G) (b : Party G → Proc G)
    (e : ∀ i, eval (wants o i (st i)) ((a i).take i D (st i).1 ar (x i)) = some (w i, b i)) (ht : ∀ i, (b i).t = t ∧ (b i).depth ≠ 0) :
    ∃ c', ran o (toAll D 0 x) c = (w, c') ∧ c'.log.pub = c.log.pub ∧ At c' st ar t fun i => { b i with age := (a i).age + 1 } := by
  have s (i) : stepAt o c i (.inr (.give 0 (x i))) = ((w i, some (t, (b i).rid, (a i).age)),
      { (c.state i).2 with procs := update (c.state i).2.procs 0 (some { b i with age := (a i).age + 1 }) }) := by
    simp only [stepAt, Desk.step, (h.state i).1, (h.state i).2.1, (h.state i).2.2, eval_bind, e i, eval_pure, if_neg (ht i).2, (ht i).1]
  obtain ⟨c', r, p, ev, st', -⟩ := ran_tells o id injective_id 0 (fun i => .inr (.give 0 (x i))) id c h.clean nofun
  simp only [id, s] at r ev st'
  have mem {z} (u : z ∈ c'.log.events) : (∃ j, z = .step j 0 (.inr (.give 0 (x j))) (w j, some (t, (b j).rid, (a j).age)) []) ∨ z ∈ c.log.events := by
    rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at u
    exact u.imp_left fun ⟨j, u⟩ => ⟨j, u.symm⟩
  refine ⟨c', by simpa only [id_map, Sealed.toAll] using r, p, fun i u => (mem u).elim (fun ⟨_, u⟩ => by cases u) (h.clean i),
    fun i => by rw [st']; exact ⟨(h.state i).1, (h.state i).2.1, by simp⟩,
    fun u i run y ⟨_, _, m⟩ => (mem m).elim (fun ⟨_, u⟩ => by cases u) fun m => h.quiet u i run y ⟨_, _, m⟩,
    fun _ _ _ _ _ _ _ _ m => (mem m).elim (fun ⟨_, u⟩ => by cases u; rfl) (h.marks _ _ _ _ _ _ _ _), fun j hj rid => ?_,
    fun _ _ _ _ _ m => (mem m).elim (fun ⟨_, u⟩ => by cases u; exact ⟨rfl, nofun⟩) (h.mute _ _ _ _ _), fun i q hq => by rw [st']; exact (update_of_ne (by omega) ..).trans (h.spare i q hq)⟩
  rw [ages_round c.log c'.log 0 _ _ ev]
  by_cases v : (b j).rid = rid
  · simp only [Option.filter_some, v, decide_true, if_true, Option.toList_some, List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons, List.mem_cons]
    exact ⟨⟨fun m => ((h.line j hj rid).2 _ m).false, (h.line j hj rid).1⟩, fun n m => m.elim (fun u => by omega) fun m => ((h.line j hj rid).2 n m).trans (Nat.lt_succ_self _)⟩
  · simp only [Option.filter_some, v, decide_false, Bool.false_eq_true, if_false, Option.toList_none, List.map_nil, List.nil_append]
    exact ⟨(h.line j hj rid).1, fun n m => ((h.line j hj rid).2 n m).trans (Nat.lt_succ_self _)⟩
/-- A round in which the processes of s take their input and the others refuse it. -/
theorem At.toSome {c st ar t a tw} (h : At (D := D) c st ar t a tw) (s : Finset (Party G)) (x : Party G → Input G V) (w : Party G → Word G) (b : Party G → Proc G)
    (e : ∀ i ∈ s, eval (wants o i (st i)) ((a i).take i D (st i).1 ar (x i)) = some (w i, b i)) (ht : ∀ i ∈ s, (b i).t = t ∧ (b i).depth ≠ 0)
    (e' : ∀ i ∉ s, eval (wants o i (st i)) ((a i).take i D (st i).1 ar (x i)) = none) :
    ∃ c', ran o (Sealed.toAll D 0 x) c = (fun i => if i ∈ s then w i else .nothing, c') ∧ c'.log.pub = c.log.pub ∧
      At c' st ar t (fun i => if i ∈ s then { b i with age := (a i).age + 1 } else a i) tw ∧
      ∀ i ∈ s, ages c'.log i (b i).rid = (a i).age :: ages c.log i (b i).rid := by
  have s₁ (i) : stepAt o c i (.inr (.give 0 (x i))) = if i ∈ s then ((w i, some (t, (b i).rid, (a i).age)),
      { (c.state i).2 with procs := update (c.state i).2.procs 0 (some { b i with age := (a i).age + 1 }) }) else ((.nothing, none), (c.state i).2) := by
    split_ifs with u
    · simp only [stepAt, Desk.step, (h.state i).1, (h.state i).2.1, (h.state i).2.2, eval_bind, e i u, eval_pure, if_neg (ht i u).2, (ht i u).1]
    · simp only [stepAt, Desk.step, (h.state i).1, (h.state i).2.1, (h.state i).2.2, eval_bind, e' i u, eval_pure]
  obtain ⟨c', r, p, ev, st', -⟩ := ran_tells o id injective_id 0 (fun i => .inr (.give 0 (x i))) id c h.clean nofun
  simp only [id] at r ev st'
  have mem {z} (u : z ∈ c'.log.events) : (∃ j, z = .step j 0 (.inr (.give 0 (x j))) (stepAt o c j (.inr (.give 0 (x j)))).1 []) ∨ z ∈ c.log.events := by
    rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at u
    exact u.imp_left fun ⟨j, u⟩ => ⟨j, u.symm⟩
  refine ⟨c', ?_, p, ⟨fun i u => (mem u).elim (fun ⟨_, u⟩ => by cases u) (h.clean i), fun i => ?_,
    fun u i run y ⟨_, _, m⟩ => (mem m).elim (fun ⟨_, u⟩ => by cases u) fun m => h.quiet u i run y ⟨_, _, m⟩,
    fun _ _ _ _ _ _ _ _ m => (mem m).elim (fun ⟨j, u⟩ => ?_) (h.marks _ _ _ _ _ _ _ _), fun j hj rid => ?_,
    fun _ _ _ _ _ m => (mem m).elim (fun ⟨_, u⟩ => by cases u; exact ⟨rfl, nofun⟩) (h.mute _ _ _ _ _), fun i q hq => ?_⟩, fun i u => ?_⟩
  rotate_right 2
  · rw [st', s₁]; split_ifs
    exacts [(update_of_ne (by omega) ..).trans (h.spare i q hq), h.spare i q hq]
  · rw [ages_round c.log c'.log 0 _ _ ev, s₁, if_pos u]; simp [Option.filter]
  · rw [show Sealed.toAll D 0 x = each G.n fun j => id <$> tell D j 0 (.inr (.give 0 (x j))) by simp only [id_map, Sealed.toAll], r]
    refine congrArg (·, c') (funext fun i => ?_)
    rw [s₁]; split_ifs <;> rfl
  · rw [st', s₁]; split_ifs
    exacts [⟨(h.state i).1, (h.state i).2.1, by simp⟩, h.state i]
  · injection u with _ _ _ u
    rw [s₁] at u; split_ifs at u
    · cases u; rfl
    · cases u
  rw [ages_round c.log c'.log 0 _ _ ev, s₁]
  by_cases u : j ∈ s
  · simp only [if_pos u]
    by_cases v : (b j).rid = rid
    · simp only [Option.filter_some, v, decide_true, if_true, Option.toList_some, List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons, List.mem_cons]
      exact ⟨⟨fun m => ((h.line j hj rid).2 _ m).false, (h.line j hj rid).1⟩, fun n m => m.elim (fun u => by omega) fun m => ((h.line j hj rid).2 n m).trans (Nat.lt_succ_self _)⟩
    · simp only [Option.filter_some, v, decide_false, Bool.false_eq_true, if_false, Option.toList_none, List.map_nil, List.nil_append]
      exact ⟨(h.line j hj rid).1, fun n m => ((h.line j hj rid).2 n m).trans (Nat.lt_succ_self _)⟩
  · simp only [if_neg u]; exact h.line j hj rid
theorem At.events {c st ar t a} (h : At (D := D) c st ar t a) (x : Party G → Input G V) (w : Party G → Word G) (b : Party G → Proc G)
    (e : ∀ i, eval (wants o i (st i)) ((a i).take i D (st i).1 ar (x i)) = some (w i, b i)) (ht : ∀ i, (b i).depth ≠ 0) :
    (ran o (Sealed.toAll D 0 x) c).2.log.events =
      (List.ofFn fun j => Event.step (S := layered D) j 0 (.inr (.give 0 (x j))) (w j, some ((b j).t, (b j).rid, (a j).age)) []).reverse ++ c.log.events := by
  have s (i) : (stepAt o c i (.inr (.give 0 (x i)))).1 = (w i, some ((b i).t, (b i).rid, (a i).age)) := by
    simp only [stepAt, Desk.step, (h.state i).1, (h.state i).2.1, (h.state i).2.2, eval_bind, e i, eval_pure, if_neg (ht i)]
  obtain ⟨c', r, p, ev, -⟩ := ran_tells o id injective_id 0 (fun i => .inr (.give 0 (x i))) id c h.clean nofun
  simp only [id, s, id_map] at r ev
  rw [Sealed.toAll, r]; exact ev
/-- The log only grows. -/
theorem grows (p : Net D α) (c : Config (layered D)) : c.log.events <:+ (ran o p c).2.log.events := by
  induction p generalizing c with
  | ret a => exact List.suffix_rfl
  | draw q k ih => exact ih _ c
  | ask x k ih =>
    have e : ran o (.ask x k) c = ran o (k (eval o ((model D).answer x c)).1) (eval o ((model D).answer x c)).2 := eval_bind ..
    rw [e]
    refine List.IsSuffix.trans ?_ (ih _ _)
    cases x with
    | oracle z => exact List.suffix_rfl
    | step i run x =>
      rw [Model.answer]; split_ifs
      · rw [eval_bind, eval_bind]; exact List.suffix_cons ..
      · exact List.suffix_rfl
    | corrupt i =>
      rw [Model.answer, eval_pure]; split_ifs
      exacts [List.suffix_cons .., List.suffix_rfl]
    | ideal _ x => exact x.elim
end MoulinHelped.Sealed.Seen
