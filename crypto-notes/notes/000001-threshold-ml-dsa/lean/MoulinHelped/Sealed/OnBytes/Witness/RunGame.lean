import MoulinHelped.Sealed.OnBytes.Witness.RunQuick
/-! # The game on bytes at a fixed table -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {N : Setting Tri Unit} {α β : Type} (o : (z : Octet Tri) → Octet.Ans Tri z)

abbrev game (N : Setting Tri Unit) : Model (onBytes N) := .static fun c => c.T - 1
variable (N) in
abbrev table : (z : Oracle Tri) → Oracle.Ans Tri z := fun z => Hop.eval o (N.oracle z)
theorem eval_link (bad i) (p : Prog (Octet Tri) (Octet.Ans Tri) α) (z : (onBytes N).Shared) :
    Hop.eval o ((onOracles p).serve ((onBytes N).link bad i) z) = (Hop.eval o p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
def ran (p : Net N α) (c : Config (onBytes N)) : α × Config (onBytes N) := Hop.eval o (p.serve (game N).answer c)
theorem ran_pure (a : α) (c) : ran o (pure a : Net N α) c = (a, c) := rfl
theorem ran_bind (p : Net N α) (f : α → Net N β) (c) : ran o (p >>= f) c = ran o (f (ran o p c).1) (ran o p c).2 := by
  unfold ran; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem ran_then {p : Net N α} {f : α → Net N β} {c a c'} (h : ran o p c = (a, c')) : ran o (p >>= f) c = ran o (f a) c' := by rw [ran_bind, h]
theorem ran_lift (p : Moulin.Proof.Box.X α) (c) : ran o (p.via fun z => (.ask (.oracle (.inl z)) .ret : Net N _)) c = (Hop.eval (fun z => o (.inl z)) p, c) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
/-- The order that the input names at machine i. -/
def orderAt (c : Config (onBytes N)) (i : Sit) (x : Command (types Tri Unit) ⊕ Bid) : Command (types Tri Unit) ⊕ Order Tri Unit :=
  Hop.eval o (x.elim (fun c => pure (.inl c)) fun b => .inr <$> N.order ((c.state i).1.1.map (·.2.1)) b : Octets Tri _)
def stepAt (c : Config (onBytes N)) (i : Sit) (x : Command (types Tri Unit) ⊕ Bid) : Said Tri × Desk Tri Unit :=
  Hop.eval (fun w => Hop.eval (table N o) (Want.real i (c.state i).1.2.1 (c.state i).1.2.2 w)) ((c.state i).2.step i N.form (c.state i).1.1 (orderAt o c i x))
def tell (i : Sit) (run : ℕ) (x : Command (types Tri Unit) ⊕ Bid) : Net N (Word Tri) := .ask (.step i run x) fun y => .ret (y.elim .nothing (·.1.1))
theorem ran_tell {c : Config (onBytes N)} {i run x} (h : ¬ c.log.Corrupt i) (h' : x.isLeft → ∀ t, ¬ c.log.Started i run t) :
    ran o (tell i run x) c = ((stepAt o c i x).1.1,
      ⟨c.log.add (.step i run x (stepAt o c i x).1 []), update c.state i ((c.state i).1, (stepAt o c i x).2), ()⟩) := by
  have e : Hop.eval o ((game N).answer (.step i run x) c) = (some ((stepAt o c i x).1, []),
      ⟨c.log.add (.step i run x (stepAt o c i x).1 []), update c.state i ((c.state i).1, (stepAt o c i x).2), ()⟩) := by
    rw [Model.answer, if_pos ⟨h, trivial, h'⟩, eval_bind, eval_bind, eval_link, eval_bind, eval_map, eval_via, eval_via]
    dsimp only [eval_pure, stepAt, orderAt]; congr!
  exact (eval_bind ..).trans (by rw [e]; rfl)
theorem ran_tells {n : ℕ} (e : Fin n → Sit) (inj : Injective e) (run : ℕ) (x : Fin n → Command (types Tri Unit) ⊕ Bid)
    (c : Config (onBytes N)) (h : ∀ i, ¬ c.log.Corrupt i) (h' : ∀ j, (x j).isLeft → ∀ t, ¬ c.log.Started (e j) run t) :
    ∃ c', ran o (each n fun j => tell (e j) run (x j)) c = (fun j => (stepAt o c (e j) (x j)).1.1, c') ∧ c'.log.pub = c.log.pub ∧
      c'.log.events = (List.ofFn fun j => Event.step (e j) run (x j) (stepAt o c (e j) (x j)).1 []).reverse ++ c.log.events ∧
      (∀ j, c'.state (e j) = ((c.state (e j)).1, (stepAt o c (e j) (x j)).2)) ∧ ∀ i, (∀ j, e j ≠ i) → c'.state i = c.state i := by
  induction n generalizing c with
  | zero => exact ⟨c, Prod.ext (Subsingleton.elim _ _) rfl, rfl, rfl, nofun, fun _ _ => rfl⟩
  | succ n ih =>
    let c₁ : Config (onBytes N) := ⟨c.log.add (.step (e 0) run (x 0) (stepAt o c (e 0) (x 0)).1 []),
      update c.state (e 0) ((c.state (e 0)).1, (stepAt o c (e 0) (x 0)).2), ()⟩
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    have same (j : Fin n) : stepAt o c₁ (e j.succ) (x j.succ) = stepAt o c (e j.succ) (x j.succ) := by
      simp only [stepAt, orderAt, c₁, update_of_ne (ne j)]
    obtain ⟨c', r, p, ev, st, off⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) (fun j => x j.succ) c₁
      (fun i u => h i (by simpa [c₁, Log.Corrupt, Log.add] using u)) fun j l t ⟨y, n, u⟩ => by
        rcases List.mem_cons.1 u with u | u
        · exact ne j (by injection u)
        · exact h' _ l t ⟨y, n, u⟩
    refine ⟨c', ?_, p, ?_, fun j => ?_, fun i u => ?_⟩
    · rw [each_succ, ran_bind, ran_tell o (h _) (h' 0), ran_then o r, ran_pure]
      refine congrArg (·, c') (funext fun j => ?_)
      refine Fin.cases rfl (fun j => ?_) j
      simp only [Fin.cons_succ, same]
    · rw [ev, List.ofFn_succ, List.reverse_cons, List.append_assoc]; simp only [same]; rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [off _ fun j => ne j]; exact update_self ..
      · rw [st, same]; simp only [c₁, update_of_ne (ne j)]
    · rw [off _ fun j => u j.succ]; exact update_of_ne (u 0).symm ..
theorem ages_round (w w' : Log (layered N.form)) (run) (x : Sit → Command (types Tri Unit) ⊕ Order Tri Unit) (y : Sit → Said Tri)
    (e : w'.events = (List.ofFn fun j => Event.step j run (x j) (y j) []).reverse ++ w.events) (j rid) :
    ages w' j rid = ((y j).2.filter (·.2.1 = rid)).toList.map (·.2.2) ++ ages w j rid := by
  have key (F : Event (layered N.form) → Option ℕ) (v : Option ℕ) (hF : ∀ i, F (.step i run (x i) (y i) []) = if i = j then v else none) :
      (List.ofFn fun j => Event.step j run (x j) (y j) []).reverse.filterMap F = v.toList := by
    have (l : List Sit) (nd : l.Nodup) : l.filterMap (F ∘ fun i => Event.step i run (x i) (y i) []) = if j ∈ l then v.toList else [] := by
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
/-- Each machine holds its shares and a process 0, all marks name the task t, and the numbers of the steps rise. -/
structure At (c : Config (onBytes N)) (sh : Sit → Shares Tri) (ar : List (Request (types Tri Unit))) (t : Task Tri) (a : Sit → Option (Proc Tri)) : Prop where
  state : ∀ i, (c.state i).1 = (sh i, fun _ => 0, 0) ∧ (c.state i).2.armed = ar ∧ (c.state i).2.procs 0 = a i
  events : ∀ e ∈ c.log.events, ∃ i run x y, e = .step i run x y [] ∧ (∀ z ∈ y.2, z.1 = t) ∧ ∀ z, x = .inl z → ar ≠ [] ∧ ∃ r, z = .sign r
  line : ∀ j rid, (ages (asRead c).log j rid).Nodup ∧ ∀ n ∈ ages (asRead c).log j rid, n < (a j).elim 0 (·.age)
variable {o} {c : Config (onBytes N)} {sh ar ar' t a a'}
theorem At.clean (h : At c sh ar t a) (i) : ¬ c.log.Corrupt i := fun u => let ⟨_, _, _, _, e, _⟩ := h.events _ u; nomatch e
theorem At.read (h : At c sh ar t a) : ∀ e ∈ (asRead c).log.events, ∃ i run x y, e = .step i run x y [] ∧ (∀ z ∈ y.2, z.1 = t) ∧ ∀ z, x = .inl z → ∃ r, z = .sign r := fun e m => by
  obtain ⟨e', m', rfl⟩ := List.mem_map.1 m
  obtain ⟨i, run, x, y, rfl, u, v⟩ := h.events _ m'
  exact ⟨i, run, _, y, rfl, u, fun z w => (v z (by cases x <;> cases w; rfl)).2⟩
theorem At.budget (h : At c sh ar t a) {g} (u : g ∈ t.signers) : Budget (asRead c).log := fun _ _ _ _ _ rid _ _ m => by
  obtain ⟨_, _, _, _, e, v, -⟩ := h.read _ m
  cases e
  obtain rfl : _ = t := v _ rfl
  exact ⟨g, u, fun w => (let ⟨_, _, _, _, e, _⟩ := h.read _ w; nomatch e), (h.line g rid).1⟩
/-- A round in which each machine takes its input. -/
theorem At.round (h : At c sh ar t a) (run) (x : Sit → Command (types Tri Unit) ⊕ Bid) (y : Sit → Said Tri) (d : Sit → Desk Tri Unit)
    (e : ∀ i, stepAt o c i (x i) = (y i, d i)) (new : ∀ j z, x j = .inl z → ar = [] ∧ ar' ≠ [] ∧ ∃ r, z = .sign r) (keep : ar ≠ [] → ar' ≠ [])
    (hd : ∀ i, (d i).armed = ar' ∧ (d i).procs 0 = a' i) (hy : ∀ i, ((y i).2 = none ∧ (a i).elim 0 (·.age) ≤ (a' i).elim 0 (·.age)) ∨
      ∃ rid, (y i).2 = some (t, rid, (a i).elim 0 (·.age)) ∧ (a i).elim 0 (·.age) < (a' i).elim 0 (·.age)) :
    ∃ c', ran o (toAll N run x) c = (fun i => (y i).1, c') ∧ c'.log.pub = c.log.pub ∧ At c' sh ar' t a' := by
  obtain ⟨c', r, p, ev, st, -⟩ := ran_tells o id injective_id run x c h.clean fun j l t ⟨_, _, m⟩ => by
    obtain ⟨z, ez⟩ := Sum.isLeft_iff.1 l
    obtain ⟨_, _, _, _, e, -, v⟩ := h.events _ m
    cases e
    exact (v _ rfl).1 (new j z ez).1
  simp only [id, e] at r ev st
  refine ⟨c', r, p, fun i => by rw [st]; exact ⟨(h.state i).1, hd i⟩, fun z m => ?_, fun j rid => ?_⟩
  · rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    rcases m with ⟨j, rfl⟩ | m
    · refine ⟨j, run, x j, y j, rfl, fun z u => ?_, fun z u => (new j z u).2⟩
      rcases hy j with ⟨v, -⟩ | ⟨_, v, -⟩ <;> rw [v] at u <;> cases u
      rfl
    · obtain ⟨i, run, x, y, e, u, v⟩ := h.events _ m
      exact ⟨i, run, x, y, e, u, fun z w => ⟨keep (v z w).1, (v z w).2⟩⟩
  · rw [ages_round (asRead c).log (asRead c').log run (fun j => (x j).map id fun _ => .copy 0 0) y (by
      simp only [asRead, ev, List.map_append, List.map_reverse, List.map_ofFn]; rfl)]
    obtain ⟨nd, lt⟩ := h.line j rid
    rcases hy j with ⟨v, w⟩ | ⟨r', v, w⟩ <;> rw [v]
    · exact ⟨nd, fun n m => (lt n m).trans_le w⟩
    · by_cases u : r' = rid
      · simp only [Option.filter_some, u, decide_true, if_true, Option.toList_some, List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons, List.mem_cons]
        exact ⟨⟨fun m => (lt _ m).false, nd⟩, fun n m => m.elim (fun u => u ▸ w) fun m => (lt n m).trans w⟩
      · simp only [Option.filter_some, u, decide_false, Bool.false_eq_true, if_false, Option.toList_none, List.map_nil, List.nil_append]
        exact ⟨nd, fun n m => (lt n m).trans w⟩
/-- A round in which the processes 0 of s take their bytes and the others refuse them. -/
theorem At.feedSome {a b : Sit → Proc Tri} (h : At c sh ar t (some ∘ a)) (s : Finset Sit) (y : Sit → Feed) (w : Sit → Word Tri)
    (e : ∀ i ∈ s, fed N (table N o) i (sh i) ar (a i) (y i) = some (w i, b i)) (e' : ∀ i ∉ s, fed N (table N o) i (sh i) ar (a i) (y i) = none)
    (ht : ∀ i ∈ s, (b i).t = t ∧ (b i).depth ≠ 0) (nf : ∀ i k z, y i = .online k z → ((a i).quick k).isSome ∨ (a i).memory.phases (k + 1) = none) :
    ∃ c', ran o (toAll N 0 fun i => .inr (.feed 0 (y i))) c = (fun i => if i ∈ s then printed i N.form (faceOf (b i).memory (y i).slot) (w i) else .nothing, c') ∧
      c'.log.pub = c.log.pub ∧ At c' sh ar t (some ∘ fun i => if i ∈ s then { b i with age := (a i).age + 1 } else a i) := by
  obtain ⟨c', r, u⟩ := h.round (o := o) (ar' := ar) (a' := some ∘ fun i => if i ∈ s then { b i with age := (a i).age + 1 } else a i) 0 (fun i => .inr (.feed 0 (y i)))
    (fun i => if i ∈ s then (printed i N.form (faceOf (b i).memory (y i).slot) (w i), some (t, (b i).rid, (a i).age)) else (.nothing, none))
    (fun i => if i ∈ s then { (c.state i).2 with procs := update (c.state i).2.procs 0 (some { b i with age := (a i).age + 1 }) } else (c.state i).2) (fun i => by
      have p0 : (c.state i).2.procs 0 = some (a i) := (h.state i).2.2
      have nf' := not_falls (N := N) (j := i) (l := sh i) (asks (table N o) i) (nf i)
      unfold asks at nf'
      rw [stepAt, show orderAt o c i (.inr (.feed 0 (y i))) = .inr (.feed 0 (y i)) from rfl, (h.state i).1]
      split_ifs with m
      · have e' := e i m
        unfold fed asks at e'
        simp only [Desk.step, Desk.give, p0, Option.elim_some, eval_bind, (h.state i).2.1, e', eval_pure, if_neg (ht i m).2, (ht i m).1, Desk.face, update_self, Option.any_some, nf',
          Bool.false_eq_true, if_false]
      · have e' := e' i m
        unfold fed asks at e'
        simp only [Desk.step, Desk.give, p0, Option.elim_some, eval_bind, (h.state i).2.1, e', eval_pure, Option.any_some, nf', Bool.false_eq_true, if_false, printed])
    nofun id (fun i => by
      dsimp only [Function.comp]; split_ifs
      exacts [⟨(h.state i).2.1, update_self (β := fun _ => Option (Proc Tri)) 0 _ (c.state i).2.procs⟩, (h.state i).2]) fun i => by
      dsimp only [Function.comp]; split_ifs
      exacts [.inr ⟨_, rfl, Nat.lt_succ_self _⟩, .inl ⟨rfl, le_rfl⟩]
  exact ⟨c', r.trans (congrArg (·, c') (funext fun i => by split_ifs <;> rfl)), u⟩
/-- A round in which each process 0 takes a reply of the batch. -/
theorem At.feed {a b : Sit → Proc Tri} (h : At c sh ar t (Option.some ∘ a)) (y : Sit → Bytes) (w : Sit → Word Tri)
    (e : ∀ i, fed N (table N o) i (sh i) ar (a i) (.reply (y i)) = Option.some (w i, b i)) (ht : ∀ i, (b i).t = t ∧ (b i).depth ≠ 0) :
    ∃ c', ran o (toAll N 0 fun i => .inr (.feed 0 (.reply (y i)))) c = (fun i => printed i N.form (faceOf (b i).memory 0) (w i), c') ∧ c'.log.pub = c.log.pub ∧
      At c' sh ar t (Option.some ∘ fun i => { b i with age := (a i).age + 1 }) := by
  simpa only [mem_univ, if_true, Feed.slot] using h.feedSome (o := o) univ (fun i => .reply (y i)) w (fun i _ => e i) (fun i u => (u (mem_univ i)).elim) (fun i _ => ht i) nofun
end MoulinHelped.Sealed.OnBytes.Run
