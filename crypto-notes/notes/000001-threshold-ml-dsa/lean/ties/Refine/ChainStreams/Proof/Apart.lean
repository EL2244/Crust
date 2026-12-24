import Refine.ChainStreams.Proof.Keeps
/-! # What a node does for one peer does not depend on the others -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)

section
variable {K V : Type} [LinearOrder K]
theorem filter_put_pos (q : K → Bool) (m : List (K × V)) {k : K} (v : V) (h : q k) :
    (put m k v).filter (q ·.1) = put (m.filter (q ·.1)) k v := by
  simp only [put, List.filter_append, List.filter_cons, h, if_true]
  rw [List.filter_comm, List.filter_comm (fun x : K × V => decide (k < x.1))]
theorem filter_put_neg (q : K → Bool) {m : List (K × V)} (hm : Rises m) {k : K} (v : V) (h : ¬q k) :
    (put m k v).filter (q ·.1) = m.filter (q ·.1) := by
  have : (put m k v).filter (q ·.1) = (erase m k).filter (q ·.1) := by
    rw [erase_eq hm]; simp only [put, List.filter_append, List.filter_cons, h]; simp
  rw [this, erase, List.filter_filter]
  exact List.filter_congr fun x _ => by by_cases c : x.1 = k <;> simp [c, h]
end

variable {B : ℕ} {P : Type} [LinearOrder P]

theorem look_only {A V : Type} [LinearOrder A] (m : List ((P ×ₗ A) × V)) (q : P) (a : A) :
    look (m.filter fun x => (ofLex x.1).1 = q) (toLex (q, a)) = look m (toLex (q, a)) := by
  simpa using look_filter (fun k : P ×ₗ A => decide ((ofLex k).1 = q)) m (toLex (q, a))
theorem look_peer {V : Type} (m : List (P × V)) (q : P) : look (m.filter (·.1 = q)) q = look m q := by
  simpa using look_filter (fun k : P => decide (k = q)) m q

theorem Streams.each_only (s : Streams P) (q : P) (f g : P → Lane → Lane × List Message) (h : ∀ l, g q l = f q l) :
    (s.only q).each g = ((s.each f).1.only q, (s.each f).2.filter (·.1 = q)) := by
  have a : ∀ m : List ((P ×ₗ ℕ) × Lane),
      ((m.filter fun x => (ofLex x.1).1 = q).map fun x => (x.1, (g (ofLex x.1).1 x.2).1)) =
        (m.map fun x => (x.1, (f (ofLex x.1).1 x.2).1)).filter (fun x => (ofLex x.1).1 = q) ∧
      ((m.filter fun x => (ofLex x.1).1 = q).flatMap fun x => (g (ofLex x.1).1 x.2).2.map ((ofLex x.1).1, ·)) =
        (m.flatMap fun x => (f (ofLex x.1).1 x.2).2.map ((ofLex x.1).1, ·)).filter (·.1 = q) := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih =>
      by_cases c : (ofLex x.1).1 = q
      · simp [c, h, ih.1, ih.2, List.filter_map, Function.comp_def]
      · simp [c, ih.1, ih.2, List.filter_map, Function.comp_def]
  simp only [Streams.each, Streams.only, (a s.lanes).1, (a s.lanes).2]

theorem Streams.want_only {s : Streams P} (h : Rises s.lanes) (q : P) (x : (P ×ₗ Name) × ℕ × ℕ) :
    (s.want x).only q = if (ofLex x.1).1 = q then (s.only q).want x else s.only q := by
  split_ifs with c
  · subst c
    simp only [Streams.want, Streams.only, look_only]
    rw [filter_put_pos (fun k : P ×ₗ ℕ => decide ((ofLex k).1 = (ofLex x.1).1)) _ _ (by simp)]
  · simp only [Streams.want, Streams.only]
    rw [filter_put_neg (fun k : P ×ₗ ℕ => decide ((ofLex k).1 = q)) h _ (by simp [c])]

theorem Streams.wants_only' (w : Wanted P) {s : Streams P} (h : Rises s.lanes) (q : P) :
    (w.foldl Streams.want s).only q = (w.filter fun x => (ofLex x.1).1 = q).foldl Streams.want (s.only q) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldl_cons, ih (h.put _ _), Streams.want_only h]
    by_cases c : (ofLex x.1).1 = q <;> simp [c]

theorem step_only {s : Streams P} (h : s.Good B) (x : Call P) (q : P) :
    match x.only q with
    | some y => step (s.only q) y = ((step s x).1.only q, (step s x).2.1.filter (·.1 = q), (step s x).2.2)
    | none => (step s x).1.only q = s.only q := by
  cases x with
  | keep w =>
    have a := Streams.each_only s q (fun p l => l.prune s.ticks fun n => (look w (toLex (p, n))).isSome)
      (fun p l => l.prune s.ticks fun n => (look (w.filter fun x => (ofLex x.1).1 = q) (toLex (p, n))).isSome)
      fun l => by simp only [look_only]
    have b := Streams.wants_only' w (Streams.pruned_good h w).1.lanes.1 q
    have c := Streams.each_only (w.foldl Streams.want (s.pruned w)) q (fun _ l => l.fill s.ticks s.window chunk)
      (fun _ l => l.fill s.ticks s.window chunk) fun _ => rfl
    rw [b] at c
    have t : (s.only q).ticks = s.ticks := rfl
    simp only [Call.only, step, Streams.keep, t, a, List.filter_append]
    have c1 := congrArg Prod.fst c
    have c2 := congrArg Prod.snd c
    exact Prod.ext c1 (Prod.ext (congrArg (_ ++ ·) c2) rfl)
  | tick =>
    have a := Streams.each_only { s with ticks := s.ticks + 1 } q
      (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0))
      (fun p l => l.tick (s.ticks + 1) s.window ((look (s.busy.filter (·.1 = q)) p).getD 0)) fun l => by rw [look_peer]
    have a1 := congrArg Prod.fst a
    have a2 := congrArg Prod.snd a
    exact Prod.ext a1 (Prod.ext a2 rfl)
  | take p n total place b =>
    by_cases c : p = q
    · subst c
      simp only [Call.only, if_true, step, Streams.take]
      rw [show (s.only p).lanes = s.lanes.filter fun x => (ofLex x.1).1 = p from rfl, look_only]
      split
      · rfl
      · simp only [Streams.only, List.filter_map, Function.comp_def, decide_true, List.filter_true]
        rw [filter_put_pos (fun k : P ×ₗ ℕ => decide ((ofLex k).1 = p)) _ _ (by simp),
          filter_put_pos (fun k : P => decide (k = p)) _ _ (by simp)]
    · simp only [Call.only, if_neg c, step, Streams.take]
      split
      · rfl
      · simp only [Streams.only]
        rw [filter_put_neg (fun k : P ×ₗ ℕ => decide ((ofLex k).1 = q)) h.lanes.1 _ (by simp [c]),
          filter_put_neg (fun k : P => decide (k = q)) h.maps.2.2 _ (by simp [c])]
  | serve p n d a =>
    by_cases c : p = q
    · subst c
      have m : (s.only p).mark p n = s.mark p n := by simp only [Streams.mark, Streams.only, look_only]
      have e : (s.only p).debt p = s.debt p := by simp only [Streams.debt, Streams.only, look_peer, Streams.earned]
      simp only [Call.only, if_true, step, Streams.serve, m, e]
      simp only [Streams.only, List.filter_map, Function.comp_def, decide_true, List.filter_true, Streams.earned]
      rw [filter_put_pos (fun k : P ×ₗ Name => decide ((ofLex k).1 = p)) _ _ (by simp),
        filter_put_pos (fun k : P => decide (k = p)) _ _ (by simp)]
    · simp only [Call.only, if_neg c, step, Streams.serve, Streams.only]
      rw [filter_put_neg (fun k : P ×ₗ Name => decide ((ofLex k).1 = q)) h.maps.1 _ (by simp [c]),
        filter_put_neg (fun k : P => decide (k = q)) h.maps.2.1 _ (by simp [c])]
  | forget held => simp only [Call.only, step, Streams.forget, Streams.only, List.filter_nil]; rw [List.filter_comm]
  | renew n => simp only [Call.only, step, Streams.renew, Streams.only, List.filter_nil]; rw [List.filter_comm]
  | close =>
    simp only [Call.only, step, Streams.close, Streams.only, List.filter_nil, Streams.earned]
    rw [List.filter_comm, List.filter_comm _ _ s.spent]
    rfl

theorem run_only {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B) (q : P) :
    run (s.only q) ((run s xs).2.filterMap (·.1.only q)) = ((run s xs).1.only q,
      (run s xs).2.filterMap fun x => (x.1.only q).map (·, x.2.1.filter (·.1 = q), x.2.2)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have a := step_only h x q
    have b := ih (step_good h (hx x (by simp))).1 fun z hz => hx z (List.mem_cons_of_mem _ hz)
    cases e : x.only q with
    | none =>
      simp only [e] at a
      simp only [run, List.filterMap_cons, e, Option.map_none]
      rw [← a, b]
    | some y =>
      simp only [e] at a
      simp only [run, List.filterMap_cons, e, Option.map_some, a, b]

theorem apart : Holds Apart := fun _ _ _ _ _ h _ hx q => run_only h hx q

end Refine.ChainStreams.Spec
