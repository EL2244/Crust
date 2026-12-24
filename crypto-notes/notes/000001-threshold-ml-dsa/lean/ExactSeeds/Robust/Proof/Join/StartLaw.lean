import ExactSeeds.Robust.Proof.Join.StartNames
/-! # The two games at the start of a batch, written out -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Start
open Classical Finset Function Common Common.Prog Setup
open RobustTools (Extra)
open Engine (memory front parties)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} (H : Bytes → Out) (E : Rho → Mat)
  (cap : ℕ) {a : Rho × Mat} (s : Pair) (hid : G.Streams)

/-- The batches with marks, and the oracles of runs and accounts. -/
def lowLeft (J : Setup Γ G) (h : J.D.Sound) (c : J.extra.Call ⊕ G.Hash ⊕ J.Hash) (u : Tapes J × J.Inner' h × Flags J) :
    PMF (Two (Extra.Call.Ans J.extra) (Two Engine.Hash.Ans Setup.Hash.Ans) c × Tapes J × J.Inner' h × Flags J) :=
  under (fun c w => law (watch c w)) (keeps J.laws) c u
theorem law_engine {J : Setup Γ G} {h : J.D.Sound} (c : J.extra.Call) (T : Tapes J) (w : J.Inner' h × Flags J) :
    lawWith (lowLeft J h) ((engine c).via blind) (T, w) = (law (watch c w)).map fun r => (r.1, T, r.2) := by
  rw [engine, via_call]
  show lawWith (lowLeft J h) (call (.inl c)) (T, w) = _
  rw [lawWith_call]
  show PMF.map _ (lawWith (fun c w => law (watch c w)) ((·, T) <$> call c) w) = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]
  rfl

/-- The state of the parties after party i has joined on the request r. -/
def joinedState (st : (J a.2).State) (i : G.H) (x : (J a.2).E.Name) (rid : (J a.2).E.Dg) (r : BatchReq Γ.N) : (J a.2).State :=
  st.put i { st.party i with
    mind := joins (st.party i).mind (st.party i).books.length r
    books := (st.party i).books ++ [⟨x, (st.party i).salts, rid, r, [], none⟩] }
/-- The answer and the state of the parties, from the answer of the batches. -/
def hostAfter (st : (J a.2).State) (i : G.H) (x : (J a.2).E.Name) (r : BatchReq Γ.N) : (J a.2).extra.Answer → (J a.2).Answer × (J a.2).State
  | .started rid d => (.batch (.started rid d), joinedState st i x rid r)
  | _ => (.refused, st)

section Left
variable {u : Left J h a} {i : G.H} {x : (J a.2).E.Name}
theorem left_eq : left J h H a s hid (.inr (.start i x)) u = (lawWith (lowLeft (J a.2) (h a.2))
    ((Setup.host H a s (Classical.arbitrary _) (moved hid) (.inr (.start i x)) u.1.st).via blind) u.2).map
      fun r => (r.1.1, { u.1 with st := r.1.2 }, r.2) := by
  show PMF.map _ (lawWith (lowLeft (J a.2) (h a.2)) (_ <$> _) u.2) = _
  rw [lawWith_map, PMF.map_comp]
  rfl
theorem left_none (e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) = none) :
    left J h H a s hid (.inr (.start i x)) u = .pure (.refused, u) := by
  simp only [left_eq, Setup.host, e, Option.elim_none, via_pure, lawWith_pure, PMF.pure_map]
variable {r : BatchReq Γ.N} (e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) = some r)
include e
theorem left_refused {p : Local Γ} (k : rules (J := J a.2) H a s i ((u.1.st.party i).books.map (·.req) ++ [r])
    (.join i (u.1.st.party i).books.length) (u.1.st.party i).mind = pure (.refused, p)) :
    left J h H a s hid (.inr (.start i x)) u = .pure (.refused, u) := by
  simp only [left_eq, Setup.host, e, Option.elim_some, k, pure_bind, via_pure, lawWith_pure, PMF.pure_map]
variable (k : rules (J := J a.2) H a s i ((u.1.st.party i).books.map (·.req) ++ [r]) (.join i (u.1.st.party i).books.length)
  (u.1.st.party i).mind = pure (.done, joins (u.1.st.party i).mind (u.1.st.party i).books.length r))
include k
theorem host_done (t streams) : Setup.host H a s t streams (.inr (.start i x)) u.1.st =
    hostAfter u.1.st i x r <$> engine (.inr (.start ((J a.2).holder i) x ())) := by
  simp only [Setup.host, e, Option.elim_some, k, pure_bind, ← bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  cases y <;> rfl
theorem left_untaken (ht : ∀ y, ¬ Taken u.2.2.1 ((J a.2).holder i) x y) :
    left J h H a s hid (.inr (.start i x)) u = .pure (.refused, u) := by
  rw [left_eq, host_done H s e k, via_map, lawWith_map]
  obtain ⟨st, T, w, φ⟩ := u
  rw [law_engine, law_watch_refused ht]
  simp only [PMF.pure_map, hostAfter]
theorem left_taken {y} (ht : Taken u.2.2.1 ((J a.2).holder i) x y) :
    left J h H a s hid (.inr (.start i x)) u = (nameLaw u.2.2.1.desk.table x).bind fun rid =>
      (restLaw ((J a.2).holder i) x u.2.2.1 rid).map fun m =>
      let z := innerAfter u.2.2.1 ((J a.2).holder i) x y rid m
      let φ := marksAfter u.2.2.2 ((J a.2).holder i) x u.2.2.1.desk (deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid)
      ((hostAfter u.1.st i x r z.1).1, { u.1 with st := (hostAfter u.1.st i x r z.1).2 }, u.2.1, z.2, φ) := by
  rw [left_eq, host_done H s e k, via_map, lawWith_map]
  obtain ⟨st, T, w, φ⟩ := u
  rw [law_engine, law_watch_taken ht]
  simp only [PMF.map_bind, PMF.map_comp]
  rfl
end Left

/-- The names after the input x has its batch in the ideal game. -/
def namesWith {α : Type} (names : List α) (x : α) : List α := if x ∈ names then names else names ++ [x]
/-- The ideal game after the input x has its batch, with the request r if it is new. -/
def idealWith (names : List (J a.2).E.Name) (x : (J a.2).E.Name) (r : BatchReq Γ.N) (z : Ideal J h) : Ideal J h :=
  if x ∈ names then z else
    ({ z.1 with reqs := z.1.reqs ++ [r] }, { z.2.1 with batches := z.2.1.batches ++ [⟨r, false, false, false⟩] }, z.2.2)
/-- The public memory after a join on batch b. -/
def voided (m : G.Mem (rule J h)) (b : ℕ) : G.Mem (rule J h) := { m with offers := fun g => (m.offers g).filter (·.b ≠ b) }

theorem below_name (r : BatchReq Γ.N) (z : Ideal J h) (T : Tape G) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.plain (.name r))) (z, T, ()) = .pure (.plain .done,
      ({ z.1 with reqs := z.1.reqs ++ [r] }, { z.2.1 with batches := z.2.1.batches ++ [⟨r, false, false, false⟩] }, z.2.2), T, ()) := by
  rw [ask, lawWith_call]
  exact PMF.pure_map _ _
theorem below_join (i : G.H) (b : ℕ) (z : Ideal J h) (T : Tape G) {o st}
    (k : memory (G := G) (Q := Empty ⊕ G.Hash) (R := Two (fun _ => Unit) Engine.Hash.Ans) (rule J h) cap
      (fun z => pure (H z)) a s (.join i b) z.2.1 = pure (o, st)) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.plain (.join i b))) (z, T, ()) =
      .pure (.plain o, (voided z.1 b, st, z.2.2), T, ()) := by
  rw [ask, lawWith_call]
  show PMF.map _ (lawWith _ ((fun y => (Engine.Answer.plain y.1, voided z.1 b, y.2)) <$> (fun r => (r.1, r.2, z.2.2)) <$>
    memory (G := G) (Q := Empty ⊕ G.Hash) (R := Two (fun _ => Unit) Engine.Hash.Ans) (rule J h) cap
      (fun z => pure (H z)) a s (.join i b) z.2.1) _) = _
  rw [k]
  exact PMF.pure_map _ _

section Right
variable {v : Right J h a} {i : G.H} {x : (J a.2).E.Name}
theorem right_none (e : (J a.2).request x (v.1.names.idxOf x) (fun rid => v.1.number i <$> byName (v.1.books i) rid) = none) :
    right J h H E cap a s hid (.inr (.start i x)) v = .pure (.refused, v) := by
  simp only [right, under, clerk, e, Option.elim_some, Option.elim_none, lawWith_pure, PMF.pure_map]
variable {r r' : BatchReq Γ.N}
  (e : (J a.2).request x (v.1.names.idxOf x) (fun rid => v.1.number i <$> byName (v.1.books i) rid) = some r)
  (e' : (J a.2).request x (v.1.books i).length (byName (v.1.books i)) = some r')
include e e'
theorem right_untaken (ht : ∀ y, ¬ Taken v.1.inner ((J a.2).holder i) x y) :
    right J h H E cap a s hid (.inr (.start i x)) v = .pure (.refused, v) := by
  simp only [right, under, clerk, e, e', Option.elim_some, Option.elim_none, lawWith_seq, Clerk.engine, lawWith_map]
  rw [law_simulate_refused _ _ ht]
  simp only [PMF.pure_map, PMF.pure_bind, lawWith_pure]
/-- The reduction after party i has joined. -/
def joinedClerk (k : Clerk J h a.2) (i : G.H) (x : (J a.2).E.Name) (rid : (J a.2).E.Dg) (r : BatchReq Γ.N)
    (w : (J a.2).Inner' (h a.2)) : Clerk J h a.2 :=
  { k with
    inner := w, names := namesWith k.names x, books := update k.books i (k.books i ++ [⟨x, k.salts i, rid, r, [], none⟩])
    waits := update k.waits i (update (k.waits i) (k.books i).length true) }
/-- The answer and the state on the side of the reduction, from the step on the simulated batches and the answer to the join. -/
def rightAfter (v : Right J h a) (i : G.H) (x : (J a.2).E.Name) (r : BatchReq Γ.N) (o : Robust.Answer (rule J h)) (ideal : Ideal J h) :
    (J a.2).extra.Answer × (J a.2).Inner' (h a.2) → (J a.2).Answer × Right J h a
  | (.started rid d, w) => if o = .done then (.batch (.started rid d), joinedClerk v.1 i x rid r w, ideal, v.2.2.1, ())
      else (.refused, { v.1 with names := namesWith v.1.names x }, ideal, v.2.2.1, ())
  | _ => (.refused, v)
theorem right_taken {y} (ht : Taken v.1.inner ((J a.2).holder i) x y) {o st}
    (k : memory (G := G) (Q := Empty ⊕ G.Hash) (R := Two (fun _ => Unit) Engine.Hash.Ans) (rule J h) cap
      (fun z => pure (H z)) a s (.join i (v.1.names.idxOf x)) (idealWith v.1.names x r v.2.1).2.1 = pure (o, st))
    (ho : o = .done ∨ o = .refused) :
    right J h H E cap a s hid (.inr (.start i x)) v = (nameLaw v.1.inner.desk.table x).bind fun rid =>
      (restLaw ((J a.2).holder i) x v.1.inner rid).map fun m =>
        rightAfter v i x r' o (voided (idealWith v.1.names x r v.2.1).1 (v.1.names.idxOf x), st, (idealWith v.1.names x r v.2.1).2.2)
          (innerAfter v.1.inner ((J a.2).holder i) x y rid m) := by
  obtain ⟨kk, z, T, ⟨⟩⟩ := v
  simp only [right, under, clerk, e, e', Option.elim_some, Option.elim_none, lawWith_seq, Clerk.engine, lawWith_map]
  rw [law_simulate_taken _ _ ht]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun rid => congrArg _ (funext fun m => ?_))
  simp only [Function.comp, innerAfter]
  dsimp only at k
  by_cases f : Free kk.inner.desk.state.1 ((J a.2).holder i) x y rid
  swap
  · simp only [if_neg f, lawWith_pure, PMF.pure_map, rightAfter]
  simp only [if_pos f]
  by_cases hx : x ∈ kk.names
  · simp only [idealWith, namesWith, joinedClerk, rightAfter, if_pos hx, pure_bind, lawWith_seq] at k ⊢
    rw [below_join H E cap s hid i _ _ T k]
    rcases ho with rfl | rfl
    · simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, if_true]
    · simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, reduceCtorEq, if_false]
  · simp only [idealWith, namesWith, joinedClerk, rightAfter, if_neg hx, lawWith_seq, lawWith_map, below_name, PMF.pure_map,
      PMF.pure_bind] at k ⊢
    rw [below_join H E cap s hid i _ (_, _, _) T k]
    rcases ho with rfl | rfl
    · simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, if_true]
    · simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, reduceCtorEq, if_false]
end Right
end ExactSeeds.Robust.Join.Proof.Start
