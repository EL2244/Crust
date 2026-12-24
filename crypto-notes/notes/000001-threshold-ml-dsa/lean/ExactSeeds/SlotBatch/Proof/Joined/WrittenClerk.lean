import ExactSeeds.SlotBatch.Proof.Joined.WrittenEngine
import ExactSeeds.SlotBatch.Proof.Joined.WrittenFront
import ExactSeeds.SlotBatch.Proof.Redraw
/-! # The reduction offers only values on which both draws agree -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Lined
open Classical Finset Function Common Setup
open SlotRuns (Engine)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat} {W : World}

/-- Two requests make as many new parts and gates. -/
def Sized {N : ℕ} (r r' : BatchReq N) : Prop := r.kept = r'.kept ∧ r.fresh = r'.fresh ∧ r.gates = r'.gates
/-- The names, the requests `l` in the ideal game, the records and the pages fit together. -/
structure Filed (w : Clerk J h A) (l : List (BatchReq Γ.N)) : Prop where
  length : l.length = w.names.length
  request : ∀ (b : ℕ) x, w.names[b]? = some x → ∃ r y, l[b]? = some r ∧ (J A).order x = some y ∧ Sized r y.r
  records : ∀ rid p, heads w.inner.desk.state.1 rid = some p → p.1 ∈ w.names ∧ (J A).X.parse p.1 = some p.2
  pages : PagesFair (J A).π.reading (heads w.inner.desk.state.1) w.inner.pages

theorem agree (sound : (J A).D.batch.Sound) {r r' : BatchReq Γ.N} {z : ((J A).ρ (h A)).Z} (s : Sized r z.1.r)
    (o : z.2 ∈ (Batch.openings (J A).D.batch z.1.r).support) : Agree (lineByLine J h) r ⟨A, z, r'⟩ := fun m hk hf hg =>
  congrArg (Functor.map _) (SlotBatch.Proof.Batch.coins_eq (m := residues r' m) sound o (s.1 ▸ hk) (s.2.1 ▸ hf) (s.2.2 ▸ hg))
theorem sized_request {x b number r} (e : (J A).request x b number = some r) : ∃ y, (J A).order x = some y ∧ Sized r y.r := by
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact ⟨y, hy, rfl, rfl, rfl⟩

abbrev watching (W : World) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) := offers (lineByLine J h) (W.Q ⊕ G.Hash) G
/-- The call passes the test, and names no batch. -/
abbrev Fit (l : List (BatchReq Γ.N)) (x : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h)) : Prop :=
  (watching W J h).ok x l ∧ (watching W J h).next x l = l
variable {w : Clerk J h A} {l : List (BatchReq Γ.N)}
theorem backs (sound : (J A).D.batch.Sound) (f : Filed w l) : Backs (Fit l) (w.back W) (heads w.inner.desk.state.1) where
  offer y := fun ⟨p, hp, e, o⟩ => by
    refine ⟨⟨?_, rfl⟩, fun a => by cases a <;> first | trivial | exact fun _ _ => trivial⟩
    obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨mem, parse⟩ := f.records _ _ hp
    obtain ⟨r, y', hr, ord, s⟩ := f.request _ _ (List.getElem?_idxOf mem)
    refine ⟨r, by simpa only [hR, Option.elim_some] using hr, agree sound ?_ o⟩
    have : (J A).π.get R.req.prog = some y' := by simpa only [order, parse, Option.bind_some] using ord
    rw [e]
    simpa only [Prep.Design.Picker.reading, this, Option.elim_some] using s
  go _ _ _ := ⟨⟨trivial, rfl⟩, fun _ => trivial⟩
  spoil _ _ _ := Safe.seq (p := ask J h W _) ⟨⟨trivial, rfl⟩, fun _ => trivial⟩ fun a => by split <;> trivial
theorem engine_fit (sound : (J A).D.batch.Sound) (f : Filed w l) (c) (n : ∀ i x p, c ≠ .start i x p) :
    Safe (Fit l) (fun y => Filed y.2 l) (w.engine W c) :=
  Safe.map ((fair_simulate sound (backs sound f) f.pages c n).weaken fun _ q => ⟨f.length, f.request, q.1 ▸ f.records, q.1 ▸ q.2⟩)
theorem Filed.same {w' : Clerk J h A} (f : Filed w l) (i : w'.inner = w.inner) (n : w'.names = w.names) : Filed w' l :=
  ⟨n ▸ f.length, n ▸ f.request, n ▸ i ▸ f.records, i ▸ f.pages⟩
theorem ends_fit (f : Filed w l) (i n B out) : Safe (Fit l) (fun y => Filed y.2 l) (w.ends W i n B out) := by
  refine Safe.seq (p := ask J h W _) ⟨⟨trivial, rfl⟩, fun _ => trivial⟩ fun _ => Safe.seq ?_ fun _ => Safe.pure (f.same rfl rfl)
  have fold (u : List (Protocol.Ask Γ.N (rule J h))) (q : ∀ x ∈ u, ∀ r, x ≠ .name r) (a) :
      Safe (Fit l) (fun _ => True) (u.foldlM (fun _ x => ask J h W (.plain x)) a) := by
    induction u generalizing a with
    | nil => trivial
    | cons x u ih =>
      rw [List.foldlM_cons]
      refine ⟨⟨trivial, ?_⟩, ih fun y hy => q y (List.mem_cons_of_mem _ hy)⟩
      cases x <;> first | rfl | exact (q _ List.mem_cons_self _ rfl).elim
  refine fold _ (fun x hx r e => ?_) _
  subst e
  cases out <;> simp [unused] at hx

theorem clerk_holds (sound : (J A).D.batch.Sound) (f : Filed w l) (x : (J A).Calls) :
    (watching W J h).Holds (fun r l' => Filed r.2 l') (clerk W x w) l := by
  have calm {α : Type} {p : G.Caller (rule J h) W (α × Clerk J h A)} (s : Safe (Fit l) (fun y => Filed y.2 l) p) :
      (watching W J h).Holds (fun r l' => Filed r.2 l') p l := (Watch.Holds.of_safe s).mono fun _ _ q => q.2 ▸ q.1
  have eng {w : Clerk J h A} (f : Filed w l) (c n) := engine_fit (W := W) sound f c n
  have wait {i n} {k : (J A).Book → G.Caller (rule J h) W ((J A).Answer × Clerk J h A)}
      (hk : ∀ B, Safe (Fit l) (fun y => Filed y.2 l) (k B)) : Safe (Fit l) (fun y => Filed y.2 l)
        (if w.waits i n then (w.books i)[n]?.elim (pure (.refused, w)) k else pure (.refused, w)) :=
    Safe.ite (fun _ => by cases (w.books i)[n]?; exacts [f, hk _]) fun _ => f
  rcases x with (z | z) | x
  · exact calm (eng f (.hash z) fun _ _ _ e => by cases e)
  · exact calm ⟨⟨trivial, rfl⟩, fun _ => f⟩
  cases x with
  | fix table streams key =>
    exact calm (Safe.ite (fun _ => Safe.seq (p := ask J h W _) ⟨⟨trivial, rfl⟩, fun _ => trivial⟩ fun _ =>
      Safe.map ((eng f (.fix table) fun _ _ _ e => by cases e).weaken fun _ q => q.same rfl rfl)) fun _ => f)
  | draw i => exact calm ((eng f _ fun _ _ _ e => by cases e).bind fun ⟨a, _⟩ q => by cases a; exacts [q, q.same rfl rfl])
  | join i n y | round i n y =>
    exact calm (wait fun B => (eng f _ fun _ _ _ e => by cases e).bind fun ⟨a, _⟩ q => by cases a <;> first | exact ends_fit q .. | exact q)
  | verdict i n y => exact calm (wait fun B => (eng f _ fun _ _ _ e => by cases e).bind fun _ q => (eng q _ fun _ _ _ e => by cases e).bind fun _ q => ends_fit q ..)
  | fail i n => exact calm (wait fun B => ends_fit f ..)
  | approve | approved | reply | closeRun => exact calm ⟨⟨trivial, rfl⟩, fun _ => f⟩
  | restart => exact calm ⟨⟨trivial, rfl⟩, fun _ => f.same rfl rfl⟩
  | run i r =>
    refine calm ?_
    simp only [clerk]
    cases own (w.books i) r
    · exact f
    · exact Safe.ite (fun _ => ⟨⟨trivial, rfl⟩, fun _ => f⟩) fun _ => f
  | closeAttempt i x | drop i k x =>
    refine calm ?_
    simp only [clerk]
    cases item (w.books i) x
    exacts [f, ⟨⟨trivial, rfl⟩, fun _ => f⟩]
  | start i x =>
    simp only [clerk]
    cases e : (J A).request x (w.names.idxOf x) fun rid => w.number i <$> byName (w.books i) rid with
    | none => exact f
    | some r =>
      obtain ⟨y, ord, s⟩ := sized_request e
      refine Watch.Holds.bind (Watch.Holds.of_safe (P := fun y => Adds (J A).X x (heads w.inner.desk.state.1)
        (heads y.2.inner.desk.state.1) ∧ y.2.inner.pages = w.inner.pages)
        (Safe.map (fair_start (backs sound f) f.pages _ x ()))) fun ⟨a, w'⟩ l' ⟨⟨adds, pg⟩, e'⟩ => ?_
      subst e'
      rcases a with _ | ⟨rid, macs⟩
      · exact f
      have last {names l''} (g : Filed { w with names := names } l'') (m : x ∈ names) :
          (watching W J h).Holds (fun r l' => Filed r.2 l') (ask J h W (.plain (.join i (w.names.idxOf x))) >>= fun
            | .plain .done => pure (Answer.named rid macs, { w' with
                names := names, books := update w.books i (w.books i ++ [⟨x, w.salts i, rid, r, none⟩])
                waits := update w.waits i (update (w.waits i) (w.books i).length true) })
            | _ => pure (.refused, { w with names := names })) l'' := by
        refine Watch.Holds.bind (mid := fun _ m => m = l'') (p := ask J h W _) ⟨trivial, fun _ => rfl⟩ fun a _ e => ?_
        subst e
        split
        · refine ⟨g.length, g.request, fun rid p q => (adds.2 _ _ q).elim (g.records _ _) fun c => ⟨c.1 ▸ m, c.1 ▸ c.2⟩,
            fun rid y q => ?_⟩
          obtain ⟨p, a, b⟩ := g.pages rid y (pg ▸ q)
          exact ⟨p, adds.1 _ _ a, b⟩
        · exact g
      dsimp only
      split
      · exact last f ‹_›
      · refine ⟨trivial, fun _ => last ⟨by simp [offers, f.length], fun b x' q => ?_,
          fun rid p q => ⟨List.mem_append_left _ (f.records _ _ q).1, (f.records _ _ q).2⟩, f.pages⟩ (by simp)⟩
        show ∃ r' y', (l' ++ [r])[b]? = _ ∧ _
        rcases Nat.lt_or_ge b w.names.length with c | c
        · rw [List.getElem?_append_left c] at q
          rw [List.getElem?_append_left (f.length ▸ c)]
          exact f.request _ _ q
        · rw [List.getElem?_append_right c] at q
          rw [List.getElem?_append_right (f.length ▸ c), f.length]
          cases k : b - w.names.length with
          | zero => rw [k] at q; cases q; exact ⟨r, y, rfl, ord, s⟩
          | succ n => rw [k] at q; cases q
theorem through_holds (sound : (J A).D.batch.Sound) {α : Type} (B : (J A).Caller α) :
    (watching W J h).Holds (fun _ _ => True) (through J h W A B) [] :=
  Watch.Holds.map (((Watch.Holds.any B).serve (I := fun w _ l => Filed w l) (fun x _ _ _ _ f => clerk_holds sound f x)
    ⟨rfl, fun _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩).mono fun _ _ _ => trivial)
end ExactSeeds.SlotBatch.Joined.Proof.Lined
