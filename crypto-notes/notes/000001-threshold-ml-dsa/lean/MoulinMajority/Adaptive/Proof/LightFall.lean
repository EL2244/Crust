import MoulinMajority.Adaptive.Proof.LightPatch
/-! # The light simulator: falls and disclosures -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kept G} {U : Ghost G} {rows : Rows G} {I : SessionId G} {j : Party G}

theorem Stays.trans {K} {k' k'' : Kept G} (h : Stays k K k') (h' : Stays k' (keys k'.z.w) k'') : Stays k K k'' :=
  ⟨h'.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
/-- The state after the patches of the sessions l. -/
def Kept.patches (k : Kept G) (D : Finset (Party G)) (j : Party G) (l : List ℕ) : Kept G :=
  { k with z := (l.foldl (Stand.patchAt D j) (k.z, k.n)).1, n := (l.foldl (Stand.patchAt D j) (k.z, k.n)).2 }
theorem patches_full (hG : G.Fit) (D : Finset (Party G)) (l : List ℕ) (i : Inv k) :
    l.foldl (Stand.patchAt D j) (full k U) = full (k.patches D j l) U ∧ Stays k (keys k.z.w) (k.patches D j l) := by
  induction l generalizing k with
  | nil => exact ⟨rfl, i, rfl, rfl, rfl⟩
  | cons no l ih =>
    have s := patch_stays i D j no
    rw [List.foldl_cons, patch_full hG i]
    exact ⟨(ih s.1).1, s.trans (ih s.1).2⟩

/-- The state after the fall of j, with the rows that it showed. -/
def Kept.fell (k : Kept G) (j : Party G) (rows : Rows G) : Kept G := ⟨k.z.without j, k.n, rows, k.owed ∪ owes k.z j⟩
theorem sid_some {d : Transcript G} (h : d.past ≠ []) : ∃ I, d.sid = some I := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using h)
theorem sid_none {d : Transcript G} (h : d.past = []) : d.sid = none := by simp [Transcript.sid, h]
theorem Sane.seat {w : World G} {n owed} (h : Sane w n owed) {a} (m : a ∈ w.runs) : a.party ∈ seats a.transcript.task :=
  let ⟨c, e⟩ := List.mem_iff_getElem?.1 m; (h.runs c a e).seat
theorem Sane.key {w : World G} {n owed} (h : Sane w n owed) {a} (m : a ∈ w.runs) (e : a.transcript.sid = some I) : I ∈ keys w :=
  let ⟨c, u⟩ := List.mem_iff_getElem?.1 m; ((h.runs c a u).named I e).2
theorem mem_bad {F : Finset (Party G)} {p : Party G} : p ∈ @Setup.corrupt (Bad.of F) G ↔ p ∈ F := by
  simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, m, e⟩ => Fin.ext e ▸ m, fun m => ⟨p, m, rfl⟩⟩
theorem named_fell (i : Inv k) (V) {a} (m : a ∈ k.z.w.runs) (p : Party G) : letI := Bad.of k.z.fallen
    (if a.transcript.past ≠ [] ∧ (p = j ∨ a.party = j) then some (((fill k.owed V k.z.w).own (fillRun k.owed V a)).streams p)
      else (fillRun k.owed V a).own.1.named p) =
    (if a.transcript.past ≠ [] ∧ (p = j ∨ a.party = j) then some ((k.z.w.own a).streams p) else a.own.1.named p).map fun x =>
      a.transcript.sid.elim x fun I => if p ∉ seats I.1 ∧ (I, a.party, p) ∈ k.owed ∪ owes k.z j then (V I a.party p, V I p a.party) else x := by
  let _ := Bad.of k.z.fallen
  by_cases b : a.transcript.past = []
  · simp [b, fillRun, sid_none b]
  obtain ⟨I, e⟩ := sid_some b
  by_cases c : p = j ∨ a.party = j
  swap
  · have n : (I, a.party, p) ∉ owes k.z j := fun q => c q.1
    simp only [c, and_false, if_false, fillRun, e, Option.elim, Set.mem_union, n, or_false]
  rw [if_pos ⟨b, c⟩, if_pos ⟨b, c⟩, Option.map_some, e, Option.elim]
  refine congrArg some ?_
  by_cases s : p ∈ seats I.1
  · rw [if_neg fun q => q.1 s]
    exact (own_near k.owed V k.z.w (i.seat m)).keys p (rid_task e ▸ s)
  have one {b} (mb : b ∈ k.z.w.runs) (x : b.party = a.party) (y : b.transcript.sid = some I) : b = a := i.unique mb m x y e
  obtain ⟨T, t⟩ := Option.isSome_iff_exists.1 (mem_keys.1 (i.key m e))
  simp only [World.own, fillRun, e, Option.bind_some, lookup_fill, t, Option.map_some, Option.getD_some, Option.elim, s, not_false_iff,
    true_and, and_false, false_and, if_false, Set.mem_union]
  cases u : a.own.1.named p with
  | some x =>
    have n : (I, a.party, p) ∉ owes k.z j := fun ⟨_, _, b, mb, x, y, z⟩ => by rw [one mb x y, u] at z; cases z
    simp only [Option.map_some, Option.getD_some, n, or_false]
  | none =>
    have n : (I, a.party, p) ∉ k.owed := fun q => let ⟨b, mb, x, y, z⟩ := i.noted _ q; z (one mb x y ▸ u)
    simp only [Option.map_none, Option.getD_none, n, false_or]
    by_cases f : p ∈ k.z.fallen
    · have g : p ∈ G.corrupt := mem_bad.2 f
      rw [if_pos g, if_pos g, if_neg fun q : (I, a.party, p) ∈ owes k.z j => q.2.1 f]
    · have g : p ∉ G.corrupt := fun x => f (mem_bad.1 x)
      rw [if_neg g, if_pos (show (I, a.party, p) ∈ owes k.z j from ⟨c, f, a, m, rfl, e, u⟩)]
theorem without_full (i : Inv k) : ((full k U).1.without j, (full k U).2) = full (k.fell j rows) U := by
  refine Prod.ext ?_ rfl
  simp only [full, Stand.without, Kept.fell, fill, List.map_map]
  congr 2
  refine List.map_congr_left fun a m => ?_
  simp only [comp]
  have := funext (named_fell (j := j) i U.tables m)
  simp only [fillRun] at this ⊢
  congr 3
theorem fell_inv (i : Inv k) : Inv (k.fell j rows) := by
  refine ⟨fun c a u => ?_, i.count, i.passed, i.moved, fun y m => ?_⟩
  · obtain ⟨b, e, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans u)
    have g := i.runs c b e
    refine ⟨g.ok, g.seat, fun f hf => g.flow f ?_, g.named⟩
    dsimp only at hf
    split_ifs at hf
    · cases hf
    · exact hf
  · obtain ⟨a, ma, x, e, z⟩ : ∃ a ∈ k.z.w.runs, a.party = y.2.1 ∧ a.transcript.sid = some y.1 ∧
        (a.own.1.named y.2.2 ≠ none ∨ y.2.2 = j ∨ a.party = j) := by
      rcases m with m | ⟨c, -, a, ma, x, e, -⟩
      · obtain ⟨a, ma, x, e, z⟩ := i.noted y m; exact ⟨a, ma, x, e, .inl z⟩
      · exact ⟨a, ma, x, e, .inr (x ▸ c)⟩
    refine ⟨_, List.mem_map_of_mem ma, x, e, ?_⟩
    dsimp only
    split_ifs with q
    · nofun
    · exact z.elim id fun c => (q ⟨fun b => (by rw [sid_none b] at e; cases e), c⟩).elim

/-- The ghosts and the rows give the same streams between p and the parties outside session I. -/
def Agrees (U : Ghost G) (rows : Rows G) (I : SessionId G) (p : Party G) : Prop :=
  ∀ i ∉ seats I.1, U.tables I p i = rows.table I p i ∧ U.tables I i p = rows.table I i p
theorem Fair.agrees {K Λ} (h : Fair K rows Λ) (m : U ∈ Λ.support) (e : (rows.lookup (I, j)).isSome) : Agrees U rows I j := fun i hi => by
  obtain ⟨v, u⟩ := Option.isSome_iff_exists.1 e
  have := h.fits U m I j v u i hi
  simp only [Rows.table, Ghost.tables, if_pos (h.within I j e).2, if_neg hi, u, Option.getD_some, ← this, and_self]
theorem fillRun_shown (owed : Owed G) {a : PrepRun G} (h : ∀ I ∈ a.transcript.sid, Agrees U rows I a.party) :
    fillRun owed U.tables a = fillRun owed rows.table a := by
  simp only [fillRun]
  congr 3
  funext p
  refine congrArg (Option.map · _) (funext fun x => ?_)
  cases e : a.transcript.sid with
  | none => rfl
  | some I =>
    simp only [Option.elim]
    split_ifs with c
    · rw [(h I e p c.1).1, (h I e p c.1).2]
    · rfl
theorem history_full (i : Inv k) (h : ∀ I ∈ keys k.z.w, j ∈ seats I.1 → Agrees U rows I j) :
    (full k U).1.history j = Stand.history { k.z with w := fill k.owed rows.table k.z.w } j := by
  simp only [full, Stand.history, fill, List.filter_map, List.map_map]
  congr 1
  · refine List.map_congr_left fun y m => ?_
    obtain ⟨m, s⟩ := List.mem_filter.1 m
    have s : j ∈ seats y.1.1 := by simpa [seats] using s
    have u := h y.1 (List.mem_map_of_mem (List.mem_reverse.2 m)) s
    refine Prod.ext rfl (funext fun p => ?_)
    by_cases c : p ∈ seats y.1.1
    · simp only [comp, s, c, and_self, if_true]
    · simp only [comp, c, and_false, false_and, if_false, (u p c).1, (u p c).2]
  · refine List.map_congr_left fun a m => ?_
    obtain ⟨ma, s⟩ := List.mem_filter.1 m
    obtain rfl : a.party = j := of_decide_eq_true s
    exact congrArg (·.own) (fillRun_shown _ fun I e => h I (i.key ma e) (rid_task e ▸ i.seat ma))
theorem streams_shown [Bad] (owed : Owed G) (w : World G) {a : PrepRun G} (e : a.transcript.sid = some I) (m : a.party ∈ seats I.1)
    (h : Agrees U rows I a.party) : ((fill owed U.tables w).own (fillRun owed U.tables a)).streams =
      ((fill owed rows.table w).own (fillRun owed rows.table a)).streams := by
  rw [fillRun_shown owed fun J u => (Option.some.inj (e.symm.trans u)) ▸ h]
  funext p
  have e' : (fillRun owed rows.table a).transcript.sid = some I := e
  have p' : (fillRun owed rows.table a).party = a.party := rfl
  simp only [World.own, e', p', Option.bind_some, lookup_fill]
  cases w.tables.lookup I with
  | none => rfl
  | some T =>
    by_cases c : p ∈ seats I.1
    · simp only [Option.map_some, Option.getD_some, m, c, and_self, if_true]
    · simp only [Option.map_some, Option.getD_some, c, and_false, false_and, if_false, (h p c).1, (h p c).2]

/-- The state after run number c, which is a, was told to abort. -/
def Kept.halted (k : Kept G) (c : ℕ) (a : PrepRun G) : Kept G :=
  { k with z := { k.z with w := { k.z.w with runs := k.z.w.runs.set c { a with wait := none } } } }
theorem halted_stays (i : Inv k) {c a} (e : k.z.w.runs[c]? = some a) : Stays k (keys k.z.w) (k.halted c a) := by
  refine ⟨⟨fun n b u => ?_, i.count, i.passed, i.moved, fun y m => ?_⟩, rfl, rfl, rfl⟩
  · have u : (k.z.w.runs.set c { a with wait := none })[n]? = some b := u
    rw [List.getElem?_set] at u
    split_ifs at u with p q
    · cases u; subst p; exact let g := i.runs c a e; ⟨g.ok, g.seat, nofun, g.named⟩
    · exact i.runs n b u
  · obtain ⟨b, mb, x⟩ := i.noted y m
    obtain ⟨n, u⟩ := List.mem_iff_getElem?.1 mb
    by_cases p : c = n
    · subst p
      obtain rfl : a = b := Option.some.inj (e.symm.trans u)
      exact ⟨_, List.mem_iff_getElem?.2 ⟨c, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1⟩, x⟩
    · exact ⟨b, List.mem_iff_getElem?.2 ⟨n, (List.getElem?_set_ne p).trans u⟩, x⟩
/-- An abort shows nothing, or it shows the row of a run that has begun. -/
theorem abort_cases (i : Inv k) (c : ℕ) : ∃ k', Stays k (keys k.z.w) k' ∧
    ((answer (.move (.abort c)) k = pure (.quiet, k') ∧ ∀ U, Sim.answer ∅ (.move (.abort c)) (full k U) = pure (.quiet, full k' U)) ∨
    ∃ (I : SessionId G) (p : Party G) (F : (SessionId G → Table G) → Response G), I ∈ keys k.z.w ∧ p ∈ seats I.1 ∧
      answer (.move (.abort c)) k = (fun rows => (F rows.table, { k' with rows := rows })) <$> draw p k.rows I ∧
      (∀ U, Sim.answer ∅ (.move (.abort c)) (full k U) = pure (F U.tables, full k' U)) ∧
      (∀ U rows, Agrees U rows I p → F U.tables = F rows.table) ∧ ∀ V, ∃ a b, F V = .disclosed a b) := by
  have runs (U : Ghost G) : (full k U).1.w.runs[c]? = k.z.w.runs[c]?.map (fillRun k.owed U.tables) := List.getElem?_map ..
  cases e : k.z.w.runs[c]? with
  | none =>
    refine ⟨k, ⟨i, rfl, rfl, rfl⟩, .inl ⟨?_, fun U => ?_⟩⟩
    · have u : move (.abort c) k = pure (.quiet, k) := by
        unfold move; simp only [Stand.move, host, MoulinMajority.Adaptive.answer, e]; rfl
      simp only [answer, u, e, pure_bind, Option.elim]
    · simp only [Sim.answer, Stand.move, host, MoulinMajority.Adaptive.answer, runs, e, Option.map_none]; rfl
  | some a =>
    refine ⟨k.halted c a, halted_stays i e, ?_⟩
    have back (U : Ghost G) : (full k U).1.w.runs.set c { fillRun k.owed U.tables a with wait := none } = (full (k.halted c a) U).1.w.runs :=
      by simp only [full, fill, Kept.halted, List.map_set]; rfl
    by_cases q : a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
    · obtain ⟨I, u⟩ := sid_some q.2.2.1
      have m := List.mem_of_getElem? e
      have s : a.party ∈ seats I.1 := rid_task u ▸ i.seat m
      let _ := Bad.of k.z.fallen
      refine .inr ⟨I, a.party, fun V => .disclosed ((fill k.owed V k.z.w).own (fillRun k.owed V a)).streams a.own.2, i.key m u, s, ?_, fun U => ?_,
        fun U rows h => congrArg (Response.disclosed · a.own.2) (streams_shown k.owed k.z.w u s h), fun _ => ⟨_, _, rfl⟩⟩
      · simp only [answer, e]
        unfold move
        simp only [Stand.move, host, MoulinMajority.Adaptive.answer, e]
        erw [if_pos q]
        show disclose a (.disclosed (k.z.w.own a).streams a.own.2, k.halted c a) = _
        simp only [disclose, u, Option.elim]
        rfl
      · simp only [Sim.answer, Stand.move, host, MoulinMajority.Adaptive.answer, runs, e, Option.map_some]
        erw [if_pos q, back]
        rfl
    · refine .inl ⟨?_, fun U => ?_⟩
      · simp only [answer, e]
        unfold move
        simp only [Stand.move, host, MoulinMajority.Adaptive.answer, e]
        erw [if_neg q]
        rfl
      · simp only [Sim.answer, Stand.move, host, MoulinMajority.Adaptive.answer, runs, e, Option.map_some]
        erw [if_neg q, back]
        rfl
end MoulinMajority.Adaptive.Light
