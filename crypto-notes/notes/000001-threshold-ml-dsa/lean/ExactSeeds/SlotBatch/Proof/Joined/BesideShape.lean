import ExactSeeds.SlotBatch.Proof.Joined.BesideDefs
import ExactSeeds.SlotBatch.Proof.Joined.SignsLeft
import ExactSeeds.SlotBatch.Proof.Joined.SignsOnly
/-! # The memories of the parties after the batch beside corrupt parties, on all answers of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup Shape
open SlotRuns (Engine)
open Protocol (Local partsOf newOf)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {i lead : G.H} {x : J.Session} {k na ng : ℕ} {salt : J.E.H → J.E.Dg}

theorem late_hashing {α : Type} (p : Prog J.E.Hash _ α) : Only Late (hashing p) :=
  (Only.all (ok := fun _ => True) (fun _ => trivial) p).via fun _ _ => .call trivial
theorem late_sendAll (z v) {y : G.H → J.Ask} (hy : ∀ j, Late (J := J) (.inr (y j))) : Only Late (x.sendAll C z v y) :=
  Only.each _ fun j => .ite (.ite ((late_hashing _).map _) ((Only.call (hy j)).map _)) (.pure _)
theorem late_rounds (z) : ∀ left v o, Only Late (x.roundsBeside C lead z left v o)
  | 0, _, _ => (Only.toAll fun _ _ => trivial).map _
  | left + 1, _, _ => (late_hashing _).bind fun
    | some _ => (late_sendAll _ _ fun _ => by trivial).bind fun _ => late_rounds z left ..
    | none => trivial
/-- The batch after its starts. -/
def tail (C : Finset G.H) (x : J.Session) (lead : G.H) (name : J.E.Name) (rid : J.E.Dg) (b : G.H → J.Answer) : J.Caller (Option (G.H → J.Book)) :=
  (J.X.parse name).elim (pure none) fun z => do
    let o ← x.sendAll C z ⟨rid, []⟩ fun v => .join v 0 (∑ j ∈ (J.preparers x.y).erase v,
      if j ∈ C then x.table.join rid (J.holder j) (J.holder v) else match b j with | .named _ m => m (J.holder v) | _ => 0)
    let v ← x.roundsBeside C lead z z.prog.last ⟨rid, []⟩ o
    pure (v.map fun v j => ⟨name, 0, rid, x.y.r, some ((live z v).result x.table (J.holder j))⟩)
theorem late_tail (name rid b) : Only Late (tail C x lead name rid b) := by
  unfold tail
  cases J.X.parse name
  exacts [trivial, (late_sendAll _ _ fun _ => by trivial).bind fun _ => (late_rounds ..).bind fun _ => trivial]
theorem prepare_eq : x.prepareBeside C lead salt = (do
    let _ ← call (R := J.Answers) (.inr (.fix (fun _ => x.table) x.streams x.key))
    let _ ← toAll (x.S \ C) (.approve · x.msg)
    let salts ← toAll (J.preparers x.y \ C) .draw
    let name := x.name fun j => match salts (J.holder.symm j) with | .salt g => g | _ => salt j
    let rid : J.E.Dg ← call (R := J.Answers) (.inl (.inl (.name name)))
    toAll (J.preparers x.y \ C) (.start · name) >>= tail C x lead name rid) := rfl
theorem early_prepare : Only Early (x.prepareBeside C lead salt) :=
  prepare_eq ▸ only_bind (only_call (.inr trivial)) fun _ => only_bind (only_toAll _ fun _ => .inr trivial) fun _ =>
    only_bind (only_toAll _ fun _ => .inr trivial) fun _ => only_bind (only_call (.inl trivial)) fun _ =>
      only_bind (only_toAll _ fun _ => .inr trivial) fun _ => only_mono (fun _ => .inl) (late_tail ..)

/-- The memory of party `j` while the batch on the input `name` runs. -/
structure Fair (C : Finset G.H) (x : J.Session) (name : J.E.Name) (j : G.H) (p : J.Party) : Prop where
  idle : p.mind.runs = [] ∧ p.sights = []
  approves : j ∈ x.S \ C → x.msg ∈ p.mind.approves
  books : p.books = [] ∨ ∃ B, p.books = [B] ∧ j ∈ J.preparers x.y \ C ∧ B.x = name ∧ B.req = batchOf x ∧ ∀ o ∈ B.out,
    (∀ i < x.y.r.attempts.length, J.gives B.x o.shown .low i → p.mind.ready (0, i) = true) ∧
    ∀ i < x.y.r.gates, p.mind.hold .gate (0, i) = .free

theorem fair_late {name t} {c : J.Calls} (late : Late c) (h : st.known = t ∧ ∀ j, Fair C x name j (st.party j)) :
    Leaves (fun r => r.2.known = t ∧ ∀ j, Fair C x name j (r.2.party j)) (host H C a s streams c st) := by
  refine leaves_mono (host_late late).2 ?_
  rintro r (e | ⟨i, b, B, out, -, hB, e⟩) <;> rw [e]
  · exact h
  obtain ⟨kn, h⟩ := h
  refine ⟨kn, put_all h ?_⟩
  obtain ⟨B', e', hi, hx, hq, -⟩ := (h i).books.resolve_left fun d => by simp [d] at hB
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ B = B' := by
    rw [e'] at hB
    cases b with
    | zero => exact ⟨rfl, (Option.some.inj hB).symm⟩
    | succ b => simp at hB
  have hc : i ∉ C := (mem_sdiff.1 hi).2
  have all (y z : Name) (hy : ∀ o ∈ out, ∀ n, y = (0, n) → J.gives B.x o.shown .low n) :
      let p := (st.party i).mind.verdict 0 B.req out.isSome
      let p' := ended C i (st.party i).mind 0 B out
      (p.ready y = true → p'.ready y = true) ∧ (p.hold .gate z = .free → p'.hold .gate z = .free) ∧
        p'.approves = p.approves ∧ p'.runs = p.runs := by
    simp only [ended, if_pos hc]
    cases out with
    | none => exact ⟨id, id, rfl, rfl⟩
    | some o => exact sweeps_keep (hy o rfl) _ (List.Subset.refl _) _
  have any := all (1, 0) (0, 0) fun _ _ _ d => by cases d
  refine ⟨⟨any.2.2.2.trans (h i).idle.1, (h i).idle.2⟩, fun d => any.2.2.1 ▸ (h i).approves d,
    .inr ⟨{ B with out := out }, by simp [e'], hi, hx, hq, fun o ho => ⟨fun n hn g => ?_, fun n hn => ?_⟩⟩⟩
  · obtain rfl : out = some o := ho
    refine (all (0, n) (0, 0) fun o' ho' m d => ?_).1 (by simp [Local.verdict, hq, batchOf, hn])
    cases ho'; cases d; exact g
  · obtain rfl : out = some o := ho
    exact (all (1, 0) (0, n) fun _ _ _ d => by cases d).2.1 (by simp [Local.verdict, hq, batchOf, hn, newOf, partsOf])

/-- After the batch the memories have the shape `Prepared`. -/
theorem prepared (F : x.Lays ∅ k) :
    Leaves (fun r => Prepared C x r.2) ((x.prepareBeside C lead salt).serve (host H C a s streams) (State.start J)) := by
  let Blank (D : ℕ) (st : J.State) := st.known = some (x.streams, x.key) ∧ ∀ j, (st.party j).books = [] ∧
    ((st.party j).mind.runs = [] ∧ (st.party j).sights = []) ∧ (j ∈ x.S \ C → j.val < D → x.msg ∈ (st.party j).mind.approves)
  simp only [prepare_eq, serve_seq, serve_call]
  refine leaves_bind (P := fun r => Blank 0 r.2) ?_ fun r0 h0 => ?_
  · simp only [host]
    rw [if_pos (by exact rfl)]
    exact fun _ => ⟨rfl, fun j => ⟨rfl, ⟨rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  refine leaves_bind (leaves_each _ _ Blank _ (fun i st ⟨kn, hs⟩ => ?_) h0) fun r1 h1 => ?_
  · split_ifs with c
    · rw [serve_call, host_approve]
      refine ⟨kn, fun j => ?_⟩
      by_cases e : j = i
      · subst e; simpa [State.put] using ⟨(hs j).1, (hs j).2.1⟩
      · simp only [State.put, update_of_ne e]
        exact ⟨(hs j).1, (hs j).2.1, fun d l => (hs j).2.2 d (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => e (Fin.ext q))⟩
    · exact ⟨kn, fun j => ⟨(hs j).1, (hs j).2.1, fun d l => (hs j).2.2 d
        (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => c ((Fin.ext q : j = i) ▸ d))⟩⟩
  refine leaves_bind (only_leaves (ok := fun c => ∃ j, c = .inr (.draw j)) (I := Blank Γ.N) ?_
    (only_toAll _ fun j => ⟨j, rfl⟩) h1) fun r2 ⟨k2, h2⟩ => ?_
  · rintro _ st ⟨i, rfl⟩ ⟨kn, hs⟩
    simp only [host]
    refine leaves_then fun o => ?_
    cases o
    · exact ⟨kn, hs⟩
    · exact ⟨kn, put_all (P := fun j p => p.books = [] ∧ (p.mind.runs = [] ∧ p.sights = []) ∧
        (j ∈ x.S \ C → j.val < Γ.N → x.msg ∈ p.mind.approves)) hs (hs i)⟩
  generalize (fun j => match r2.1 (J.holder.symm j) with | .salt g => g | _ => salt j) = ν
  refine leaves_bind (P := fun r => r.2 = r2.2) (leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl) fun r3 h3 => ?_
  rw [h3]
  refine leaves_bind (leaves_each _ _ (fun D st => st.known = some (x.streams, x.key) ∧
      ∀ j, Fair C x (x.name ν) j (st.party j) ∧ (D ≤ j.val → (st.party j).books = []))
    _ (fun i st ⟨kn, hs⟩ => ?_) ⟨k2, fun j => ⟨⟨(h2 j).2.1, fun d => (h2 j).2.2 d j.2, .inl (h2 j).1⟩, fun _ => (h2 j).1⟩⟩)
    fun r4 ⟨k4, h4⟩ => ?_
  · have keep : ∀ j, Fair C x (x.name ν) j (st.party j) ∧ (i.val + 1 ≤ j.val → (st.party j).books = []) :=
      fun j => ⟨(hs j).1, fun l => (hs j).2 (by omega)⟩
    split_ifs with c
    swap
    · exact ⟨kn, keep⟩
    rw [serve_call]
    refine leaves_mono (host_start _).2 ?_
    rintro r (e | ⟨q, rid, hq, e⟩) <;> rw [e]
    · exact ⟨kn, keep⟩
    have none := (hs i).2 le_rfl
    rw [none, List.length_nil, (request_first F ν _).2] at hq
    cases hq
    refine ⟨kn, put_all (P := fun j p => Fair C x (x.name ν) j p ∧ (i.val + 1 ≤ j.val → p.books = [])) keep
      ⟨⟨(hs i).1.idle, (hs i).1.approves, .inr ⟨_, by rw [none]; rfl, c, rfl, rfl, fun _ h => by simp at h⟩⟩, fun l => by omega⟩⟩
  refine leaves_mono (only_leaves (k := host H C a s streams) (I := fun st => st.known = some (x.streams, x.key) ∧
      ∀ j, Fair C x (x.name ν) j (st.party j)) (fun c st l h => fair_late l h) (late_tail ..) ⟨k4, fun j => (h4 j).1⟩)
    fun r ⟨kn, h⟩ => ⟨⟨_, (request_first F ν fun _ => none).1, fun j => ⟨fun n => ?_, fun B hB => ?_⟩⟩, kn, fun j => (h j).idle,
      fun j => (h j).approves, fun j B e => ?_⟩
  · exact (h j).books.resolve_right fun ⟨_, _, d, _⟩ => n (mem_sdiff.1 d).1
  · obtain ⟨B', e, -, hx, hq, -⟩ := (h j).books.resolve_left fun d => by simp [d] at hB
    obtain rfl : B = B' := by simpa [e] using hB
    exact ⟨hx, hq⟩
  · obtain ⟨B', e', -, -, -, f⟩ := (h j).books.resolve_left fun d => by simp [d] at e
    obtain rfl : B = B' := by simpa [e'] using e.symm
    exact f

/-! ## The run -/

theorem running_steps (pk book) : ∀ left (u : G.Sight) y, Only Running (x.stepsBeside H C pk book left u y)
  | 0, _, _ => trivial
  | left + 1, u, y => by
    unfold Session.stepsBeside
    split
    · trivial
    · trivial
    · exact only_bind (only_toAll _ fun _ => trivial) fun _ => only_bind
        (only_closed (ExactSeeds.Proof.challenges_eq (H := H) (hH := fun _ => rfl) ..)) fun _ =>
          only_bind (only_call trivial) fun _ => running_steps pk book left ..
theorem running_run (pk book g) : Only Running (x.runPartBeside H C pk na ng book g) := by
  refine only_bind (only_toAll _ fun _ => trivial) fun o => ?_
  split_ifs
  · trivial
  · exact only_bind (only_call trivial) fun _ => only_bind (only_toAll _ fun _ => trivial) fun _ => running_steps ..
  · exact only_bind (only_call trivial) fun _ => running_steps ..
theorem books_kept (pk book g) : Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books)
    ((x.runPartBeside H C pk na ng book g).serve (host H C a s streams) st) :=
  only_leaves (I := fun st' : J.State => ∀ j, (st'.party j).books = (st.party j).books)
    (fun _ _ r h => leaves_mono (books_stay r) fun _ e j => (e j).trans (h j)) (running_run pk book g) fun _ => rfl
theorem item_zero {B : J.Book} : ∀ (t : List G.Tag) (l : List Name), t.mapM (fun y => item [B] (y.1, y.2.val)) = some l →
    ∀ y ∈ t, (0, y.2.val) ∈ l := by
  intro t
  induction t with
  | nil => exact fun _ _ _ h => nomatch h
  | cons w t ih =>
    intro l hl y hy
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨z, hz, l', hl', rfl⟩ := hl
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [item, byDigest, List.findIdx?_singleton, Option.map_eq_map, Option.map_eq_some_iff] at hz
      obtain ⟨b, hb, rfl⟩ := hz
      split_ifs at hb
      cases hb
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih l' hl' y hy)
/-- If one attempt is not ready at any honest online party, the coordinator gets no signature and nothing changes. -/
theorem none_ready (F : x.Takes ∅ k na ng) (some' : (x.O \ C).Nonempty) {n : ℕ} (hn : n < na) (pk book g)
    (h : ∀ j ∈ x.O \ C, (∃ B, (st.party j).books = [B]) ∧ (st.party j).mind.ready (0, n) ≠ true) :
    Leaves (fun r => r.1 = none ∧ r.2 = st) ((x.runPartBeside H C pk na ng book g).serve (host H C a s streams) st) := by
  have small : n < 2 ^ 16 := by have := F.sizes; omega
  simp only [Session.runPartBeside, serve_seq]
  have all : Leaves (fun r : (G.H → J.Answer) × J.State => (∀ j, r.1 j = .refused) ∧ r.2 = st)
      ((toAll (x.O \ C) (.run · (({ Engine.Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some g } :
        G.Mem noRule).naming (x.part na ng) x.plan))).serve (host H C a s streams) st) := by
    generalize e : Engine.Mem.naming _ (x.part na ng) x.plan = r
    refine each_refused _ _ fun j => ?_
    split_ifs with c
    swap
    · exact ⟨rfl, rfl⟩
    rw [serve_call]
    refine refuses fun q hq => ⟨(0, n), ?_, (h j c).2⟩
    obtain ⟨B, hB⟩ := (h j c).1
    simp only [own, hB, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff] at hq
    obtain ⟨l, hl, _, -, hq⟩ := hq
    cases hq
    have mem : (g, (n : ZMod (2 ^ 16))) ∈ r.attempts := by
      rw [← e]
      exact List.mem_map.2 ⟨(0, n), List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩, rfl⟩
    have := item_zero _ l hl _ mem
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt small] at this
  refine leaves_bind all ?_
  rintro ⟨o, st'⟩ ⟨ho, rfl⟩
  rw [if_pos (some'.imp fun j hj => ⟨hj, ho j⟩)]
  exact ⟨rfl, rfl⟩
end ExactSeeds.SlotBatch.Joined.Proof.Aside
