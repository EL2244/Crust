import ExactSeeds.SlotBatch.Proof.Joined.SignsDefs
import ExactSeeds.SlotBatch.Proof.Joined.UsableMoved
/-! # The memories of the parties after the batch of the honest coordinator, on all answers of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Shape
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Protocol (Local MayJoin partsOf newOf)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map joinAt dropAt)

section Only
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {ok' : Q' → Prop}
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only ok p) (hf : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask c k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem only_map {p : Prog Q R α} (f : α → β) (hp : Only ok p) : Only ok (f <$> p) := only_bind hp fun _ => trivial
theorem only_call {c : Q} (h : ok c) : Only ok (call c : Prog Q R (R c)) := ⟨h, fun _ => trivial⟩
theorem only_each : ∀ (n : ℕ) (f : Fin n → Prog Q R α), (∀ i, Only ok (f i)) → Only ok (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => only_bind (h 0) fun _ => only_bind (only_each n _ fun i => h i.succ) fun _ => trivial
theorem only_serve {k : (c : Q) → σ → Prog Q' R' (R c × σ)} (hk : ∀ c s, ok c → Only ok' (k c s)) {p : Prog Q R α} (hp : Only ok p)
    (s : σ) : Only ok' (p.serve k s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask c f ih => exact only_bind (f := fun r : R c × σ => (f r.1).serve k r.2) (hk c s hp.1) fun r => ih r.1 (hp.2 _) r.2
theorem only_leaves {k : (c : Q) → σ → Prog Q' R' (R c × σ)} {I : σ → Prop}
    (hk : ∀ c s, ok c → I s → Leaves (fun r => I r.2) (k c s)) {p : Prog Q R α} (hp : Only ok p) {s : σ} (hs : I s) :
    Leaves (fun r => I r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b (hp b) hs
  | ask c f ih => exact leaves_bind (k := fun r : R c × σ => (f r.1).serve k r.2) (hk c s hp.1 hs) fun r h => ih r.1 (hp.2 _) h
theorem only_inv {g : (c : Q) → σ → PMF (R c × σ)} {I : σ → Prop} (hg : ∀ c s, ok c → I s → ∀ r ∈ (g c s).support, I r.2)
    {p : Prog Q R α} (hp : Only ok p) {s : σ} (hs : I s) : ∀ r ∈ (lawWith g p s).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask c k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hp.2 _) (hg c s hp.1 hs y hy) r hb
theorem leaves_each {k : (c : Q) → σ → Prog Q' R' (R c × σ)} : ∀ (n : ℕ) (f : Fin n → Prog Q R α) (I : ℕ → σ → Prop) (s : σ),
    (∀ (i : Fin n) s, I i s → Leaves (fun r => I (i + 1) r.2) ((f i).serve k s)) → I 0 s →
      Leaves (fun r => I n r.2) ((each n f).serve k s)
  | 0, _, _, _, _, h => h
  | n + 1, f, I, s, next, h => by
    rw [each_succ, serve_seq]
    refine leaves_bind (next 0 s h) fun r hr => ?_
    rw [serve_seq]
    exact leaves_bind (leaves_each n _ (fun i => I (i + 1)) r.2 (fun i s hs => next i.succ s hs) hr) fun _ h => h
end Only

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {i : G.H} {x : J.Session} {k : ℕ}

theorem only_toAll {ok : J.Calls → Prop} (P : Finset G.H) {y : G.H → J.Ask} (h : ∀ j, ok (.inr (y j))) : Only ok (toAll P y) :=
  only_each _ _ fun j => by split_ifs; exacts [only_call (h j), trivial]
theorem only_rounds : ∀ left r g o, Only Late (x.rounds left r g o)
  | 0, _, _, _ => only_map _ (only_toAll _ fun _ => trivial)
  | left + 1, _, _, _ => only_bind (only_call trivial) fun _ => only_bind (only_toAll _ fun _ => trivial) fun _ => only_rounds left ..

/-- An approval adds the message and nothing else. -/
theorem host_approve (msg : Bytes) : host H C a s streams (.inr (.approve i msg)) st = pure (.done, st.put i { st.party i with
    mind := { (st.party i).mind with approves := msg :: (st.party i).mind.approves } }) := by
  simp [host, acts, Engine.front, side, rules, Engine.memory, Protocol.host, Answer.of, Party.mem]
/-- A late call changes nothing, or it ends a batch on which the party waits. -/
theorem host_late {c : J.Calls} (late : Late c) : Only (fun c => c.isLeft = true) (host H C a s streams c st) ∧
    Leaves (fun r => r.2 = st ∨ ∃ i b B out, (st.party i).mind.joined b = some true ∧ (st.party i).books[b]? = some B ∧
      r.2 = st.put i { st.party i with
        mind := ended C i (st.party i).mind b B out, books := (st.party i).books.set b { B with out := out } })
      (host H C a s streams c st) := by
  let P (r : J.Answer × J.State) := r.2 = st ∨ ∃ i b B out, (st.party i).mind.joined b = some true ∧ (st.party i).books[b]? = some B ∧
      r.2 = st.put i { st.party i with
        mind := ended C i (st.party i).mind b B out, books := (st.party i).books.set b { B with out := out } }
  let A (p : J.Code (J.Answer × J.State)) := Only (fun c => c.isLeft = true) p ∧ Leaves P p
  have wait {i b} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined b = some true →
      (st.party i).books[b]? = some B → A (k B)) :
      A (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split_ifs with w
    · cases e : (st.party i).books[b]? with
      | none => exact ⟨trivial, .inl rfl⟩
      | some B => exact hk B w e
    · exact ⟨trivial, .inl rfl⟩
  have fin {i b B} (out) (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) :
      A (ends H C a s st i b B out) := by
    rw [ends_eq out w e]; exact ⟨trivial, .inr ⟨_, _, _, _, w, e, rfl⟩⟩
  have seq {c : J.E.Call} {f} (h : ∀ o, A (f o)) : A (engine c >>= f) := ⟨⟨rfl, fun o => (h o).1⟩, fun o => (h o).2⟩
  rcases c with (z | z) | ask
  · exact ⟨⟨rfl, fun _ => trivial⟩, fun _ => .inl rfl⟩
  · exact late.elim
  cases ask with
  | join i b y => exact wait fun B w e => seq fun o => by cases o; exacts [fin none w e, ⟨trivial, .inl rfl⟩, ⟨trivial, .inl rfl⟩]
  | round i b y => exact wait fun B w e => seq fun o => by cases o; exacts [fin none w e, ⟨trivial, .inl rfl⟩, ⟨trivial, .inl rfl⟩]
  | verdict i b y => exact wait fun B w e => seq fun _ => seq fun o => fin o w e
  | _ => exact late.elim
/-- A start changes nothing, or it adds a book. -/
theorem host_start (name : J.E.Name) : Only (fun c => c.isLeft = true) (host H C a s streams (.inr (.start i name)) st) ∧
    Leaves (fun r => r.2 = st ∨ ∃ q rid, J.request name (st.party i).books.length (byName (st.party i).books) = some q ∧
      r.2 = st.put i { st.party i with
        mind := joinAt (st.party i).mind (st.party i).books.length q
        books := (st.party i).books ++ [⟨name, (st.party i).salts, rid, q, none⟩] })
      (host H C a s streams (.inr (.start i name)) st) := by
  simp only [host]
  cases e : J.request name (st.party i).books.length (byName (st.party i).books) with
  | none => exact ⟨trivial, .inl rfl⟩
  | some r =>
    have l : (st.party i).books.length = (st.party i).mem.reqs.length := by simp [Party.mem]
    simp only [Option.elim_some]
    rw [l, rules_join, ← l, pure_bind]
    split_ifs with m
    · refine ⟨⟨rfl, fun o => ?_⟩, fun o => ?_⟩ <;> rcases o with _ | ⟨rid, macs⟩
      exacts [trivial, trivial, .inl rfl, .inr ⟨_, _, rfl, rfl⟩]
    · exact ⟨trivial, .inl rfl⟩

/-- What stays ready and free while a party closes and drops what gives no output. -/
theorem sweeps_keep {b r gives} {y z : Name} (hy : ∀ n, y = (b, n) → gives .low n) (l : List (Protocol.Ask Γ.N noRule))
    (hl : l ⊆ unused i b r gives) (p : Local Γ.N) : (p.ready y = true → (l.foldl sweep p).ready y = true) ∧
      (p.hold .gate z = .free → (l.foldl sweep p).hold .gate z = .free) ∧ (l.foldl sweep p).approves = p.approves ∧
      (l.foldl sweep p).runs = p.runs := by
  induction l generalizing p with
  | nil => exact ⟨id, id, rfl, rfl⟩
  | cons c l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h)) (sweep p c)
    have : (p.ready y = true → (sweep p c).ready y = true) ∧ (p.hold .gate z = .free → (sweep p c).hold .gate z = .free) ∧
        (sweep p c).approves = p.approves ∧ (sweep p c).runs = p.runs := by
      have hc := hl List.mem_cons_self
      simp only [unused, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
      rcases hc with (⟨n, ⟨-, no⟩, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> simp only [sweep] <;> split_ifs <;>
        first | exact ⟨id, id, rfl, rfl⟩ | skip
      · refine ⟨fun e => ?_, fun e => ?_, rfl, rfl⟩
        · simp only [Local.close, List.mem_singleton, if_neg fun d => no (hy n d), e]
        · simp [Local.close, e]
    exact ⟨h1 ∘ this.1, h2 ∘ this.2.1, h3.trans this.2.2.1, h4.trans this.2.2.2⟩

theorem request_first (F : x.Lays C k) (ν number) : J.order (x.name ν) = some x.y ∧ J.request (x.name ν) 0 number = some (batchOf x) := by
  obtain ⟨z, e, -, g, o⟩ := F.parse ν
  have order : J.order (x.name ν) = some x.y := by simp [Setup.order, e, g]
  refine ⟨order, ?_⟩
  have (l : List ℕ) : (l.map fun i => (((0, i), (0, i)) : Name × Name)).mapM (m := Option) (fun p => do
      pure (← (if p.1.1 = 0 then some (0, p.1.2) else (·, p.1.2) <$> number (x.y.source p.1.1)),
        ← (if p.2.1 = 0 then some (0, p.2.2) else (·, p.2.2) <$> number (x.y.source p.2.1)))) = some (l.map fun i => ((0, i), (0, i))) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  simp only [Setup.request, order, Option.bind_eq_bind, Option.bind_some, batchOf, o, F.attempts.1] at this ⊢
  rw [this]; rfl

variable (x) in
/-- The memory of party `j` while the batch on the input `name` runs. -/
structure Fine (name : J.E.Name) (j : G.H) (p : J.Party) : Prop where
  idle : p.mind.runs = [] ∧ p.sights = []
  approves : j ∈ x.S → x.msg ∈ p.mind.approves
  books : p.books = [] ∨ ∃ B, p.books = [B] ∧ j ∈ J.preparers x.y ∧ B.x = name ∧ B.req = batchOf x ∧ ∀ o ∈ B.out,
    (∀ i < x.y.r.attempts.length, J.gives B.x o.shown .low i → p.mind.ready (0, i) = true) ∧
    ∀ i < x.y.r.gates, p.mind.hold .gate (0, i) = .free

theorem fine_late (F : x.Lays C k) {name} {c : J.Calls} (late : Late c) (h : ∀ j, Fine x name j (st.party j)) :
    Leaves (fun r => ∀ j, Fine x name j (r.2.party j)) (host H C a s streams c st) := by
  refine leaves_mono (host_late late).2 ?_
  rintro r (e | ⟨i, b, B, out, -, hB, e⟩) <;> rw [e]
  · exact h
  refine put_all h ?_
  obtain ⟨B', e', hi, hx, hq, -⟩ := (h i).books.resolve_left fun d => by simp [d] at hB
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ B = B' := by
    rw [e'] at hB
    cases b with
    | zero => exact ⟨rfl, (Option.some.inj hB).symm⟩
    | succ b => simp at hB
  have hc : i ∉ C := Finset.disjoint_left.1 F.honest hi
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
theorem prepared (F : x.Lays C k) : Leaves (fun r => Prepared x r.2) (x.prepare.serve (host H C a s streams) (State.start J)) := by
  let Blank (D : ℕ) (st : J.State) := ∀ j, (st.party j).books = [] ∧ ((st.party j).mind.runs = [] ∧ (st.party j).sights = []) ∧
    (j ∈ x.S → j.val < D → x.msg ∈ (st.party j).mind.approves)
  simp only [Session.prepare, Session.batch, serve_seq, serve_call]
  refine leaves_bind (P := fun r => Blank 0 r.2) ?_ fun r0 h0 => ?_
  · simp only [host]
    split_ifs
    · exact fun _ j => ⟨rfl, ⟨rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · exact fun j => ⟨rfl, ⟨rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine leaves_bind (leaves_each _ _ Blank _ (fun i st hs => ?_) h0) fun r1 h1 => ?_
  · split_ifs with c
    · rw [serve_call, host_approve]
      intro j
      by_cases e : j = i
      · subst e; simpa [State.put] using ⟨(hs j).1, (hs j).2.1⟩
      · simp only [State.put, update_of_ne e]
        exact ⟨(hs j).1, (hs j).2.1, fun d l => (hs j).2.2 d (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => e (Fin.ext q))⟩
    · exact fun j => ⟨(hs j).1, (hs j).2.1, fun d l => (hs j).2.2 d
        (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => c ((Fin.ext q : j = i) ▸ d))⟩
  refine leaves_bind (only_leaves (ok := fun c => ∃ j, c = .inr (.draw j)) (I := Blank Γ.N) ?_
    (only_toAll _ fun j => ⟨j, rfl⟩) h1) fun r2 h2 => ?_
  · rintro _ st ⟨i, rfl⟩ hs
    simp only [host]
    refine leaves_then fun o => ?_
    cases o
    · exact hs
    · exact put_all (P := fun j p => p.books = [] ∧ (p.mind.runs = [] ∧ p.sights = []) ∧
        (j ∈ x.S → j.val < Γ.N → x.msg ∈ p.mind.approves)) hs (hs i)
  generalize (fun j => match r2.1 (J.holder.symm j) with | .salt g => g | _ => Classical.arbitrary _) = ν
  refine leaves_bind (P := fun r => r.2 = r2.2) (leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl) fun r3 h3 => ?_
  rw [h3]
  refine leaves_bind (leaves_each _ _ (fun D st => ∀ j, Fine x (x.name ν) j (st.party j) ∧ (D ≤ j.val → (st.party j).books = []))
    _ (fun i st hs => ?_) fun j => ⟨⟨(h2 j).2.1, fun d => (h2 j).2.2 d j.2, .inl (h2 j).1⟩, fun _ => (h2 j).1⟩) fun r4 h4 => ?_
  · have keep : ∀ j, Fine x (x.name ν) j (st.party j) ∧ (i.val + 1 ≤ j.val → (st.party j).books = []) :=
      fun j => ⟨(hs j).1, fun l => (hs j).2 (by omega)⟩
    split_ifs with c
    swap
    · exact keep
    rw [serve_call]
    refine leaves_mono (host_start _).2 ?_
    rintro r (e | ⟨q, rid, hq, e⟩) <;> rw [e]
    · exact keep
    have none := (hs i).2 le_rfl
    rw [none, List.length_nil, (request_first F ν _).2] at hq
    cases hq
    refine put_all (P := fun j p => Fine x (x.name ν) j p ∧ (i.val + 1 ≤ j.val → p.books = [])) keep
      ⟨⟨(hs i).1.idle, (hs i).1.approves, .inr ⟨_, by rw [none]; rfl, c, rfl, rfl, fun _ h => by simp at h⟩⟩, fun l => by omega⟩
  have late {α : Type} {p : J.Caller α} (hp : Only Late p) {st : J.State} := only_leaves (k := host H C a s streams) (s := st)
    (I := fun st => ∀ j, Fine x (x.name ν) j (st.party j)) (fun c st l h => fine_late F l h) hp
  refine leaves_bind (late (only_toAll _ fun _ => by trivial) fun j => (h4 j).1) fun r5 h5 => leaves_mono (late (only_rounds ..) h5)
    fun r h => ⟨⟨_, (request_first F ν fun _ => none).1, fun j => ⟨fun n => ?_, fun B hB => ?_⟩⟩, fun j => (h j).idle,
      fun j => (h j).approves, fun j B e => ?_⟩
  · exact (h j).books.resolve_right fun ⟨_, _, d, _⟩ => n d
  · obtain ⟨B', e, -, hx, hq, -⟩ := (h j).books.resolve_left fun d => by simp [d] at hB
    obtain rfl : B = B' := by simpa [e] using hB
    exact ⟨hx, hq⟩
  · obtain ⟨B', e', -, -, -, f⟩ := (h j).books.resolve_left fun d => by simp [d] at e
    obtain rfl : B = B' := by simpa [e'] using e.symm
    exact f
end ExactSeeds.SlotBatch.Joined.Proof.Shape
