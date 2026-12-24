import ExactSeeds.SlotBatch.Proof.Joined.SignsRealPlan
import ExactSeeds.SlotBatch.Proof.Joined.UsableMoved
/-! # The parties over the real engine as one host, and the acts of a batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.OnEngine
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Plan)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb)
open Prep.Design (program)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
  (streams : J.State → G.H → G.Streams)
variable (J) in
abbrev Top := J.State × Tape G × J.E.Real × Tb J.E
variable (J) in
/-- The engine and the oracle of runs. -/
def low : (c : J.E.Call ⊕ G.Hash) → Tape G × J.E.Real × Tb J.E →
    PMF (Two (Call.Ans J.E) Engine.Hash.Ans c × Tape G × J.E.Real × Tb J.E) := under (rh J.X) (keeps G.uniform)
/-- The parties over them. -/
def top : (c : J.Calls) → Top J → PMF (J.Answers c × Top J) := under (low J) (host H C a s streams)
/-- One ask. -/
abbrev put (y : J.Ask) : J.Caller J.Answer := call (R := J.Answers) (.inr y)
/-- What belongs to one party: its memory, and its part of the engine. -/
def here (u : Top J) (j : G.H) : J.Party × Loc J.E := (u.1.party j, loc u.2.2.1 (J.holder j))

variable {H C a s streams} {u : Top J} {p : J.E.Plan} {hid : J.E.Table} {T₀ : Tb J.E} {α : Type}
theorem law_engine (c : J.E.Call) (w : Tape G × J.E.Real × Tb J.E) :
    lawWith (low J) (engine c) w = (rh J.X c w.2).map fun r => (r.1, w.1, r.2) := by
  refine (lawWith_call _ _ _).trans ?_
  show ((lawWith (rh J.X) ((·, w.1) <$> call c) w.2).map _) = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem law_hash (z : J.E.Hash) (u : Top J) : lawWith (top H C a s streams) (call (R := J.Answers) (.inl (.inl z))) u =
    (orc J.E z u.2.2.2).map fun r => (r.1, u.1, u.2.1, u.2.2.1, r.2) := by
  refine (lawWith_call _ _ _).trans ?_
  show ((lawWith (low J) ((·, u.1) <$> engine (.hash z)) u.2).map _) = _
  rw [lawWith_map, law_engine, rh_hash, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl
theorem mem_put {y : J.Ask} {r} (hr : r ∈ (lawWith (top H C a s streams) (put y) u).support) :
    ∃ w ∈ (lawWith (low J) (host H C a s streams (.inr y) u.1) u.2).support, (w.1.1, w.1.2, w.2) = r := by
  rwa [lawWith_call, top, under, PMF.mem_support_map_iff] at hr
/-- An ask that makes no call. -/
theorem put_pure {y : J.Ask} {r o st} (e : host H C a s streams (.inr y) u.1 = pure (o, st))
    (hr : r ∈ (lawWith (top H C a s streams) (put y) u).support) : r = (o, st, u.2) := by
  obtain ⟨w, hw, rfl⟩ := mem_put hr
  rw [e] at hw
  obtain rfl := mem_lawWith_pure.1 hw
  rfl
theorem mem_engine {c : J.E.Call} {K : Call.Ans J.E c → J.Code α} {w : Tape G × J.E.Real × Tb J.E} {r}
    (hr : r ∈ (lawWith (low J) (engine c >>= K) w).support) :
    ∃ y ∈ (lawWith (orc J.E) (SeedEngine.Setting.engine J.X c w.2.1) w.2.2).support,
      r ∈ (lawWith (low J) (K y.1.1) (w.1, y.1.2, y.2)).support := by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [law_engine, rh_eq, PMF.map_comp, PMF.mem_support_map_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨y, hy, hr⟩
/-- An ask that makes one call of the engine. -/
theorem put_engine {y : J.Ask} {c : J.E.Call} {K : Call.Ans J.E c → J.Code (J.Answer × J.State)} {r}
    (e : host H C a s streams (.inr y) u.1 = engine c >>= K) (hr : r ∈ (lawWith (top H C a s streams) (put y) u).support) :
    ∃ y ∈ (lawWith (orc J.E) (SeedEngine.Setting.engine J.X c u.2.2.1) u.2.2.2).support,
      ∃ w ∈ (lawWith (low J) (K y.1.1) (u.2.1, y.1.2, y.2)).support, (w.1.1, w.1.2, w.2) = r := by
  obtain ⟨w, hw, rfl⟩ := mem_put hr
  rw [e] at hw
  obtain ⟨y, hy, hw⟩ := mem_engine hw
  exact ⟨y, hy, w, hw, rfl⟩

theorem toAll_inv (P : Finset G.H) (y : G.H → J.Ask) (I : Top J → Prop)
    (step : ∀ j ∈ P, ∀ u, I u → ∀ r ∈ (lawWith (top H C a s streams) (put (y j)) u).support, I r.2) (hu : I u) :
    ∀ r ∈ (lawWith (top H C a s streams) (toAll P y) u).support, I r.2 := fun r hr =>
  (each_support _ I (fun _ _ => True) (fun _ _ _ => True) (fun j u hu _ r hr => by
    refine ⟨?_, trivial, fun _ _ => ⟨id, fun _ => id⟩⟩
    split_ifs at hr with c
    · exact step j c u hu r hr
    · obtain rfl := mem_lawWith_pure.1 hr
      exact hu) hu (fun _ => trivial) r hr).1
theorem toAll_support (P : Finset G.H) (y : G.H → J.Ask) (A : G.H → J.Party × Loc J.E → Prop)
    (B : G.H → J.Answer → J.Party × Loc J.E → Tb J.E → Prop)
    (mono : ∀ j b l T T', SeedEngine.Proof.Game.Grows T T' → B j b l T → B j b l T')
    (step : ∀ j ∈ P, ∀ u, Glob p hid T₀ u.2.2 → A j (here u j) → ∀ r ∈ (lawWith (top H C a s streams) (put (y j)) u).support,
      Glob p hid u.2.2.2 r.2.2.2 ∧ B j r.1 (here r.2 j) r.2.2.2.2 ∧ ∀ l ≠ j, here r.2 l = here u l)
    (hs : Glob p hid T₀ u.2.2) (hA : ∀ j ∈ P, A j (here u j)) : ∀ r ∈ (lawWith (top H C a s streams) (toAll P y) u).support,
      Glob p hid T₀ r.2.2.2 ∧ ∀ j, (j ∈ P → B j (r.1 j) (here r.2 j) r.2.2.2.2) ∧ (j ∉ P → r.1 j = .refused) :=
  each_support _ (fun u => Glob p hid T₀ u.2.2) (fun j u => j ∈ P → A j (here u j))
    (fun j b u => (j ∈ P → B j b (here u j) u.2.2.2) ∧ (j ∉ P → b = .refused)) (fun j u hs ha r hr => by
    split_ifs at hr with c
    · obtain ⟨g, b, k⟩ := step j c u hs (ha c) r hr
      refine ⟨⟨g.hid, g.known, g.store, hs.keeps.trans g.keeps⟩, ⟨fun _ => b, fun n => absurd c n⟩, fun l ne => ?_⟩
      rw [k l ne]
      exact ⟨id, fun _ h => ⟨fun c => mono _ _ _ _ _ g.keeps.1 (h.1 c), h.2⟩⟩
    · obtain rfl := mem_lawWith_pure.1 hr
      exact ⟨hs, ⟨fun n => absurd n c, fun _ => rfl⟩, fun _ _ => ⟨id, fun _ => id⟩⟩) hs hA

/-- A change at party `j` alone leaves the others as they are. -/
theorem here_ne {j l : G.H} (ne : l ≠ j) {st : J.State} {q : J.Party} {T T' : Tape G} {e e' : J.E.Real} {t t' : Tb J.E}
    (k : ∀ i ≠ J.holder j, loc e' i = loc e i) : here (st.put j q, T', e', t') l = here (st, T, e, t) l := by
  simp only [here, State.put, update_of_ne ne, k _ (J.holder.injective.ne ne)]
theorem here_ne' {j l : G.H} (ne : l ≠ j) {st : J.State} {T T' : Tape G} {e e' : J.E.Real} {t t' : Tb J.E}
    (k : ∀ i ≠ J.holder j, loc e' i = loc e i) : here (st, T', e', t') l = here (st, T, e, t) l := by
  simp only [here, k _ (J.holder.injective.ne ne)]
theorem put_party (st : J.State) (j : G.H) (q : J.Party) : (st.put j q).party j = q := update_self ..

/-! ## The acts -/

variable {st : J.State} {j : G.H}
theorem host_approve (msg) : ∃ q : J.Party, host H C a s streams (.inr (.approve j msg)) st = pure (.done, st.put j q) ∧
    q.books = (st.party j).books ∧ q.salts = (st.party j).salts ∧ q.mind.joined = (st.party j).mind.joined :=
  ⟨_, rfl, rfl, rfl, by simp only [update_self]⟩
theorem host_draw : ∃ K, host H C a s streams (.inr (.draw j)) st = engine (.draw (J.holder j)) >>= K ∧
    ∀ g, K (some g) = pure (.salt g, st.put j { st.party j with salts := (st.party j).salts + 1 }) := ⟨_, rfl, fun _ => rfl⟩
/-- The party waits on its one batch, which took its first salt. -/
def Waits (q : J.Party) : Prop := ∃ B, q.books = [B] ∧ B.run = 1 ∧ q.mind.joined 0 = some true
theorem host_start {x : J.Session} {k} (F : x.Lays C k) (hj : j ∈ J.preparers x.y) (once : x.y.Ok) {name}
    (order : J.order name = some x.y) (online : J.online name = if Γ.fixed then some x.O else none)
    (books : (st.party j).books = []) (salts : (st.party j).salts = 1) (joined : (st.party j).mind.joined 0 = none) :
    ∃ K, host H C a s streams (.inr (.start j name)) st = engine (.start (J.holder j) name ()) >>= K ∧
      ∀ rid macs, ∃ q, K (some (rid, macs)) = pure (.named rid macs, st.put j q) ∧ Waits q := by
  have req : J.request name (st.party j).books.length (byName (st.party j).books) = some (batchOf x) := by
    simp only [request, order, books, online, batchOf, F.attempts.1, List.length_nil, Option.bind_eq_bind, Option.bind_some]
    generalize List.range k = l
    have : (l.map fun i => (((0, i), (0, i)) : Name × Name)).mapM (fun p => do
        pure (← (if p.1.1 = 0 then some (0, p.1.2) else (·, p.1.2) <$> byName ([] : List J.Book) (x.y.source p.1.1)),
          ← (if p.2.1 = 0 then some (0, p.2.2) else (·, p.2.2) <$> byName ([] : List J.Book) (x.y.source p.2.1)))) =
        some (l.map fun i => (((0, i), (0, i)) : Name × Name)) := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
    erw [this]
    rfl
  have len : (st.party j).mem.reqs.length = (st.party j).books.length := List.length_map _
  have may : j ∉ C ∧ Protocol.MayJoin Γ (alone ((st.party j).mem.reqs ++ [batchOf x]) (st.party j).mind) j
      (st.party j).mem.reqs.length (batchOf x) := by
    rw [len, books]
    refine ⟨disjoint_left.1 F.honest hj, hj, F.sets.1, joined, ?_, fun i => ⟨once.once i, fun y hy => ?_⟩⟩
    · unfold batchOf
      split_ifs
      exacts [⟨x.O, rfl, F.sets.2.1, F.sets.2.2.1⟩, rfl]
    · have := F.attempts.2
      cases i <;> simp only [Protocol.partsOf, batchOf, F.attempts.1, List.map_map, List.mem_map, List.mem_range, List.not_mem_nil] at hy
      all_goals
        obtain ⟨i, hi, rfl⟩ := hy
        simp only [Function.comp, List.length_nil, if_true, Protocol.newOf, batchOf]
        omega
  simp only [host, req, Option.elim_some]
  rw [← len, rules_join, if_pos may, pure_bind]
  refine ⟨_, rfl, fun rid macs => ⟨_, rfl, ⟨name, (st.party j).salts, rid, batchOf x, none⟩, by simp [books], salts, ?_⟩⟩
  simp [ExactSeeds.Proof.joinAt, len, books]
theorem host_join (w : Waits (st.party j)) (y) : ∃ K, host H C a s streams (.inr (.join j 0 y)) st =
    engine (.join (J.holder j) 1 y fun _ => ()) >>= K ∧ ∀ m, m ≠ .stop → K m = pure (.batch m, st) := by
  obtain ⟨B, e, run, joined⟩ := w
  rw [← run]
  simp only [host, if_pos joined, e, List.getElem?_cons_zero, Option.elim_some]
  exact ⟨_, rfl, fun m ne => by cases m <;> first | rfl | exact absurd rfl ne⟩
theorem host_round (w : Waits (st.party j)) (y) : ∃ K, host H C a s streams (.inr (.round j 0 y)) st =
    engine (.reply (J.holder j) 1 y ()) >>= K ∧ ∀ m, m ≠ .stop → K m = pure (.batch m, st) := by
  obtain ⟨B, e, run, joined⟩ := w
  rw [← run]
  simp only [host, if_pos joined, e, List.getElem?_cons_zero, Option.elim_some]
  exact ⟨_, rfl, fun m ne => by cases m <;> first | rfl | exact absurd rfl ne⟩
theorem host_verdict (w : Waits (st.party j)) (y) : ∃ K : Option J.E.Result → J.Code (J.Answer × J.State),
    host H C a s streams (.inr (.verdict j 0 y)) st =
      (engine (.verdict (J.holder j) 1 y) >>= fun _ => engine (.result (J.holder j) 1) >>= K) ∧
    ∀ out, ∃ o q B, K out = pure (o, st.put j q) ∧ q.books = [B] ∧ B.out = out := by
  obtain ⟨B, e, run, joined⟩ := w
  rw [← run]
  simp only [host, if_pos joined, e, List.getElem?_cons_zero, Option.elim_some]
  exact ⟨_, rfl, fun out => ⟨_, _, { B with out := out }, ends_eq out joined (by rw [e]; rfl), by simp [e], rfl⟩⟩
end ExactSeeds.SlotBatch.Joined.Proof.OnEngine
