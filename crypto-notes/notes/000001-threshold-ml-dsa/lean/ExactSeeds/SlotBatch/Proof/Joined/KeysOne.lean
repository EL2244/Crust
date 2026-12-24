import ExactSeeds.SlotBatch.Proof.Joined.KeysOneCode
import ExactSeeds.SlotBatch.Proof.Joined.RelabelHost
/-! # The world under a key mirrors the game for one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys.One
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open SeedEngine.Setting (Call real)
open Label (leaves_seq leaves_map leaves_all leaves_mono)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {str : J.State → G.H → G.Streams} {st : J.State}

/-! ## What a call leaves as it is -/

theorem put_other {i j : G.H} (e : i ≠ j) (p : J.Party) : (st.put i p).party j = st.party j := update_of_ne e.symm ..
theorem host_other (x : J.Calls) {j : G.H} (n : ∀ ask, x = .inr ask → ask.party ≠ some j) :
    Leaves (fun r => r.2.party j = st.party j) (host H C a s str x st) := by
  have act {i z} (e : i ≠ j) : Leaves (fun r => r.2.party j = st.party j) (acts H C a s str st i z) :=
    leaves_map.2 (leaves_all (fun _ => put_other e _) _)
  have fin {i b B out} (e : i ≠ j) : Leaves (fun r => r.2.party j = st.party j) (ends H C a s st i b B out) :=
    leaves_seq.2 (leaves_all (fun _ => put_other e _) _)
  have wait {i b} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, Leaves (fun r => r.2.party j = st.party j) (k B)) :
      Leaves (fun r => r.2.party j = st.party j) (if (st.party i).mind.joined b = some true then
        (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split_ifs
    · cases (st.party i).books[b]?
      exacts [rfl, hk _]
    · rfl
  rcases x with (z | z) | ask
  · exact leaves_map.2 (leaves_all (fun _ => rfl) _)
  · exact leaves_map.2 (leaves_all (fun _ => rfl) _)
  have e (i) (q : ask.party = some i) : i ≠ j := fun c => n ask rfl (c ▸ q)
  cases ask with
  | fix =>
    simp only [host]; split_ifs
    exacts [leaves_map.2 (leaves_all (fun _ => rfl) _), rfl]
  | draw i => exact leaves_seq.2 (leaves_all (fun o => by cases o; exacts [rfl, put_other (e i rfl) _]) _)
  | start i x =>
    simp only [host]
    cases J.request x (st.party i).books.length (byName (st.party i).books) with
    | none => rfl
    | some r =>
      refine leaves_seq.2 (leaves_all (fun ⟨o, p⟩ => ?_) _)
      cases o <;> try rfl
      exact leaves_seq.2 (leaves_all (fun o => by rcases o with _ | ⟨_, _⟩; exacts [rfl, put_other (e i rfl) _]) _)
  | join i b y | round i b y => exact wait fun B => leaves_seq.2 (leaves_all (fun o => by cases o; exacts [fin (e i rfl), rfl, rfl]) _)
  | verdict i b y => exact wait fun B => leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun _ => fin (e i rfl)) _)) _)
  | fail i b => exact wait fun B => fin (e i rfl)
  | approve i | approved i | reply i | closeRun i | restart i => exact act (e i rfl)
  | run i r =>
    simp only [host]
    cases own (st.party i).books r
    · rfl
    · simp only [Option.elim]
      split_ifs
      exacts [act (e i rfl), rfl]
  | closeAttempt i x | drop i _ x =>
    simp only [host]
    cases item (st.party i).books x
    exacts [rfl, act (e i rfl)]
theorem host_known (x : J.Calls) : Leaves (fun r => r.2.known = none → st.known = none) (host H C a s str x st) :=
  leaves_mono (host_moved x st) fun ⟨_, _⟩ m => by cases m <;> first | exact id | exact nofun

variable (J) in
/-- The table of the oracle of runs, and the state of the engine. -/
abbrev Floor := ((z : G.Hash) → Option z.Ans) × (real J.X).σ
variable (J) in
abbrev floor : (x : J.E.Call ⊕ G.Hash) → Floor J → PMF (Two (Call.Ans J.E) Engine.Hash.Ans x × Floor J) :=
  under (real J.X).answer (keeps G.uniform)
theorem floor_oracle {t : Floor J} (z : G.Hash) : ∀ r ∈ (floor J (.inr z) t).support, r.2.2 = t.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  simp only [keeps] at hy
  split at hy
  · rw [mem_lawWith_pure.1 hy]
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact (mem_lawWith_sample.1 hz).2
theorem floor_engine {t : Floor J} {c : J.E.Call} {P : Call.Ans J.E c × J.E.Real → Prop}
    (l : Leaves P (SeedEngine.Setting.engine J.X c t.2.1)) : ∀ r ∈ (lawWith (floor J) (engine c) t).support, P (r.1, r.2.2.1) := by
  intro r hr
  rw [engine, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  rw [lawWith_call] at hz
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact lawWith_leaves l _ u hu
theorem floor_still {α : Type} {p : J.Code α} {t : Floor J} (q : p.Calls Sum.isLeft 0) :
    ∀ r ∈ (lawWith (floor J) p t).support, r.2.2 = t.2 := by
  induction p generalizing t with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (q b) r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases x with x | x
    · exact absurd q.1 (by simp)
    · exact (ih y.1 (q.2 y.1) r hb).trans (floor_oracle x y hy)

/-- No party has a book, a run or a view. -/
def Bare (st : J.State) : Prop := ∀ j, (st.party j).books = [] ∧ (st.party j).mind.runs = [] ∧ (st.party j).sights = []
/-- No stream is named and no salt is drawn. -/
def Shut (e : J.E.Real) : Prop := e.known = none ∧ ∀ j, e.salt j = none
theorem host_cold (x : J.Calls) {t : Floor J} (k : st.known = none) (b : Bare st) (c : Shut t.2.1) :
    ∀ r ∈ (lawWith (floor J) (host H C a s str x st) t).support, r.1.2.known = none → Bare r.1.2 ∧ Shut r.2.2.1 := by
  have same {o} : ∀ r ∈ (lawWith (floor J) (pure (o, st) : J.Code (J.Answer × J.State)) t).support,
      r.1.2.known = none → Bare r.1.2 ∧ Shut r.2.2.1 := fun r hr _ => by rw [mem_lawWith_pure.1 hr]; exact ⟨b, c⟩
  have act {i z} (hz : Acting i z) : ∀ r ∈ (lawWith (floor J) (acts H C a s str st i z) t).support,
      r.1.2.known = none → Bare r.1.2 ∧ Shut r.2.2.1 := fun r hr _ => by
    refine ⟨?_, floor_still (Label.still_acts z) r hr ▸ c⟩
    obtain ⟨mind, sights, e, f, tie⟩ := lawWith_leaves (leaves_acts hz) _ r hr
    have runs : mind.runs = [] := by
      rcases f with f | ⟨q, -, ⟨-, -, -, -, ne, -, -, -, -, -, ⟨_, -, f⟩, -⟩, -⟩
      · exact List.length_eq_zero_iff.1 (f.length.trans (by rw [(b i).2.1]; rfl))
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ne
        obtain ⟨_, w, -⟩ := f y (List.mem_append_left _ hy)
        simp [alone, Party.mem, (b i).1] at w
    have := (tie ⟨by rw [(b i).2.1, (b i).2.2]; rfl, fun n _ _ w => by simp [(b i).2.2] at w⟩).1
    rw [e]
    exact put_all (P := fun _ p => p.books = [] ∧ p.mind.runs = [] ∧ p.sights = []) b
      ⟨(b i).1, runs, List.length_eq_zero_iff.1 (this.trans (by rw [runs]; rfl))⟩
  have wait {i n} {f : J.Book → J.Code (J.Answer × J.State)} : (if (st.party i).mind.joined n = some true then
      (st.party i).books[n]?.elim (pure (.refused, st)) f else pure (.refused, st)) = pure (.refused, st) := by
    rw [(b i).1]; split_ifs <;> rfl
  rcases x with (z | z) | ask
  · intro r hr _
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    have : y.2.2.1 = t.2.1 :=
      floor_engine (c := .hash z) (P := fun r => r.2 = t.2.1) (leaves_map.2 (leaves_all (fun _ => rfl) _)) y hy
    exact ⟨b, (congrArg Shut this).mpr c⟩
  · intro r hr _
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨b, (congrArg (Shut ·.1) (floor_still (p := oracle z) (Prog.Calls.call_zero rfl _) y hy)).mpr c⟩
  cases ask with
  | fix =>
    intro r hr e
    simp only [host, if_pos k] at hr
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
    cases e
  | draw i =>
    intro r hr
    obtain ⟨⟨o, t'⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨rfl, e⟩ := floor_engine (P := fun r => r.1 = none ∧ r.2 = t.2.1)
      (by simp only [SeedEngine.Setting.engine, c.1]; rw [if_neg (by simp)]; exact ⟨rfl, rfl⟩) _ hy
    rw [mem_lawWith_pure.1 hr]
    exact fun _ => ⟨b, (congrArg Shut e).mpr c⟩
  | start i x =>
    simp only [host]
    cases J.request x (st.party i).books.length (byName (st.party i).books) with
    | none => exact same
    | some q =>
      have l : (st.party i).books.length = (st.party i).mem.reqs.length := by simp [Party.mem]
      simp only [Option.elim_some]
      rw [l, rules_join, pure_bind]
      split_ifs
      · intro r hr
        obtain ⟨⟨o, t'⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨rfl, e⟩ := floor_engine (P := fun r => r.1 = none ∧ r.2 = t.2.1) (by
          simp only [SeedEngine.Setting.engine]
          split
          · exact ⟨rfl, rfl⟩
          · rw [if_neg fun f => by simpa [c.2] using f.2.1]; exact ⟨rfl, rfl⟩) _ hy
        rw [mem_lawWith_pure.1 hr]
        exact fun _ => ⟨b, (congrArg Shut e).mpr c⟩
      · exact same
  | join | round | verdict | fail => simp only [host]; rw [wait]; exact same
  | approve | approved | reply | closeRun | restart => exact act (by exact rfl)
  | run i r =>
    simp only [host]
    cases own (st.party i).books r
    · exact same
    · simp only [Option.elim]
      split_ifs
      exacts [act (by exact rfl), same]
  | closeAttempt i x | drop i _ x =>
    simp only [host]
    cases item (st.party i).books x
    exacts [same, act (by exact rfl)]

/-! ## The two worlds -/

variable {Y : Option (G.H → G.Wires)} {D : G.H → Prop} {w : J.World} {key : G.H → G.Wires}
/-- Streams are named after the points, only parties in `D` have runs, and nothing has begun before streams are named. -/
structure Fine (Y : Option (G.H → G.Wires)) (D : G.H → Prop) (w : J.World) : Prop where
  named : w.1.1.known ≠ none → Y ≠ none
  idle : ∀ j, ¬ D j → (w.1.1.party j).mind.runs = []
  cold : w.1.1.known = none → Bare w.1.1 ∧ Shut w.1.2.2.1
/-- The world with the named points in its state. -/
def lift (Y : Option (G.H → G.Wires)) (w : J.World) : J.World := ((keyed (Y.getD 0) w.1.1, w.1.2), w.2)
theorem keyed_none {y} : (keyed y st).known = none ↔ st.known = none := Option.map_eq_none_iff
theorem fine_lift : Fine Y D (lift Y w) ↔ Fine Y D w :=
  ⟨fun f => ⟨fun k => f.named (mt keyed_none.1 k), f.idle, fun k => f.cold (keyed_none.2 k)⟩,
    fun f => ⟨fun k => f.named (mt keyed_none.2 k), f.idle, fun k => f.cold (keyed_none.1 k)⟩⟩
theorem lift_none (Y) (k : w.1.1.known = none) : lift Y w = w := by
  obtain ⟨⟨⟨_, p⟩, u⟩, h⟩ := w
  cases k; rfl
theorem oneKey_fine {x : J.Calls} (f : Fine Y D w) (ok : Allowed Y D x) : ∀ r ∈ (oneKey H C a s x w).support, Fine Y D r.2 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  refine ⟨fun k => ?_, fun j n => ?_, fun k => ?_⟩
  · rcases x with (y | y) | ask
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hu; exact f.named k
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hu; exact f.named k
    · exact ok.1
  · have := lawWith_leaves (host_other x (j := j) fun ask e q => by subst e; exact n (ok.2 j q)) _ u hu
    exact (congrArg (·.mind.runs) this).trans (f.idle j n)
  · have k₀ := lawWith_leaves (host_known x) _ u hu k
    exact host_cold x k₀ (f.cold k₀).1 (f.cold k₀).2 u hu k
theorem start_fine : ∀ w ∈ (World.start (J := J)).support, Fine Y D w ∧ w.1.1.known = none := by
  intro w hw
  obtain ⟨e, he, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain ⟨h, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
  obtain ⟨t, -, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  exact ⟨⟨fun k => (k rfl).elim, fun _ _ => rfl, fun _ => ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩⟩, rfl⟩
theorem coupled_map {α β : Type} {p : PMF α} (f : α → β) {P : α → Prop} (h : ∀ a ∈ p.support, P a) :
    Coupled (fun a b => b = f a ∧ P a) 1 0 p (p.map f) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_map]
  exact mean_mono _ fun a ha => hF _ _ ⟨rfl, h a ha⟩
theorem oneKey_of {x x' : J.Calls} (g : J.Answers x → J.Answers x') {y}
    (e : host H C a s (reads C w.2) x' (keyed y w.1.1) = (fun r => (g r.1, keyed y r.2)) <$>
      hostOn call H C (a, image a.2 s) key (fun st i _ => pure (reads C w.2 st i)) x w.1.1) :
    oneKey H C a s x' ((keyed y w.1.1, w.1.2), w.2) = (World.answer H C (a, image a.2 s) key x w).map
      fun r => (g r.1, (keyed y r.2.1.1, r.2.1.2), r.2.2) := by
  simp only [oneKey, World.answer, under, e, lawWith_map, PMF.map_comp]
  rfl
theorem given_on {y m σ} (f : Fine (some y) D w) (t : ∀ i, D i → key i = truePoints J a.2 s y i)
    (g : (keyed y w.1.1).Given H C a s m σ) : w.1.1.GivenOn H C (a, image a.2 s) key m σ := by
  obtain ⟨i, hi, u, hu, c, b, x, p, e₁, e₂, e₃, ran, e⟩ := g
  have k : w.1.1.known ≠ none := fun k => by
    have : u ∈ (w.1.1.party i).mind.runs := hu
    rw [((f.cold k).1 i).2.1] at this; cases this
  refine ⟨i, hi, u, hu, c, b, x, p, e₁, e₂, e₃, ran,
    e.trans (congrArg _ (funext fun l => sum_congr rfl fun n _ => sum_congr rfl fun j hj => ?_))⟩
  have d : D j := by_contra fun n => by
    obtain ⟨⟨⟨v, hv, -⟩, -⟩, -⟩ := ran j hj
    have : v ∈ (w.1.1.party j).mind.runs := hv
    rw [f.idle j n] at this; cases this
  rw [points_keyed k (t j d)]
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Keys.One
