import Refine.Yedoma.Proof.Script.Reduced
import Refine.Yedoma.Proof.Party.Returns
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]
open Sign (Script)
variable {E : Sight}

omit X in
theorem mem_mark {α : Type} {l : List (Pool.Held α)} {i s x} (h : x ∈ l) : ∃ y ∈ Pool.mark l i s, y.name = x.name ∧ y.item = x.item ∧
    (y.state = x.state ∨ y.state = s) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  refine ⟨(Pool.mark l i s)[j]'(by simpa [Pool.mark] using hj), List.getElem_mem _, ?_⟩
  simp only [Pool.mark, List.getElem_modify]
  split <;> simp
omit X in
theorem mark_names {α : Type} (l : List (Pool.Held α)) (i s) : (Pool.mark l i s).map (·.name) = l.map (·.name) := by
  apply List.ext_getElem (by simp [Pool.mark])
  intro j _ _
  simp only [Pool.mark, List.getElem_map, List.getElem_modify]
  split <;> rfl
omit X in
theorem find_names {α : Type} {l m : List (Pool.Held α)} (h : l.map (·.name) = m.map (·.name)) (y) : Pool.find l y = Pool.find m y := by
  have len : l.length = m.length := by simpa using congrArg List.length h
  unfold Pool.find lastWith
  rw [len]
  congr 1
  refine List.filter_congr fun i _ => ?_
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map] at this
  cases hl : l[i]? <;> cases hm : m[i]? <;> simp_all
omit X in
theorem find_some {α : Type} {l : List (Pool.Held α)} {x} (h : x ∈ l) : ∃ i, Pool.find l x.name = some i := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  refine Option.ne_none_iff_exists'.1 fun e => ?_
  have := List.getLast?_eq_none_iff.1 e
  simpa [hj] using List.filter_eq_nil_iff.1 this j (by simpa using hj)

omit X in
/-- Spending the parts K of started attempts changes states of parts alone. -/
theorem spend_keeps (K : PoolKeeps) {p} {P : Pool} (s : P.Sound p) (places : List (ℕ × ℕ)) (listed)
    (h : ∀ z ∈ places, ∃ a ∈ P.attempts, a.started ∧ Pool.find P.parts a.kept = some z.2) : let Q := P.spend places listed
    Q.Sound p ∧ Q.attempts = P.attempts ∧ Q.gates = P.gates ∧ Q.broken = P.broken ∧ Q.parts.map (·.name) = P.parts.map (·.name) ∧
      ∀ c, P.Locks c → Q.Locks c := by
  unfold Pool.spend
  have h : ∀ z ∈ places.zipIdx, ∃ a ∈ P.attempts, a.started ∧ Pool.find P.parts a.kept = some z.1.2 :=
    fun z hz => h z.1 (List.fst_mem_of_mem_zipIdx hz)
  generalize places.zipIdx = l at h
  induction l using List.reverseRecOn with
  | nil => exact ⟨s, rfl, rfl, rfl, rfl, fun _ h => h⟩
  | append_singleton l z ih =>
    obtain ⟨s', a, g, b, n, k⟩ := ih fun y hy => h y (by simp [hy])
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · obtain ⟨x, hx, st, e⟩ := h z (by simp)
      obtain ⟨u, v⟩ := ((K p).2 _ s').2.2.2.2.2.2.2 x (a ▸ hx) st z.1.2 (by rw [Option.mem_def, find_names n]; exact e)
      exact ⟨u, a, g, b, (mark_names _ _ _).trans n, fun c hc => v c (k c hc)⟩
    · exact ⟨s', a, g, b, n, k⟩

omit X in
theorem mapM_all {α β : Type} {f : α → Option β} {p : β → Prop} {l : List α} (h : ∀ a ∈ l, ∃ b ∈ f a, p b) :
    ∃ m, l.mapM f = some m ∧ ∀ b ∈ m, p b := by
  induction l with
  | nil => exact ⟨[], rfl, nofun⟩
  | cons a l ih =>
    obtain ⟨b, hb, pb⟩ := h a (by simp)
    obtain ⟨m, e, pm⟩ := ih fun x hx => h x (by simp [hx])
    exact ⟨b :: m, by simp [List.mapM_cons, Option.mem_def.1 hb, e], by simpa [pb] using pm⟩
omit X in
theorem places_len (P : Pool) (names : List Name) : (P.places names).length ≤ names.length :=
  (List.length_filterMap_le _ _).trans ((List.takeWhile_sublist _).length_le.trans (by simp))

/-- The run in work before its next message. -/
structure Ready (E : Sight) (h : Holder) (f : Flight) : Prop where
  run : ∃ x, E.Runs f.run x ∧ f.script.Good E x.net ∧ x.net.terms = h.keys.terms ∧ x.done = f.script.done ∧ x.stage = .ready
  script : f.script.p = h.p ∧ f.script.tries.length = f.request.attempts.length ∧ f.script.gates = f.request.gates.length
  sets : f.request.approvers.val < 2 ^ h.p.n
  items : (∀ y ∈ f.request.attempts, ∃ a ∈ h.pool.attempts, a.name = y ∧ a.started) ∧
    ∀ g ∈ f.request.gates, ∃ x ∈ h.pool.gates, x.name = g ∧ x.state ≠ .free
/-- A refusal leaves a state that the close mends. -/
def Ends (E : Sight) (a : Holder.Move) : Prop := Loose E a.2 ∧ (a.1.isOk → a.2.Good E)

theorem ends_err {h : Holder} {e} (L : Loose E h) : Ends E (.error e, h) := ⟨L, fun x => by cases x⟩
omit X in
theorem none_ok {α : Type} {e : Abort} {p : α → Prop} : ∀ g ∈ (Except.error e : Except Abort α).toOption, p g := by
  simp [Except.toOption]

theorem give_good (S : Safe) (W : Laws E) {h : Holder} {f : Flight} (L : Loose E h) (R : Ready E h f) (places : List (ℕ × ℕ))
    (len : places.length = f.request.attempts.length)
    (at' : ∀ z ∈ places, ∃ a ∈ h.pool.attempts[z.1]?, ∃ y ∈ h.pool.parts[z.2]?, y.name = a.kept) :
    ∃ P r, h.give f places = some (P, r) ∧ Loose E { h with pool := P } ∧ P.broken = h.pool.broken ∧
      Ready E { h with pool := P } { f with run := r } := by
  obtain ⟨x, runs, good, terms, done, stage⟩ := R.run
  obtain ⟨n, -, sound, -⟩ := id good
  obtain ⟨g, pres, hg⟩ : ∃ g, h.present f = some g ∧ (0 < f.script.begun → ∃ k ∈ g, k < h.pool.gates.length) := by
    unfold Holder.present
    split
    · next pos =>
      have lt : f.script.begun - 1 < f.request.gates.length := by have := sound.plain.2.2.2.2.1; have := R.script.2.2; omega
      obtain ⟨y, hy, e, -⟩ := R.items.2 _ (List.getElem_mem lt)
      obtain ⟨k, hk⟩ := find_some hy
      exact ⟨some k, by simp [lt, ← e, hk], fun _ => ⟨k, rfl, lastWith_lt hk⟩⟩
    · next zero => exact ⟨none, rfl, fun h => (zero h).elim⟩
  obtain ⟨P, hP, s, pa, pp, pb, pl, pg⟩ : ∃ P, P = (if f.script.spendGate then g.elim h.pool h.pool.spendGate else h.pool) ∧ P.Sound h.p ∧
      P.attempts = h.pool.attempts ∧ P.parts = h.pool.parts ∧ P.broken = h.pool.broken ∧ P.gates.length = h.pool.gates.length ∧
      ∀ y ∈ h.pool.gates, y.state ≠ .free → ∃ z ∈ P.gates, z.name = y.name ∧ z.state ≠ .free := by
    refine ⟨_, rfl, ?_⟩
    rcases g with _ | k <;> by_cases sg : f.script.spendGate <;> simp only [sg, if_true, Option.elim, Bool.false_eq_true, if_false]
    rotate_left 3
    iterate 3 exact ⟨L.pool.1, trivial, trivial, trivial, trivial, fun y hy s => ⟨y, hy, rfl, s⟩⟩
    refine ⟨((S.keeps h.p).2 _ L.pool.1).2.2.2.2.2.2.1 k, rfl, rfl, rfl, by simp [Pool.spendGate, Pool.mark], fun y hy s => ?_⟩
    obtain ⟨z, hz, e, -, e'⟩ := mem_mark (i := k) (s := .spent) hy
    exact ⟨z, hz, e, by rcases e' with e' | e' <;> simp [e', s]⟩
  obtain ⟨held, hh, fits⟩ := mapM_all (f := P.held) (p := (·.Fits h.p)) (l := places) fun z hz => by
    obtain ⟨a, ha, y, hy, e⟩ := at' z hz
    have sa := L.pool.1.attempts a (List.mem_of_getElem? ha)
    have my := List.mem_of_getElem? hy
    exact ⟨⟨a.low, y.item, a.fresh⟩, by simp [Pool.held, pa, pp, Option.mem_def.1 ha, Option.mem_def.1 hy],
      sa.1, (sa.2.2.2.1 y my e).1, (L.pool.1.parts y my).1, sa.2.2.1, sa.2.1⟩
  obtain ⟨valid, -, -, -, deg⟩ := fixed_facts L.fixed
  have sup : Sign.Supplied h.share (SeedEngine.degreeOf h.keys.terms) f.script held ((g.bind (P.gates[·]?)).elim [] (·.item.m)) := by
    refine ⟨⟨L.fixed.1, R.script.1.symm, by rw [R.script.1]; exact deg⟩, ⟨by rw [mapM_len hh, len, R.script.2.1], by
      rw [R.script.1]; exact fits, fun pos => ?_⟩, sound.plain.1, fun w hw => (sound.wants.2 w hw).1⟩
    obtain ⟨k, rfl, lt⟩ := hg pos
    rw [← pl] at lt
    simpa [lt] using (s.gates _ (List.getElem_mem lt)).1.2
  obtain ⟨_, r, gave, runs'⟩ := S.give E W.serves.toServes _ _ _ _ _ x good sup (by rw [R.script.1, terms]; exact L.fixed.2.2.1.1) stage done _ runs
  refine ⟨P, r, ?_, L.swap s (by simp [Pool.size, pa, pp, pl]) (fun c hc => by unfold Pool.Locks; rw [pp]; exact hc), pb,
    ⟨x, runs', good, terms, done, stage⟩, R.script, R.sets, fun y hy => pa ▸ R.items.1 y hy, fun y hy => ?_⟩
  · simp only [Holder.give, pres, Option.bind_eq_bind, Option.bind_some, ← hP, hh, given_some.2 ⟨sup, rfl⟩, gave]
    rfl
  · obtain ⟨z, hz, e, st⟩ := R.items.2 y hy
    obtain ⟨z', hz', e', st'⟩ := pg z hz st
    exact ⟨z', hz', e'.trans e, st'⟩

theorem send_good (S : Safe) (W : Laws E) {h : Holder} {f : Flight} (L : Loose E h) (b : h.pool.broken = false) (R : Ready E h f)
    (asks : f.asks = false) : ∃ a ∈ h.send f, Ends E a := by
  unfold Holder.send
  have each : ∀ z ∈ h.pool.places f.request.attempts, ∃ a ∈ h.pool.attempts[z.1]?, a.started ∧ Pool.find h.pool.parts a.kept = some z.2 := by
    intro z hz
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hz
    obtain ⟨y, hy, e⟩ := places_get hj
    obtain ⟨a, ha, n, k, -⟩ := place_lt (i := z.1) (k := z.2) e
    obtain ⟨a', ha', n', st⟩ := R.items.1 y (List.mem_of_getElem? hy)
    obtain rfl : a = a' := List.inj_on_of_nodup_map L.pool.1.names.2.2 (List.mem_of_getElem? ha) ha' (n.trans n'.symm)
    exact ⟨a, ha, st, k⟩
  obtain ⟨s, pa, pg, pb, pn, pl⟩ := spend_keeps S.keeps L.pool.1 _ f.script.spend fun z hz => by
    obtain ⟨a, ha, x⟩ := each z hz
    exact ⟨a, List.mem_of_getElem? ha, x⟩
  have L1 := L.swap s (by have := congrArg List.length pn; simp only [List.length_map] at this; simp [Pool.size, pa, pg, this]) pl
  dsimp only
  split
  · exact ⟨_, rfl, ends_err L1⟩
  · next full =>
    obtain ⟨P, r, gave, L2, pb2, R2⟩ := give_good S W L1 (f := f) ⟨R.run, R.script, R.sets, fun y hy => pa ▸ R.items.1 y hy, fun y hy => pg ▸ R.items.2 y hy⟩ _
      (le_antisymm (places_len _ _) (not_lt.1 full)) fun z hz => by
        obtain ⟨a, ha, -, k⟩ := each z hz
        rw [← find_names pn] at k
        exact ⟨a, by rw [pa]; exact ha, lastWith_mem k⟩
    obtain ⟨x, runs, good, terms, done, stage⟩ := R2.run
    obtain ⟨o, r', sent, post⟩ := W.serves.send x h.keys L.fixed.2.1 r runs
    simp only [gave, Option.bind_eq_bind, Option.bind_some, sent]
    cases o with
    | error e => exact ⟨_, rfl, ends_err L2⟩
    | ok m =>
      refine ⟨_, rfl, ?_⟩
      dsimp only [Ends]
      split
      · have := withdraw_good S L2
        exact ⟨loose this, fun _ => this⟩
      · have L3 : Loose E { h with pool := P, flight := some { f with run := r' } } := ⟨L2.fixed, L2.pool, L2.joined, L2.work⟩
        refine ⟨L3, fun _ => L3.good (pb2.trans (pb.trans b)) ?_⟩
        rintro _ ⟨⟩
        refine ⟨⟨_, (post (by simp [Except.toOption])).2, good, terms, done, ?_⟩, R2.script, ⟨R2.sets, by simp [asks]⟩, R2.items⟩
        simp only [asks, Bool.false_eq_true, if_false]
        split <;> nofun

theorem advance_good (S : Safe) (W : Laws E) {h : Holder} {f : Flight} (F : h.Fixed) (G : f.Good E h) (asks : f.asks = false) (reply) :
    ∃ o ∈ h.advance f reply, ∀ g ∈ o.toOption, Ready E h g ∧ g.asks = false := by
  obtain ⟨x, runs, good, terms, done, stage⟩ := G.run
  simp only [asks, Bool.false_eq_true, if_false] at stage
  obtain ⟨o, r, took, post⟩ := W.serves.take x h.keys reply F.2.1 _ runs
  unfold Holder.advance
  simp only [took, Option.bind_eq_bind, Option.bind_some]
  cases o with
  | error e => exact ⟨.error e, rfl, none_ok⟩
  | ok u =>
    obtain ⟨-, runs'⟩ := (post rfl).resolve_left fun e => stage e.1
    obtain ⟨n, -, sound, -, -, -, isRun, -⟩ := id good
    obtain ⟨le, -, -, few, -, -, -, -, -, -, -, -, -, stand⟩ := W.serves.state _ _ runs'
    have few := few isRun
    dsimp only at le few stand
    obtain ⟨o, s, next, e1, -, e3, e4, -, e6, plain, grown, -⟩ := (S.script E W.builds).2 f.script x.net (replies r) h.G.t good (by omega)
      (Sign.reduced_replies r) (by rw [← done]; exact stand nofun)
    have script : s.p = h.p ∧ s.tries.length = f.request.attempts.length ∧ s.gates = f.request.gates.length :=
      ⟨e1.trans G.script.1, by rw [← G.script.2.1]; simpa using congrArg List.length e6, e3.trans G.script.2.2⟩
    simp only [given_some.2 ⟨sound.plain.1, rfl⟩, Option.bind_some, next]
    rcases o with e | (_ | P) | _ | _
    · exact ⟨.error e, rfl, none_ok⟩
    · refine ⟨.ok { f with script := s, run := r }, rfl, ?_⟩
      rintro _ ⟨⟩
      exact ⟨⟨⟨_, runs', plain rfl, terms, by rw [e4, ← done], rfl⟩, script, G.sets.1, G.items⟩, asks⟩
    · obtain ⟨m, R, plans, good', terms'⟩ := grown P rfl
      obtain ⟨o, r', grew, post⟩ := W.serves.grow _ h.keys P m R F.2.1 plans _ runs'
      refine ⟨o.map fun _ => { f with script := s, run := r' }, by simp only [grew]; rfl, ?_⟩
      cases o with
      | error e => exact none_ok
      | ok u =>
        rintro _ ⟨⟩
        exact ⟨⟨⟨_, (post rfl).2, good', terms'.trans terms, by rw [e4, ← done], rfl⟩, script, G.sets.1, G.items⟩, asks⟩
    · exact ⟨.error .Test, rfl, none_ok⟩
    · exact ⟨.error .Test, rfl, none_ok⟩

theorem reply_good (S : Safe) (W : Laws E) {h : Holder} (G : h.Good E) (a m) : ∃ x ∈ h.reply a m, Ends E x := by
  unfold Holder.reply
  have L := loose G
  split
  · exact ⟨_, rfl, ends_err L⟩
  · next f e =>
    have g := G.flight f e
    have L0 : Loose E { h with flight := none } := ⟨L.fixed, L.pool, L.joined, L.work⟩
    dsimp only
    split
    · exact ⟨_, rfl, ends_err L0⟩
    split
    · next asks =>
      simp only [given_some.2 ⟨g.sets.1, rfl⟩, Option.bind_eq_bind, Option.bind_some]
      split
      · exact ⟨_, rfl, ends_err L0⟩
      split
      · exact ⟨_, rfl, ends_err L0⟩
      obtain ⟨x, r1, r2, r3, r4, r5⟩ := g.run
      rw [if_pos asks] at r5
      exact send_good S W (h := { h with flight := none, approved := some (f.name, f.request) }) ⟨L.fixed, L.pool, L.joined, L.work⟩
        G.pool.2.1 ⟨⟨x, r1, r2, r3, r4, r5⟩, g.script, g.sets.1, g.items⟩ rfl
    · next asks =>
      obtain ⟨o, ho, post⟩ := advance_good S W (h := { h with flight := none }) G.fixed ⟨g.run, g.script, g.sets, g.items⟩
        (by simpa using asks) (slice m.val.tail)
      simp only [Option.mem_def.1 ho, Option.bind_eq_bind, Option.bind_some]
      cases o with
      | error e => exact ⟨_, rfl, ends_err L0⟩
      | ok f' => exact send_good S W L0 G.pool.2.1 (post f' rfl).1 (post f' rfl).2

end Refine.Yedoma.PartyProof
