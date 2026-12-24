import ExactSeeds.SlotBatch.Proof.Joined.MissView
import ExactSeeds.SlotBatch.Proof.Joined.MissTools
/-! # The invariant of the simulator of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (put)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

/-- What the proof reads of a program. -/
structure Nice (P : J.E.Program) : Prop where
  tied : 1 ≤ P.tied ∧ P.tied + 1 ≤ P.span ∧ P.span ≤ P.last
  coin : P.when (.coin false) = P.tied + 1
  all : P.targets = P.preparers
  narrow : P.narrow ⊆ P.preparers ∧ (P.narrow \ J.E.corrupt).Nonempty
  rounds : ∀ p, P.round p ≤ P.span ∧ (P.when (.prog p) = P.round p ∨ (P.when (.prog p) = 0 ∧ P.round p = 0))
/-- Each program of the profile is such. -/
def AllNice (J : Setup Γ G) : Prop := ∀ x z, J.X.parse x = some z → Nice z.prog

/-- The run waits for Join or is live. -/
def Holds (sim : J.E.Sim) (i : J.E.H) (n : ℕ) (L : J.E.Copy) : Prop := sim.runs i n = .joining L ∨ sim.runs i n = .live L
/-- The digest of the main view before the round of the first coin. -/
def key (P : J.E.Program) (T : J.E.Track) : J.E.Dg := (T.main.upto P.tied).now
/-- All honest senders of the coin have sent on the main view. -/
def AllSent (sim : J.E.Sim) (P : J.E.Program) (T : J.E.Track) : Prop :=
  P.tied ≤ T.main.len ∧ ∀ j ∈ P.narrow \ J.E.corrupt, (sim.sent (P.tied + 1) (key P T) j).isSome
/-- A call on the digest `d` holds the coin `τ`, and leads to `g`. -/
def Through (T : J.Table) (P : J.E.Program) (d : J.E.Dg) (τ : J.E.K.Λ) (g : J.E.Dg) : Prop :=
  ∃ e y m, T (.chain (P.tied + 1) d e) = some y ∧ J.X.read P (P.tied + 1) e = some m ∧ m (.coin false) = τ ∧ Reaches T y.1 g
/-- The replies of the view through round `r`, but for private ones. -/
def namedOf (P : J.E.Program) (v : J.E.View) (r : ℕ) : J.E.Replies := fun p =>
  if P.round p ≤ r ∧ P.round p ≠ 0 ∧ P.target p = none then P.replies v.seen p else 0
/-- The stand of a run at the functionality is on the name `rid`. -/
def Stands (l : Low J h) (i : J.E.H) (n : ℕ) (rid : J.E.Dg) : Prop :=
  ∀ rid', (l.s.stand i n = .joined rid' ∨ ∃ r, l.s.stand i n = .going rid' r) → rid' = rid

/-- What holds of a name that is not doomed. -/
structure Calm (sim : J.E.Sim) (l : Low J h) (rid : J.E.Dg) (P : J.E.Program) (T : J.E.Track) : Prop where
  stage : T.stage = min T.main.len P.span
  named : (l.seen rid).1 = namedOf P T.main T.stage
  coin : T.record (.coin false) ≠ none ↔ AllSent sim P T
  dead : ∀ ms g, Unoffered l rid ms g → ∀ τ, T.record (.coin false) = some τ → ¬ Through l.T P (key P T) τ g

structure TopOk (sim : J.E.Sim) (l : Low J h) : Prop where
  run : ∀ i n L, Holds sim i n L → i ∉ J.E.corrupt ∧ (∃ B, l.s.records L.view.rid = some B ∧ B.req = L.req ∧ (B.priv i).isSome) ∧
    i ∈ L.req.prog.targets ∧ Stands l i n L.view.rid
  joining : ∀ i n L, sim.runs i n = .joining L → L.view.steps = []
  once : ∀ i n n' L L', Holds sim i n L → Holds sim i n' L' → L.view.rid = L'.view.rid → n = n'
  live : ∀ i n L, sim.runs i n = .live L → l.pages L.view.rid ≠ none ∧ Path l.T L.req.prog L.view ∧
    ∀ T, sim.tracks L.view.rid = some T → ¬ T.doomed → L.view = T.main.upto L.view.len ∧
      (L.req.prog.tied ≤ L.view.len → (sim.sent (L.req.prog.tied + 1) (key L.req.prog T) i).isSome)
  tracked : ∀ rid, l.s.records rid ≠ none → sim.tracks rid ≠ none
  track : ∀ rid T, sim.tracks rid = some T → ∃ B, l.s.records rid = some B ∧ T.main.rid = rid ∧ Path l.T B.req.prog T.main ∧
    (∀ j, (T.macs j).isSome → (B.priv j).isSome) ∧ T.stage = (l.seen rid).2 ∧
    (l.pages rid = none → T.record (.coin false) = none) ∧ (¬ T.doomed → Calm sim l rid B.req.prog T)
  sent : ∀ r d j, (sim.sent r d j).isSome → ∃ rid B ms, l.s.records rid = some B ∧ J.Leads l.T B.req.prog rid ms d ∧
    (B.priv j).isSome ∧ (∀ T, sim.tracks rid = some T → T.doomed ∨ ms.length ≤ T.main.len) ∧
    ∀ n L, Holds sim j n L → L.view.rid = rid → sim.runs j n = .live L ∧ ms.length ≤ L.view.len
  told : ∀ d j, (sim.told d j).isSome → ∃ rid B ms, l.s.records rid = some B ∧ J.Leads l.T B.req.prog rid ms d ∧
    ∀ T, sim.tracks rid = some T → ¬ T.doomed → B.req.prog.tied ≤ T.main.len ∧
      (sim.sent (B.req.prog.tied + 1) (key B.req.prog T) j).isSome

/-- No coin is drawn for a name that had no page at the start of the call. -/
def Unset (l₀ : Low J h) (sim : J.E.Sim) : Prop :=
  ∀ rid T, l₀.pages rid = none → sim.tracks rid = some T → T.record (.coin false) = none
/-- Each digest at which a coin was drawn lies on a walk from a name with a coin. -/
def Tested (sim : J.E.Sim) (l : Low J h) : Prop := ∀ k ∈ l.φ.tested, ∃ rid B ms T, l.s.records rid = some B ∧
  J.Leads l.T B.req.prog rid ms k.2 ∧ sim.tracks rid = some T ∧ T.record (.coin false) ≠ none

/-- The track `T'` comes after `T`. -/
structure Ext (T T' : J.E.Track) : Prop where
  doomed : T.doomed → T'.doomed
  main : T.main = T'.main.upto T.main.len
  macs : T'.macs = T.macs
  coin : T'.record (.coin false) = T.record (.coin false)
theorem Ext.refl (T : J.E.Track) : Ext T T := ⟨id, (upto_all le_rfl).symm, rfl, rfl⟩
theorem len_le {v w : J.E.View} {r : ℕ} (e : v = w.upto r) : v.len ≤ w.len := by rw [e, upto_len]; omega
theorem Ext.upto {T T' : J.E.Track} (x : Ext T T') {k : ℕ} (hk : k ≤ T.main.len) : T'.main.upto k = T.main.upto k := by
  rw [x.main, upto_upto, min_eq_left hk]
theorem Ext.key {T T' : J.E.Track} (x : Ext T T') {P : J.E.Program} (hk : P.tied ≤ T.main.len) : key P T' = key P T := by
  rw [Miss.key, x.upto hk]; rfl

theorem Through.back {l l' : Low J h} (ok : LowOk l) (ok' : LowOk l') (gr : Grows l l') {rid ms g P d τ}
    (u : Unoffered l rid ms g) (t : Through l'.T P d τ g) : Through l.T P d τ g := by
  obtain ⟨y, hy, w, -⟩ := u
  obtain ⟨B, hB, -⟩ := ok.page rid y hy
  obtain ⟨e, y', m, h1, h2, h3, h4⟩ := t
  obtain ⟨k1, k2⟩ := Miss.back ok' gr.table (ok.named rid B hB).1 w _ h4
  exact ⟨e, y', m, k2 _ _ _ _ h1 rfl, h2, h3, k1⟩

theorem Stands.move {l₀ l l' : Low J h} (mv : Moves l₀ l l') {i n rid} (s : Stands l i n rid) : Stands l' i n rid :=
  fun rid' e => s rid' (e.elim (fun e => .inl (mv.joined _ _ _ e)) fun ⟨_, e⟩ => mv.stays _ _ _ _ e)
theorem page_some {l l' : Low J h} (gr : Grows l l') {rid} (e : l.pages rid ≠ none) : l'.pages rid ≠ none :=
  fun e' => e (gr.page_none e')

/-- The invariant after calls below, and a step of tracks that draws no coin. -/
theorem TopOk.move {l₀ l l' : Low J h} {sim sim' : J.E.Sim} (ok : TopOk sim l) (lo : LowOk l) (lo' : LowOk l')
    (mv : Moves l₀ l l') (z : Unset l₀ sim) (er : sim'.runs = sim.runs) (es : sim'.sent = sim.sent) (et : sim'.told = sim.told)
    (keep : ∀ rid, sim.tracks rid ≠ none → sim'.tracks rid ≠ none)
    (tr : ∀ rid T', sim'.tracks rid = some T' → ∃ T, sim.tracks rid = some T ∧ Ext T T' ∧ T'.main.rid = T.main.rid ∧
      ∀ B, l.s.records rid = some B → Path l'.T B.req.prog T'.main ∧ T'.stage = (l'.seen rid).2 ∧ (¬ T'.doomed →
        T'.stage = min T'.main.len B.req.prog.span ∧ (l'.seen rid).1 = namedOf B.req.prog T'.main T'.stage ∧
        (AllSent sim B.req.prog T' → B.req.prog.tied ≤ T.main.len))) :
    TopOk sim' l' ∧ Unset l₀ sim' := by
  have H : ∀ i n L, Holds sim' i n L ↔ Holds sim i n L := fun i n L => by simp only [Holds, er]
  refine ⟨⟨fun i n L a => ?_, fun i n L a => ok.joining i n L (er ▸ a), fun i n n' L L' a b => ok.once i n n' L L' ((H ..).1 a) ((H ..).1 b),
    fun i n L a => ?_, fun rid a => keep rid (ok.tracked rid fun e => a (mv.same rid e)), fun rid T' e => ?_, fun r d j a => ?_,
    fun d j a => ?_⟩, fun rid T' a e => ?_⟩
  · obtain ⟨k1, ⟨B, k2, k3, k4⟩, k5, k6⟩ := ok.run i n L ((H ..).1 a)
    obtain ⟨B', m1, m2, m3⟩ := mv.records _ B k2
    exact ⟨k1, ⟨B', m1, m2.trans k3, m3 _ k4⟩, k5, k6.move mv⟩
  · obtain ⟨k1, k2, k3⟩ := ok.live i n L (er ▸ a)
    refine ⟨page_some mv.toGrows k1, k2.mono mv.table, fun T' e nd => ?_⟩
    obtain ⟨T, e0, x, -⟩ := tr _ T' e
    obtain ⟨m1, m2⟩ := k3 T e0 fun d => nd (x.doomed d)
    refine ⟨by rw [x.upto (len_le m1)]; exact m1, fun ht => ?_⟩
    rw [es, x.key (ht.trans (len_le m1))]; exact m2 ht
  · obtain ⟨T, e0, x, xr, k⟩ := tr rid T' e
    obtain ⟨B, b1, b2, -, b4, -, b6, b7⟩ := ok.track rid T e0
    obtain ⟨B', m1, m2, m3⟩ := mv.records _ B b1
    obtain ⟨k1, k2, k3⟩ := k B b1
    refine ⟨B', m1, xr.trans b2, m2 ▸ k1, fun j a => m3 j (b4 j (x.macs ▸ a)), k2, fun a => ?_, fun nd => ?_⟩
    · rw [x.coin]; exact b6 (mv.toGrows.page_none a)
    obtain ⟨c1, c2, c3⟩ := k3 nd
    have calm := b7 fun d => nd (x.doomed d)
    rw [m2]
    refine ⟨c1, c2, ?_, fun ms g u τ eτ t => ?_⟩
    · rw [x.coin, calm.coin]
      constructor
      · exact fun a => ⟨a.1.trans (len_le x.main), by rw [es, x.key a.1]; exact a.2⟩
      · intro a
        have a' : AllSent sim B.req.prog T' := ⟨a.1, es ▸ a.2⟩
        exact ⟨c3 a', by rw [← x.key (c3 a')]; exact a'.2⟩
    · rw [x.coin] at eτ
      rcases mv.offered rid ms g u with u | u
      · rw [x.key (calm.coin.1 (by simp [eτ])).1] at t
        exact calm.dead ms g u τ eτ (t.back lo lo' mv.toGrows u)
      · rw [z rid T u e0] at eτ; cases eτ
  · obtain ⟨rid, B, ms, k1, k2, k3, k4, k5⟩ := ok.sent r d j (es ▸ a)
    obtain ⟨B', m1, m2, m3⟩ := mv.records _ B k1
    refine ⟨rid, B', ms, m1, m2 ▸ leads_mono mv.table k2, m3 _ k3, fun T' e => ?_, fun n L a e => er ▸ k5 n L ((H ..).1 a) e⟩
    obtain ⟨T, e0, x, -⟩ := tr _ T' e
    exact (k4 T e0).imp x.doomed fun a => a.trans (len_le x.main)
  · obtain ⟨rid, B, ms, k1, k2, k3⟩ := ok.told d j (et ▸ a)
    obtain ⟨B', m1, m2, -⟩ := mv.records _ B k1
    refine ⟨rid, B', ms, m1, m2 ▸ leads_mono mv.table k2, fun T' e nd => ?_⟩
    obtain ⟨T, e0, x, -⟩ := tr _ T' e
    obtain ⟨c1, c2⟩ := k3 T e0 fun d => nd (x.doomed d)
    rw [m2, es, x.key c1]
    exact ⟨c1.trans (len_le x.main), c2⟩
  · obtain ⟨T, e0, x, -⟩ := tr _ T' e
    rw [x.coin]; exact z rid T a e0

/-- The invariant after calls that name no round. -/
theorem TopOk.soft {l₀ l l' : Low J h} {sim : J.E.Sim} (ok : TopOk sim l) (lo : LowOk l) (lo' : LowOk l') (sf : Soft l₀ l l')
    (z : Unset l₀ sim) : TopOk sim l' :=
  (ok.move lo lo' sf.toMoves z rfl rfl rfl (fun _ => id) fun rid T e => ⟨T, e, .refl T, rfl, fun B hB => by
    obtain ⟨B', b1, -, b3, -, b5, -, b7⟩ := ok.track rid T e
    obtain rfl : B' = B := Option.some.inj (b1.symm.trans hB)
    rw [sf.seen]
    exact ⟨b3.mono sf.table, b5, fun nd => ⟨(b7 nd).stage, (b7 nd).named, fun a => a.1⟩⟩⟩).1

theorem put_same {β : Type} (s : J.E.H → ℕ → β) (i n b) : put s i n b i n = b := by simp [put]
theorem put_ne {β : Type} (s : J.E.H → ℕ → β) {i n i' n'} (b) (e : (i', n') ≠ (i, n)) : put s i n b i' n' = s i' n' := by
  by_cases hi : i' = i
  · subst hi; simp [put, update_of_ne (fun hn => e (congrArg _ hn))]
  · simp [put, update_of_ne hi]

/-- A run may end, or change in parts that the invariant does not read. -/
theorem TopOk.fewer {sim sim' : J.E.Sim} {l : Low J h} (ok : TopOk sim l) (ek : sim'.tracks = sim.tracks)
    (es : sim'.sent = sim.sent) (et : sim'.told = sim.told)
    (j : ∀ i n L', sim'.runs i n = .joining L' → sim.runs i n = .joining L')
    (v : ∀ i n L', sim'.runs i n = .live L' → ∃ L, sim.runs i n = .live L ∧ L'.req = L.req ∧ L'.view = L.view) : TopOk sim' l := by
  have H : ∀ i n L', Holds sim' i n L' → ∃ L, Holds sim i n L ∧ L'.req = L.req ∧ L'.view = L.view := fun i n L' a =>
    a.elim (fun a => ⟨L', .inl (j _ _ _ a), rfl, rfl⟩) fun a => let ⟨L, b, c⟩ := v _ _ _ a; ⟨L, .inr b, c⟩
  refine ⟨fun i n L' a => ?_, fun i n L a => ok.joining i n L (j _ _ _ a), fun i n n' L L' a b e => ?_, fun i n L' a => ?_,
    ek ▸ ok.tracked, fun rid T e => ?_, fun r d i a => ?_, fun d i a => ?_⟩
  · obtain ⟨L, b, c, d⟩ := H _ _ _ a; rw [c, d]; exact ok.run i n L b
  · obtain ⟨M, b1, -, d1⟩ := H _ _ _ a; obtain ⟨M', b2, -, d2⟩ := H _ _ _ b
    exact ok.once i n n' M M' b1 b2 (by rw [← d1, ← d2, e])
  · obtain ⟨L, b, c, d⟩ := v _ _ _ a; rw [c, d, ek, es]; exact ok.live i n L b
  · obtain ⟨B, b1, b2, b3, b4, b5, b6, b7⟩ := ok.track rid T (ek ▸ e)
    exact ⟨B, b1, b2, b3, b4, b5, b6, fun nd => ⟨(b7 nd).stage, (b7 nd).named, by
      rw [(b7 nd).coin, AllSent, AllSent, es], (b7 nd).dead⟩⟩
  · obtain ⟨rid, B, ms, k1, k2, k3, k4, k5⟩ := ok.sent r d i (es ▸ a)
    refine ⟨rid, B, ms, k1, k2, k3, ek ▸ k4, fun n L' a e => ?_⟩
    rcases a with a | a
    · have := (k5 n L' (.inl (j _ _ _ a)) e).1; rw [j _ _ _ a] at this; cases this
    · obtain ⟨L, b, -, d⟩ := v _ _ _ a; exact ⟨a, d ▸ (k5 n L (.inr b) (d ▸ e)).2⟩
  · rw [ek, es]; exact ok.told d i (et ▸ a)
/-- The state with one run ended. -/
def ended (sim : J.E.Sim) (i : J.E.H) (n : ℕ) : J.E.Sim := { sim with runs := put sim.runs i n .over }
theorem over_runs {sim : J.E.Sim} {i n i' n' x} (e : put sim.runs i n .over i' n' = x) (hx : x ≠ .over) :
    (i', n') ≠ (i, n) ∧ sim.runs i' n' = x := by
  by_cases k : (i', n') = (i, n)
  · cases k; rw [put_same] at e; exact (hx e.symm).elim
  · exact ⟨k, by rwa [put_ne _ _ k] at e⟩
theorem TopOk.stop {sim sim' : J.E.Sim} {l : Low J h} (ok : TopOk sim l) {i n} (er : sim'.runs = put sim.runs i n .over)
    (ek : sim'.tracks = sim.tracks) (es : sim'.sent = sim.sent) (et : sim'.told = sim.told) : TopOk sim' l :=
  ok.fewer ek es et (fun _ _ _ a => (over_runs (er ▸ a) (by simp)).2) fun _ _ L a => ⟨L, (over_runs (er ▸ a) (by simp)).2, rfl, rfl⟩
end ExactSeeds.SlotBatch.Joined.Proof.Miss
