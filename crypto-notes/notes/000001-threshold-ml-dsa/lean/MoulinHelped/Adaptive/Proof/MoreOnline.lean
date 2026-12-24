import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
import MoulinHelped.Adaptive.Proof.MoreTwin
import MoulinHelped.Adaptive.Proof.MoreNeat
/-! # The steps after the commit point, on both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {r : Response G} {e : Entry G} {c : ℕ} {a : OnlineRun G} {pool : ReadyBatch} {ts : List ℕ} {msg : Bytes} {d : ℕ → Party G → OutputShares}

/-! ## Entries -/
theorem enter_at (e : Entry G) (s : State G) (n : Notes G) : @State.enter (Bad.of F) G _ _ (Sim.hooksAt D) e s n =
    State.settle (Sim.hooksAt D) s.runs.length e.flow (s.add (e.run s 0)) n := by
  letI := Bad.of F
  rw [enter_eq]
  obtain ⟨i, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> rfl
theorem flow_open {pool : ReadyBatch} (e : Entry G) : ¬ Closes pool e.flow := by
  obtain ⟨i, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> exact id
theorem Entering.safe {Nm : ℕ → Prop} (fit : G.Fit) (h : Mid g P j Sx ω w s n l) (he : Entering P j ω w n e) :
    Safe g e.transcript.task (Told w e.runNo) Nm e.flow e.transcript.past (lows Sx l e.transcript.task e.runNo) := by
  obtain ⟨I, hI, et, -⟩ := he.home
  have ok : e.transcript.task.Ok := letI := Bad.of (∅ : Finset (Party G)); et ▸ (h.tasks I (List.mem_of_getElem? hI)).after fit
  have told := he.told
  obtain ⟨i, ⟨t, past⟩, no, of, rv, out⟩ := e
  cases t
  exacts [safe_make .., safe_batch _ _ told, safe_hand ok _]
theorem Entering.mid (h : Mid g P j Sx ω w s n l) (he : Entering P j ω w n e) : Mid g P j Sx ω w (s.add (e.run s 0)) n l := by
  refine ⟨h.tasks, h.fed, h.signer, fun b hb => (List.mem_append.1 hb).elim (h.live b) fun m => ?_⟩
  rw [List.mem_singleton.1 m]
  obtain ⟨I, hI, et, mem, wide⟩ := he.home
  refine ⟨⟨I, hI, et, mem, fun k y hy => (Eq.trans ?_ (wide k y hy))⟩, fun _ hk => (nomatch hk), fun _ hk => (nomatch hk)⟩
  obtain ⟨ρ, eρ⟩ : ∃ ρ, e.transcript.task = .keygen ρ := by
    rw [et]
    generalize I.1.1 = t at k
    cases t <;> first | exact ⟨_, rfl⟩ | cases k
  simp only [Entry.run, eρ, fill, Pi.single_zero, add_zero]
/-- An entry keeps the invariant. -/
theorem enter_mid (fit : G.Fit) (h : Mid g P j Sx ω w s n l) (he : Entering P j ω w n e)
    (go : Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt (insert j P)) e s n) l τ ((r, s₁), n₁) l₁) :
    Mid g P j Sx ω w s₁ n₁ l₁ ∧ Later g Sx w n l n₁ l₁ :=
  letI := Bad.of F
  settle_mid fit _ (he.mid h) (add_get ..) le_rfl (he.safe fit h).soft (enter_at (F := F) e s n ▸ go)
theorem enter_shoved {m : ℕ} (fit : G.Fit) (h : Mid g P j Sx ω w s n l) (he : Entering P j ω w n e)
    (go : Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt (insert j P)) e s n) l τ ((r, s₁), n₁) l₁) :
    Shoved (insert j P) w s n s₁ n₁ ∧ ∀ e ∈ τ, Fits Sx m e.1 :=
  letI := Bad.of F
  settle_shoved (he.mid h) (add_get ..) (he.safe fit h).soft (enter_at (F := F) e s n ▸ go) (List.map_append ..)
    fun _ q => absurd q (flow_open e)
/-- An entry keeps the MAC keys, and brings its own. -/
theorem enter_macs (fit : G.Fit) (h : Mid g P j Sx ω w s n l) (he : Entering P j ω w n e)
    (go : Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt (insert j P)) e s n) l τ ((r, s₁), n₁) l₁) (m : Macs P j tot w s)
    (new : e.party ∉ P → ∀ I ∈ w.committed[e.runNo]?, Patched j I.1.1 → e.out .macKeys = tot.mac e.runNo e.party) : Macs P j tot w s₁ := by
  letI := Bad.of F
  refine settle_macs fit (he.mid h) (add_get ..) le_rfl (he.safe fit h).soft (enter_at (F := F) e s n ▸ go) fun b hb out I hI pj => ?_
  rcases List.mem_append.1 hb with q | q
  · exact m b q out I hI pj
  obtain rfl := List.mem_singleton.1 q
  refine Eq.trans ?_ (new out I hI pj)
  obtain ⟨J, hJ, et, -⟩ := he.home
  cases hI.symm.trans hJ
  have old : e.transcript.task.receivers = ∅ := by rw [et, Task.after_new]; exact pj.2
  have ok : e.transcript.task.Ok := letI := Bad.of (∅ : Finset (Party G)); et ▸ (h.tasks I (List.mem_of_getElem? hI)).after fit
  simp only [Entry.run]
  generalize e.transcript.task = t at old ok
  cases t with
  | keygen => simp [fill]
  | batch => simp [fill]
  | reshare => exact absurd old ok.2.2.2.2.2.ne_empty
theorem fill_veiled {t : Task G} {no : ℕ} {v : OutputShares} (ok : t.Ok) (h : Veiled g t (lows Sx l t no) v) (i : Party G) (x : Vals) (o : OutputShares) :
    fill t i x (o + v) = fill t i x o + v := by
  cases t with
  | keygen => rfl
  | batch =>
    have key := h.plain 0 (x := .key) nofun nofun nofun nofun
    rw [zero_add] at key
    funext y
    by_cases e : y = .key
    · subst e; simp [fill, key]
    · simp [fill, update_of_ne e]
  | reshare S key ρ => rw [Veiled.zero h ok.2.2.2.2.2.ne_empty, add_zero, add_zero]
theorem share_lifted (t : Task G) (i : Party G) : (lifted d s).share t i = s.share t i := by cases t <;> rfl
/-- An entry on the right side makes the same calls and gives the same reply. -/
theorem enter_twin {o : OutputShares} (fit : G.Fit) (h : Mid g P j Sx ω w s n l) (he : Entering P j ω w n e)
    (go : Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt (insert j P)) e s n) l τ ((r, s₁), n₁) l₁) (ends : Ends g Sx tot w n₁ l₁)
    (moved : n'.moved = n.moved) (near : s = lifted (gap P j ω' tot w n) s') (out : e.out = o + gap P j ω' tot w n e.runNo e.party) :
    ∃ s₁', Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt P) { e with out := o } s' n') l τ ((r, s₁'), { n' with moved := n₁.moved }) l₁ ∧
      s₁ = lifted (gap P j ω' tot w n₁) s₁' := by
  letI := Bad.of F
  have now := ends.back (enter_mid fit h he go).2
  obtain ⟨I, hI, et, -⟩ := he.home
  have ok : e.transcript.task.Ok := letI := Bad.of (∅ : Finset (Party G)); et ▸ (h.tasks I (List.mem_of_getElem? hI)).after fit
  have veil := et ▸ veiled_gap (P := P) (j := j) (ω' := ω') now hI e.party
  have mid := he.mid h
  have safe := he.safe (Nm := fun τ => Told w e.runNo τ ∧ Sx e.runNo τ) fit h
  have add : s.add (e.run s 0) = lifted (gap P j ω' tot w n) (s'.add (Entry.run { e with out := o } s' 0)) := by
    subst near
    simp only [State.add, lifted, List.map_append, List.map_cons, List.map_nil, Entry.run, out, fill_veiled ok veil, Pi.single_zero, add_zero]
    rw [← share_lifted (d := gap P j ω' tot w n)]; rfl
  have len : s.runs.length = s'.runs.length := by rw [near, lifted_runs, List.length_map]
  rw [enter_at, add, len] at go
  rw [add] at mid
  rw [enter_at]
  exact settle_twin fit _ moved ends mid (add_get ..) le_rfl safe.soft (fun _ q => absurd q (flow_open e)) go

/-! ## The form of the later moves -/
/-- The state in which a signing session begins. -/
def begun (s : State G) (c : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) : State G :=
  { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] }
theorem begun_get : (begun s c a pool ts msg).runs[s.runs.length]? = some (a.wave ts msg) := by
  have : (s.runs.set c (a.left pool ts)).length = s.runs.length := List.length_set
  exact this ▸ List.getElem?_concat_length ..
theorem moveAt_sign (z : Stand G) (n : Notes G) : moveAt ω D (.online (.sign c ts msg)) z n = match z.s.runs[c]? with
    | none => pure ((.quiet, z), n)
    | some a => match a.result with
      | some (some pool) => if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none then
          (fun y => ((y.1.1, { z with s := y.1.2, opened := z.opened ++ [(a.party, a.transcript.task, ts.length)] }), y.2)) <$>
            State.settle (Sim.hooksAt D) z.s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (begun z.s c a pool ts msg) n
        else pure ((.quiet, z), n)
      | _ => pure ((.quiet, z), n) := by
  have none : StateT.run ((fun r : (Response G × List (Party G × Task G × ℕ)) × State G => (r.1.1, { z with s := r.2, opened := z.opened ++ r.1.2 })) <$>
      (pure ((.quiet, []), z.s) : Sims G _)) n = pure ((Response.quiet, z), n) := by simp
  simp only [moveAt, Stand.move, State.open]
  cases z.s.runs[c]? with
  | none => exact none
  | some a =>
    dsimp only
    rcases a.result with _ | _ | pool
    · exact none
    · exact none
    · dsimp only
      split_ifs
      · simp only [Functor.map_map, StateT.run_map]; rfl
      · exact none
theorem moveAt_next {r : Broadcast G} {p : Private G} (z : Stand G) (n : Notes G) : moveAt ω D (.online (.next c r p)) z n =
    (fun y => ((y.1.1, { z with s := y.1.2 }), y.2)) <$> @State.answer (Bad.of z.fallen) G _ _ (Sim.hooksAt D) (.next c r p) z.s n := by
  simp only [moveAt, Stand.move, host, answer_after, Functor.map_map, StateT.run_map]; rfl
theorem moveAt_ora {x : Ora} (z : Stand G) (n : Notes G) : moveAt ω D (.online (.ora x)) z n = (fun y => ((y, z), n)) <$> viaIdeal (call x) := by
  simp only [moveAt, Stand.move, host, answer_after, Functor.map_map, StateT.run_map]; rfl
theorem moveAt_look (z : Stand G) (n : Notes G) : moveAt ω D (.online .look) z n =
    pure (((z.s.tags, z.s.runs.map (·.log.head?.elim .other (·.1.step)), z.s.stored.map fun y => (y.1, y.2.1)), z), n) := rfl
/-- Hooks that run oracle code and do nothing else. -/
def bareHooks : Hooks G X := ⟨id, fun _ => pure 0, fun _ _ => pure, fun _ _ _ s => pure (0, s)⟩
/-- The step that a run of four rounds would send. -/
def peekAt (s : State G) (c : ℕ) (r : Broadcast G) : X Step := match s.runs[c]?, s.fast.waits.lookup c with
  | some a, some k => State.peek bareHooks a s (k r 0)
  | _, _ => pure .other
theorem peek_via (a : OnlineRun G) (s : State G) (n : Notes G) (p : PostCommit G Unit) :
    State.peek (Sim.hooksAt D) a s p n = (·, n) <$> viaIdeal (State.peek bareHooks a s p) := by
  induction p with
  | ask z k ih =>
    show (((·, n) <$> viaIdeal (s.serve a z)) >>= _ : OverIdeal _) = _ <$> viaIdeal (s.serve a z >>= _)
    rw [bind_map_left, viaIdeal, viaIdeal, Common.via_bind, _root_.map_bind]
    exact bind_congr fun y => ih _
  | _ => rfl
theorem moveAt_peek {r : Broadcast G} (z : Stand G) (n : Notes G) : moveAt ω D (.online (.peek c r)) z n = (fun y => ((y, z), n)) <$> viaIdeal (peekAt z.s c r) := by
  let _ := Bad.of z.fallen
  have : moveAt ω D (.online (.peek c r)) z n = (fun y => ((y.1.1, { z with s := y.1.2 }), y.2)) <$> State.answer (Sim.hooksAt D) (.peek c r) z.s n := by
    simp only [moveAt, Stand.move, host, answer_after, Functor.map_map, StateT.run_map]; rfl
  rw [this, answer_peek, peekAt]
  cases z.s.runs[c]? <;> cases z.s.fast.waits.lookup c <;> try rfl
  rename_i a k
  show _ <$> ((fun y => ((y.1, z.s), y.2)) <$> State.peek (Sim.hooksAt D) a z.s (k r 0) n) = _
  rw [peek_via, Functor.map_map, Functor.map_map]
theorem peekAt_lifted {r : Broadcast G} : peekAt (lifted d s) c r = peekAt s c r := by
  let _ := Bad.of (∅ : Finset (Party G))
  simp only [peekAt, lifted_runs, List.getElem?_map]
  rw [show (lifted d s).fast = s.fast from rfl]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> try rfl
  exact peek_same (fun _ => pure 0) (fun _ => pure 0) (fun _ _ _ s => pure (0, s)) (fun _ _ _ s => pure (0, s)) ..

/-! ## The later moves -/
theorem Mid.took {r : Broadcast G} (h : Mid g P j Sx ω w s n l) (ha : s.runs[c]? = some a) : Mid g P j Sx ω w (s.put c (a.took r)) n l := by
  have live := h.live a (List.mem_of_getElem? ha)
  refine ⟨h.tasks, h.fed, h.signer, forall_set h.live ?_ c⟩
  exact ⟨live.home, fun _ hk => (nomatch hk), live.ready⟩
theorem Lively.next {r : Broadcast G} {p : Private G} {q : PostCommit G (Option ReadyBatch)} {tags : List (Tag G)} (h : Lively g Sx ω D w n l a)
    (hq : @Run.take (Bad.of F) G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr q))
    (six : First w a → ∀ k ∈ (a.transcript.past.headD {}).request.1, Sx a.own.1 k) :
    ∃ lev ≤ lows Sx l a.transcript.task a.own.1, Clear g Sx w (a.took r) q lev := by
  letI := Bad.of F
  obtain ⟨k, f, b, hk, -, -, rfl⟩ := take_inr.1 hq
  obtain ⟨lev, le, v, hv, safe⟩ := h.wait k hk
  exact ⟨lev, le, (safe (hv.elim id fun x => x.2 (six x.1)) _ _).soft⟩
theorem wave_clear {lev : ℕ → ℕ} (neat : Neat g z) (h : Lively g Sx ω D z.w n l a) (ha : a ∈ z.s.runs) (hp : a.result = some (some pool))
    (ok : ∀ τ ∈ ts, pool.image τ ≠ none) : Clear g Sx z.w (a.wave ts msg) ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) lev :=
  safe_sign (h.ready pool hp) (wave_first neat ha hp ts msg) fun all τ hτ => ⟨(h.ready pool hp).2 τ (ok τ hτ), all τ hτ⟩
theorem owns_put {b : OnlineRun G} (ha : s.runs[c]? = some a) (e : (b.party, b.own) = (a.party, a.own)) : owns (s.put c b) = owns s := by
  rw [owns, State.put, List.map_set, e, owns]
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  exact List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_set, List.getElem_map]; split_ifs with q; exacts [by subst q; rfl, rfl]
theorem Mid.begun (h : Mid g P j Sx ω w s n l) (ha : s.runs[c]? = some a) (hp : a.result = some (some pool)) :
    Mid g P j Sx ω w (begun s c a pool ts msg) n l := by
  have live := h.live a (List.mem_of_getElem? ha)
  refine ⟨h.tasks, h.fed, h.signer, fun b hb => (List.mem_append.1 hb).elim (forall_set h.live ?_ c b) fun m => ?_⟩
  · refine ⟨live.home, live.wait, fun pool' e => ?_⟩
    cases e
    refine ⟨(live.ready pool hp).1, fun τ ne => (live.ready pool hp).2 τ fun e => ne ?_⟩
    simp only [e, ite_self]
  · rw [List.mem_singleton.1 m]
    exact ⟨live.home, fun _ hk => (nomatch hk), fun _ hk => (nomatch hk)⟩
/-- A run whose batch becomes ready is the one run of its party in the session. -/
theorem closes_lone {r : Broadcast G} {p : Private G} {q : PostCommit G (Option ReadyBatch)} {tags : List (Tag G)} (neat : Neat g z) (ha : z.s.runs[c]? = some a)
    (hq : @Run.take (Bad.of F) G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr q)) (cl : Closes pool q) :
    (∃ C ∈ (crowds z.w)[a.own.1]?, C.t = a.transcript.task ∧ C.t matches .batch .. ∧ a.party ∈ C.t.parties) ∧
      ∀ b ∈ z.s.runs, b.party = a.party → b.own.1 = a.own.1 → ¬ Signs z.w b := by
  letI := Bad.of F
  obtain ⟨k, f, m, hk, -, -, rfl⟩ := take_inr.1 hq
  obtain ⟨C, hC, seat⟩ := neat.runs a (List.mem_of_getElem? ha)
  have early : ¬ (¬ C.t matches .batch .. ∨ 3 ≤ C.at a.transcript) := fun e => by
    obtain ⟨q, e⟩ := (seat.plain e).2 k hk r _
    exact not_closes q (e ▸ cl)
  obtain ⟨batch, low⟩ := not_or.1 early
  have none : ¬ Signs z.w a := fun ⟨C', hC', w⟩ => by cases hC.symm.trans hC'; exact low w.2
  refine ⟨⟨C, hC, seat.under.1.t.symm, not_not.1 batch, ?_⟩, fun b hb e e' => ?_⟩
  · have := seat.under.2.1
    generalize C.t = t at batch this
    rcases t with _ | _ | _
    · exact absurd (by simp) batch
    · simpa [Task.receivers] using this
    · exact absurd (by simp) batch
  · obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
    obtain rfl := neat.lone ha (by rw [hk]; rfl) none hc' e e'
    cases ha.symm.trans hc'
    exact none
theorem online_mid {x : OnlineMove G} {r : x.Reply} {m : ℕ} (old : ¬ Four (.online x)) (fit : G.Fit) (h : Mid g P j Sx ω z.w z.s n l) (neat : Neat g z)
    (sub : z.fallen ⊆ P) (six : ∀ no k, Six P z no k → Sx no k)
    (go : Goes (box G g) (moveAt ω (insert j P) (.online x) z n) l τ ((r, z₁), n₁) l₁) :
    z₁.w = z.w ∧ (Mid g P j Sx ω z.w z₁.s n₁ l₁ ∧ Later g Sx z.w n l n₁ l₁) ∧ Shoved (insert j P) z.w z.s n z₁.s n₁ ∧ ∀ e ∈ τ, Fits Sx m e.1 := by
  have same : Shoved (insert j P) z.w z.s n z.s n := shoved_still (fun _ _ _ => rfl) List.prefix_rfl
  have nil : ∀ e ∈ ([] : Calls), Fits Sx m e.1 := fun _ h => nomatch h
  have still {r' : x.Reply} (go : Goes (box G g) (pure ((r', z), n)) l τ ((r, z₁), n₁) l₁) :
      z₁.w = z.w ∧ (Mid g P j Sx ω z.w z₁.s n₁ l₁ ∧ Later g Sx z.w n l n₁ l₁) ∧ Shoved (insert j P) z.w z.s n z₁.s n₁ ∧ ∀ e ∈ τ, Fits Sx m e.1 := by
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨rfl, ⟨h, .refl⟩, same, nil⟩
  letI := Bad.of z.fallen
  cases x with
  | ora x =>
    rw [moveAt_ora, goes_map] at go
    obtain ⟨y, go, e⟩ := go
    cases e
    obtain ⟨rfl, -⟩ := go.via
    exact ⟨rfl, ⟨h, .refl⟩, same, go.asks (asks_via _)⟩
  | peek c r' =>
    rw [moveAt_peek, goes_map] at go
    obtain ⟨y, go, e⟩ := go
    cases e
    obtain ⟨rfl, -⟩ := go.via
    exact ⟨rfl, ⟨h, .refl⟩, same, go.asks (asks_via _)⟩
  | fastSign => exact absurd trivial old
  | fastNext => exact absurd trivial old
  | look => exact still (moveAt_look z n ▸ go)
  | next c r' p =>
    rw [moveAt_next, goes_map, answer_next] at go
    obtain ⟨⟨⟨y, s₂⟩, n₂⟩, go, e⟩ := go
    cases e
    refine ⟨rfl, ?_⟩
    rcases ha : z.s.runs[c]? with _ | a <;> simp only [ha] at go
    · obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨⟨h, .refl⟩, same, nil⟩
    rcases hq : a.take z.s.tags (fun _ => False) r' p with _ | y | q <;> simp only [hq] at go
    · obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨⟨h, .refl⟩, same, nil⟩
    · obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨⟨h.took ha, .refl⟩, shoved_still (fun _ _ _ => shares_congr (owns_put (b := a.took r') ha rfl) _ _) List.prefix_rfl, nil⟩
    · obtain ⟨lev, le, safe⟩ := (h.live a (List.mem_of_getElem? ha)).next hq fun f k hk => six _ _ (first_six neat sub ha f hq k hk)
      exact ⟨settle_mid (a := a.took r') fit q (h.took ha) (put_get ha _) le safe go,
        settle_shoved (a := a.took r') (L := []) (h.took ha) (put_get ha _) safe go (by rw [List.append_nil]; exact owns_put ha rfl)
          fun _ cl => (closes_lone neat ha hq cl).2⟩
  | sign c ts msg =>
    rw [moveAt_sign] at go
    rcases ha : z.s.runs[c]? with _ | a <;> simp only [ha] at go
    · exact still go
    rcases hp : a.result with _ | _ | pool <;> simp only [hp] at go
    · exact still go
    · exact still go
    split_ifs at go with ok
    · rw [goes_map] at go
      obtain ⟨⟨⟨y, s₂⟩, n₂⟩, go, e⟩ := go
      cases e
      have mem := List.mem_of_getElem? ha
      have safe := wave_clear (msg := msg) (lev := lows Sx l a.transcript.task a.own.1) neat (h.live a mem) mem hp ok.2.2
      exact ⟨rfl, settle_mid (a := a.wave ts msg) fit _ (h.begun ha hp) begun_get le_rfl safe go,
        settle_shoved (a := a.wave ts msg) (h.begun ha hp) begun_get safe go
          ((List.map_append ..).trans (congrArg (· ++ _) (owns_put (b := a.left pool ts) ha rfl))) fun _ cl => absurd cl (not_closes _)⟩
    · exact still go

theorem Near.step {s₁' : State G} {op : List (Party G × Task G × ℕ)} (near : Near P j ω' tot z n z' n') (e : s₁ = lifted (gap P j ω' tot z.w n₁) s₁')
    (m : Macs P j tot z.w s₁) :
    Near P j ω' tot { z with s := s₁, opened := z.opened ++ op } n₁ { z' with s := s₁', opened := z'.opened ++ op } { n' with moved := n₁.moved } :=
  ⟨near.falls, by rw [near.opened], near.w, near.coins, rfl, e, m⟩
theorem Near.step' {s₁' : State G} (near : Near P j ω' tot z n z' n') (e : s₁ = lifted (gap P j ω' tot z.w n₁) s₁') (m : Macs P j tot z.w s₁) :
    Near P j ω' tot { z with s := s₁ } n₁ { z' with s := s₁' } { n' with moved := n₁.moved } :=
  ⟨near.falls, near.opened, near.w, near.coins, rfl, e, m⟩
theorem lifted_put (b : OnlineRun G) : (lifted d s).put c (liftRun d b) = lifted d (s.put c b) := by
  simp only [State.put, lifted, List.map_set]; rfl
theorem lifted_begun : begun (lifted d s) c (liftRun d a) pool ts msg = lifted d (begun s c a pool ts msg) := by
  simp only [begun, lifted, List.map_append, List.map_set]; rfl
theorem Macs.took {r : Broadcast G} (m : Macs P j tot w s) (ha : s.runs[c]? = some a) : Macs P j tot w (s.put c (a.took r)) :=
  m.owns (owns_put (b := a.took r) ha rfl ▸ List.Subset.refl _)
theorem Macs.begun (m : Macs P j tot w s) (ha : s.runs[c]? = some a) : Macs P j tot w (begun s c a pool ts msg) := m.of fun b hb => by
  rcases List.mem_append.1 hb with q | q
  · rcases List.mem_or_eq_of_mem_set q with q | rfl
    exacts [⟨b, q, rfl, rfl, rfl⟩, ⟨a, List.mem_of_getElem? ha, rfl, rfl, rfl⟩]
  · rw [List.mem_singleton.1 q]; exact ⟨a, List.mem_of_getElem? ha, rfl, rfl, rfl⟩
/-- The shares of the deposit agree on both sides. a is the left run, and o gives the right points. -/
theorem deposit_twin {o : OutputShares} (fit : G.Fit) (bears : G.Bears (insert j P)) (h : Mid g P j Sx ω z.w z.s n l) (ha : a ∈ z.s.runs)
    (seat : ∃ C ∈ (crowds z.w)[a.own.1]?, C.t = a.transcript.task ∧ C.t matches .batch .. ∧ a.party ∈ C.t.parties)
    (lone : ∀ b ∈ z.s.runs, b.party = a.party → b.own.1 = a.own.1 → ¬ Signs z.w b) (ends : Ends g Sx tot z.w n l) (mac : Macs P j tot z.w z.s)
    (early : Early P z n) (cover : Covers g P j tot z.w n s₁) (own : a.own.2 = o + gap P j ω' tot z.w n a.own.1 a.party)
    (mt : pool.A = mat g a.transcript.task) (has : ∃ b ∈ s₁.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ Loaded b) :
    depositShare a.transcript.task a.party pool (o + gap P j ω' tot z.w n a.own.1 a.party) = depositShare a.transcript.task a.party pool o := by
  let _ := Bad.of P
  obtain ⟨C, hC, ct, batch, mem⟩ := seat
  have live := h.live a ha
  obtain ⟨I, hI, et, -⟩ := live.home
  obtain ⟨y, hy⟩ : ∃ y, n.moved[a.own.1]? = some y := ⟨_, List.getElem?_eq_getElem (h.fed.length ▸ live.lt)⟩
  have ok := h.tasks I (List.mem_of_getElem? hI)
  have holder : a.party ∈ I.1.1.holders := by rwa [ct, et, Task.after_old] at mem
  have tries : I.1.1.attempts ≠ 0 := by
    rw [ct, et] at batch
    generalize I.1.1 = t at batch ok
    rcases t with _ | ⟨S, key, K, k, w, T⟩ | _
    · cases batch
    · have := ok.2.2.2.1; simp only [Task.attempts]; omega
    · cases batch
  have same : (zeroOn P I.1.1.committee a.party - zeroOn (insert j P) I.1.1.committee a.party) • (tot a.own.1 - y.total) =
      (zeroOn P I.1.1.committee a.party - zeroOn (insert j P) I.1.1.committee a.party) • (tot a.own.1 - y.first) := by
    by_cases hp : a.party ∈ P
    · have zero {D : Finset (Party G)} (b : G.Bears D) (m : a.party ∈ D) : zeroOn D I.1.1.committee a.party = 0 :=
        @Z_corrupt (Bad.of D) G (fit.ok b) _ _ (mem_inter.2 ⟨ok.1 (Task.holders_subset _ holder), by rwa [corrupt_of]⟩)
      rw [zero (bears.mono (subset_insert _ _)) hp, zero bears (mem_insert_of_mem hp), sub_zero, zero_smul, zero_smul]
    · rw [early _ y hy fun k ⟨C', hC', all⟩ => ?_]
      cases hC.symm.trans hC'
      obtain ⟨b, hb, e₁, e₂, wave, -⟩ := all _ (mem_sdiff.2 ⟨mem, hp⟩)
      exact lone b hb e₁ e₂ ⟨C, e₂ ▸ hC, wave⟩
  have keys := (veiled_gap (P := P) (j := j) (ω' := ω') ends hI a.party).plain o (x := .macKeys) nofun nofun nofun nofun
  have := cover _ I hI y hy _ holder (fun out => let ⟨b, hb, e₁, e₂, ld⟩ := has; ⟨b, hb, e₁ ▸ out, e₂, ld⟩) pool o (by rw [mt, et, mat_after])
    fun pj out => by rw [← keys, ← own]; exact mac a ha out I hI pj
  have hI' : z.w.committed[a.own.1]? = some I := hI
  rw [et, ← this]
  simp only [gap, hI', hy, Option.bind_some, Option.map_some, Option.getD_some, same, role, tries, false_and, and_false, if_false, zero_add, add_assoc]
theorem online_twin {x : OnlineMove G} {r : x.Reply} (old : ¬ Four (.online x)) (fit : G.Fit) (bears : G.Bears (insert j P)) (h : Mid g P j Sx ω z.w z.s n l) (neat : Neat g z)
    (sub : z.fallen ⊆ P) (six : ∀ no k, Six P z no k → Sx no k)
    (go : Goes (box G g) (moveAt ω (insert j P) (.online x) z n) l τ ((r, z₁), n₁) l₁) (ends : Ends g Sx tot z.w n₁ l₁)
    (near : Near P j ω' tot z n z' n') (early : Early P z n) (cover : Covers g P j tot z.w n z₁.s) :
    ∃ z₁' n₁', Goes (box G g) (moveAt ω' P (.online x) z' n') l τ ((r, z₁'), n₁') l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' := by
  have still {r' : x.Reply} (go : Goes (box G g) (pure ((r', z), n)) l τ ((r, z₁), n₁) l₁) :
      ∃ z₁' n₁', Goes (box G g) (pure ((r', z'), n')) l τ ((r, z₁'), n₁') l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' := by
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨_, _, goes_pure.2 ⟨rfl, rfl, rfl⟩, near⟩
  have moved : n'.moved = n.moved := near.moved
  have fallen : z'.fallen = z.fallen := by rw [Stand.fallen, near.falls]; rfl
  have hs := near.s
  have get (c : ℕ) : z.s.runs[c]? = z'.s.runs[c]?.map (liftRun (gap P j ω' tot z.w n)) := by rw [hs, lifted_runs, List.getElem?_map]
  have len : z.s.runs.length = z'.s.runs.length := by rw [hs, lifted_runs, List.length_map]
  letI := Bad.of z.fallen
  cases x with
  | ora x =>
    rw [moveAt_ora, goes_map] at go
    obtain ⟨y, go, e⟩ := go
    cases e
    exact ⟨_, _, moveAt_ora z' n' ▸ go.map _, near⟩
  | peek c r' =>
    rw [moveAt_peek, goes_map, hs, peekAt_lifted] at go
    obtain ⟨y, go, e⟩ := go
    cases e
    exact ⟨_, _, moveAt_peek z' n' ▸ go.map _, near⟩
  | fastSign => exact absurd trivial old
  | fastNext => exact absurd trivial old
  | look =>
    rw [moveAt_look] at go ⊢
    obtain ⟨z₂, n₂, go', nr⟩ := still go
    refine ⟨z₂, n₂, ?_, nr⟩
    convert go' using 4
    rw [hs]; simp only [lifted, List.map_map, Function.comp_def]
  | next c r' p =>
    rw [moveAt_next, goes_map, answer_next, get] at go
    rw [moveAt_next, fallen, answer_next]
    obtain ⟨⟨⟨y, s₂⟩, n₂⟩, go, e⟩ := go
    cases e
    rcases ha : z'.s.runs[c]? with _ | a <;> simp only [ha, Option.map_none, Option.map_some] at go ⊢
    · obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨_, _, goes_pure.2 ⟨rfl, rfl, rfl⟩, near⟩
    have hl : z.s.runs[c]? = some (liftRun (gap P j ω' tot z.w n) a) := by rw [get, ha]; rfl
    have tk : (liftRun (gap P j ω' tot z.w n) a).take z.s.tags (fun _ => False) r' p = a.take z'.s.tags (fun _ => False) r' p := by rw [hs]; rfl
    have put : z.s.put c ((liftRun (gap P j ω' tot z.w n) a).took r') = lifted (gap P j ω' tot z.w n) (z'.s.put c (a.took r')) := by
      rw [← lifted_put, ← hs]; rfl
    rw [tk] at go
    rcases hq : a.take z'.s.tags (fun _ => False) r' p with _ | y | q <;> simp only [hq] at go ⊢
    · obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨_, _, goes_pure.2 ⟨rfl, rfl, rfl⟩, near⟩
    · obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      refine ⟨_, _, goes_pure.2 ⟨rfl, rfl, rfl⟩, ?_⟩
      have := near.step' put (put ▸ near.mac.took (r := r') hl)
      rwa [← moved] at this
    · obtain ⟨lev, le, safe⟩ := (h.live _ (List.mem_of_getElem? hl)).next (tk.trans hq)
        fun f k hk => six _ _ (first_six neat sub hl f (tk.trans hq) k hk)
      have mid := h.took (r := r') hl
      have now := ends.back (settle_mid (a := (liftRun _ a).took r') fit q mid (put_get hl _) le safe go).2
      have mac := settle_macs (a := (liftRun _ a).took r') fit mid (put_get hl _) le safe go (near.mac.took hl)
      rw [put] at go mid
      obtain ⟨s₁', go', e⟩ := settle_twin (a := a.took r') fit q moved ends mid (put_get ha _) le safe (fun pool cl mt has =>
        let ⟨seat, lone⟩ := closes_lone neat hl (tk.trans hq) cl
        deposit_twin (a := liftRun _ a) fit bears h (List.mem_of_getElem? hl) seat lone now near.mac early cover rfl mt has) go
      exact ⟨_, _, go'.map _, near.step' e mac⟩
  | sign c ts msg =>
    rw [moveAt_sign, get] at go
    rw [moveAt_sign]
    rcases ha : z'.s.runs[c]? with _ | a <;> simp only [ha, Option.map_none, Option.map_some] at go ⊢
    · exact still go
    have hl : z.s.runs[c]? = some (liftRun (gap P j ω' tot z.w n) a) := by rw [get, ha]; rfl
    have res : (liftRun (gap P j ω' tot z.w n) a).result = a.result := rfl
    rw [res] at go
    rcases hp : a.result with _ | _ | pool <;> simp only [hp] at go ⊢
    · exact still go
    · exact still go
    split_ifs at go ⊢ with ok
    · rw [goes_map] at go
      obtain ⟨⟨⟨y, s₂⟩, n₂⟩, go, e⟩ := go
      cases e
      have mid := h.begun (ts := ts) (msg := msg) hl hp
      have safe := wave_clear (msg := msg) (lev := lows Sx l a.transcript.task a.own.1) neat (h.live _ (List.mem_of_getElem? hl))
        (List.mem_of_getElem? hl) hp ok.2.2
      have beg : begun z.s c (liftRun (gap P j ω' tot z.w n) a) pool ts msg = lifted (gap P j ω' tot z.w n) (begun z'.s c a pool ts msg) := by
        rw [← lifted_begun, ← hs]
      have mac := settle_macs (a := (liftRun _ a).wave ts msg) fit mid begun_get le_rfl safe go (near.mac.begun hl)
      rw [beg] at go mid
      rw [len] at go
      obtain ⟨s₁', go', e⟩ := settle_twin (a := a.wave ts msg) fit _ moved ends mid begun_get le_rfl safe (fun _ cl => absurd cl (not_closes _)) go
      exact ⟨_, _, go'.map _, near.step e mac⟩
    · exact still go
end MoulinHelped.Adaptive.More
