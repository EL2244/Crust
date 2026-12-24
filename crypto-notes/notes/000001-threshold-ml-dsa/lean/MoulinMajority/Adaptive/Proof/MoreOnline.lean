import MoulinMajority.Adaptive.Static.Proof.Simulation.Moves
import MoulinMajority.Adaptive.Proof.MoreTwin
/-! # The steps after the commit point, on both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {r : Response G} {e : Entry G} {c : ℕ} {a : OnlineRun G} {pool : ReadyBatch} {ts : List ℕ} {msg : Bytes} {d : ℕ → Party G → OutputShares}

/-! ## Entries -/
theorem enter_at (e : Entry G) (s : State G) (n : Notes G) : @State.enter (Bad.of F) G _ _ (Sim.hooksAt D) e s n =
    State.settle (Sim.hooksAt D) s.runs.length e.flow (s.add (e.run s 0)) n := by
  letI := Bad.of F
  rw [enter_eq]
  obtain ⟨i, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> rfl
theorem Entering.safe (fit : G.Fit) (h : Mid g P j ω w s n l) (he : Entering P j ω w n e) :
    Safe g e.transcript.task (Told w e.runNo) e.flow e.transcript.past (levels l e.transcript.task e.runNo) := by
  obtain ⟨I, hI, et, -⟩ := he.home
  have ok : e.transcript.task.Ok := letI := Bad.of (∅ : Finset (Party G)); et ▸ (h.tasks I (List.mem_of_getElem? hI)).after fit
  have told := he.told
  obtain ⟨i, ⟨t, past⟩, no, of, rv, out⟩ := e
  cases t
  exacts [safe_make .., safe_batch _ _ told, safe_hand ok _]
theorem Entering.mid (h : Mid g P j ω w s n l) (he : Entering P j ω w n e) : Mid g P j ω w (s.add (e.run s 0)) n l := by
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
theorem enter_mid (fit : G.Fit) (h : Mid g P j ω w s n l) (he : Entering P j ω w n e)
    (go : Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt (insert j P)) e s n) l τ ((r, s₁), n₁) l₁) :
    Mid g P j ω w s₁ n₁ l₁ ∧ Later g w n l n₁ l₁ :=
  letI := Bad.of F
  settle_mid fit _ (he.mid h) (add_get ..) le_rfl (he.safe fit h) (enter_at (F := F) e s n ▸ go)
theorem fill_veiled {t : Task G} {no : ℕ} {v : OutputShares} (ok : t.Ok) (h : Veiled g t (levels l t no) v) (i : Party G) (x : Vals) (o : OutputShares) :
    fill t i x (o + v) = fill t i x o + v := by
  obtain ⟨δ, u, hid, hu, rfl⟩ := h
  cases t with
  | keygen => rfl
  | batch =>
    funext y
    by_cases e : y = .key
    · subst e; simp [fill, masked, hid.other .key (by simp) (by simp)]
    · simp [fill, update_of_ne e]
  | reshare S key ρ =>
    rw [hu ok.2.2.2.2.2.ne_empty, masked_zero, Hidden.eq_zero hid, add_zero, add_zero, add_zero]
theorem share_lifted (t : Task G) (i : Party G) : (lifted d s).share t i = s.share t i := by cases t <;> rfl
/-- An entry on the right side makes the same calls and gives the same reply. -/
theorem enter_twin {o : OutputShares} (fit : G.Fit) (h : Mid g P j ω w s n l) (he : Entering P j ω w n e)
    (go : Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt (insert j P)) e s n) l τ ((r, s₁), n₁) l₁) (ends : Ends g tot w n₁ l₁)
    (moved : n'.moved = n.moved) (near : s = lifted (gap P j ω' tot w n) s') (out : e.out = o + gap P j ω' tot w n e.runNo e.party) :
    ∃ s₁', Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt P) { e with out := o } s' n') l τ ((r, s₁'), { n' with moved := n₁.moved }) l₁ ∧
      s₁ = lifted (gap P j ω' tot w n₁) s₁' := by
  letI := Bad.of F
  have now := ends.back (enter_mid fit h he go).2
  obtain ⟨I, hI, et, -⟩ := he.home
  have ok : e.transcript.task.Ok := letI := Bad.of (∅ : Finset (Party G)); et ▸ (h.tasks I (List.mem_of_getElem? hI)).after fit
  have veil := et ▸ veiled_gap (P := P) (j := j) (ω' := ω') now hI e.party
  have mid := he.mid h
  have safe := he.safe fit h
  have add : s.add (e.run s 0) = lifted (gap P j ω' tot w n) (s'.add (Entry.run { e with out := o } s' 0)) := by
    subst near
    simp only [State.add, lifted, List.map_append, List.map_cons, List.map_nil, Entry.run, out, fill_veiled ok veil, Pi.single_zero, add_zero]
    rw [← share_lifted (d := gap P j ω' tot w n)]; rfl
  have len : s.runs.length = s'.runs.length := by rw [near, lifted_runs, List.length_map]
  rw [enter_at, add, len] at go
  rw [add] at mid
  rw [enter_at]
  exact settle_twin fit _ moved ends mid (add_get ..) le_rfl safe go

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

/-! ## The later moves -/
theorem Mid.took {r : Broadcast G} (h : Mid g P j ω w s n l) (ha : s.runs[c]? = some a) : Mid g P j ω w (s.put c (a.took r)) n l := by
  have live := h.live a (List.mem_of_getElem? ha)
  refine ⟨h.tasks, h.fed, h.signer, forall_set h.live ?_ c⟩
  exact ⟨live.home, fun _ hk => (nomatch hk), live.ready⟩
theorem Lively.next {r : Broadcast G} {p : Private G} {q : PostCommit G (Option ReadyBatch)} {tags : List (Tag G)} (h : Lively g ω D w n l a)
    (hq : @Run.take (Bad.of F) G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr q)) :
    ∃ lev ≤ levels l a.transcript.task a.own.1, Safe g a.transcript.task (Told w a.own.1) q (r :: a.transcript.past) lev := by
  letI := Bad.of F
  obtain ⟨k, f, b, hk, -, -, rfl⟩ := take_inr.1 hq
  obtain ⟨lev, le, safe⟩ := h.wait k hk
  exact ⟨lev, le, safe _ _⟩
theorem Mid.begun (h : Mid g P j ω w s n l) (ha : s.runs[c]? = some a) (hp : a.result = some (some pool)) :
    Mid g P j ω w (begun s c a pool ts msg) n l := by
  have live := h.live a (List.mem_of_getElem? ha)
  refine ⟨h.tasks, h.fed, h.signer, fun b hb => (List.mem_append.1 hb).elim (forall_set h.live ?_ c b) fun m => ?_⟩
  · refine ⟨live.home, live.wait, fun pool' e => ?_⟩
    cases e
    refine ⟨(live.ready pool hp).1, fun τ ne => (live.ready pool hp).2 τ fun e => ne ?_⟩
    simp only [e, ite_self]
  · rw [List.mem_singleton.1 m]
    exact ⟨live.home, fun _ hk => (nomatch hk), fun _ hk => (nomatch hk)⟩
theorem online_mid {x : OnlineMove G} {r : x.Reply} (fit : G.Fit) (h : Mid g P j ω z.w z.s n l)
    (go : Goes (box G g) (moveAt ω (insert j P) (.online x) z n) l τ ((r, z₁), n₁) l₁) :
    z₁.w = z.w ∧ Mid g P j ω z.w z₁.s n₁ l₁ ∧ Later g z.w n l n₁ l₁ := by
  have still {r' : x.Reply} (go : Goes (box G g) (pure ((r', z), n)) l τ ((r, z₁), n₁) l₁) :
      z₁.w = z.w ∧ Mid g P j ω z.w z₁.s n₁ l₁ ∧ Later g z.w n l n₁ l₁ := by
    obtain ⟨-, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨rfl, h, .refl⟩
  letI := Bad.of z.fallen
  cases x with
  | ora x =>
    rw [moveAt_ora, goes_map] at go
    obtain ⟨y, go, e⟩ := go
    cases e
    obtain ⟨rfl, -⟩ := go.via
    exact ⟨rfl, h, .refl⟩
  | look => exact still (moveAt_look z n ▸ go)
  | next c r' p =>
    rw [moveAt_next, goes_map, answer_next] at go
    obtain ⟨⟨⟨y, s₂⟩, n₂⟩, go, e⟩ := go
    cases e
    refine ⟨rfl, ?_⟩
    rcases ha : z.s.runs[c]? with _ | a <;> simp only [ha] at go
    · obtain ⟨-, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨h, .refl⟩
    rcases hq : a.take z.s.tags (fun _ => False) r' p with _ | y | q <;> simp only [hq] at go
    · obtain ⟨-, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨h, .refl⟩
    · obtain ⟨-, e, rfl⟩ := goes_pure.1 go
      cases e
      exact ⟨h.took ha, .refl⟩
    · obtain ⟨lev, le, safe⟩ := (h.live a (List.mem_of_getElem? ha)).next hq
      exact settle_mid (a := a.took r') fit q (h.took ha) (put_get ha _) le safe go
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
      exact ⟨rfl, settle_mid (a := a.wave ts msg) fit _ (h.begun ha hp) begun_get le_rfl
        (safe_sign ((h.live a (List.mem_of_getElem? ha)).ready pool hp) ok.2.2) go⟩
    · exact still go

theorem Near.step {s₁' : State G} {op : List (Party G × Task G × ℕ)} (near : Near P j ω' tot z n z' n') (e : s₁ = lifted (gap P j ω' tot z.w n₁) s₁') :
    Near P j ω' tot { z with s := s₁, opened := z.opened ++ op } n₁ { z' with s := s₁', opened := z'.opened ++ op } { n' with moved := n₁.moved } :=
  ⟨near.falls, by rw [near.opened], near.w, by rw [near.notes], e⟩
theorem Near.step' {s₁' : State G} (near : Near P j ω' tot z n z' n') (e : s₁ = lifted (gap P j ω' tot z.w n₁) s₁') :
    Near P j ω' tot { z with s := s₁ } n₁ { z' with s := s₁' } { n' with moved := n₁.moved } :=
  ⟨near.falls, near.opened, near.w, by rw [near.notes], e⟩
theorem lifted_put (b : OnlineRun G) : (lifted d s).put c (liftRun d b) = lifted d (s.put c b) := by
  simp only [State.put, lifted, List.map_set]; rfl
theorem lifted_begun : begun (lifted d s) c (liftRun d a) pool ts msg = lifted d (begun s c a pool ts msg) := by
  simp only [begun, lifted, List.map_append, List.map_set]; rfl
theorem online_twin {x : OnlineMove G} {r : x.Reply} (fit : G.Fit) (h : Mid g P j ω z.w z.s n l)
    (go : Goes (box G g) (moveAt ω (insert j P) (.online x) z n) l τ ((r, z₁), n₁) l₁) (ends : Ends g tot z.w n₁ l₁)
    (near : Near P j ω' tot z n z' n') :
    ∃ z₁' n₁', Goes (box G g) (moveAt ω' P (.online x) z' n') l τ ((r, z₁'), n₁') l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' := by
  have still {r' : x.Reply} (go : Goes (box G g) (pure ((r', z), n)) l τ ((r, z₁), n₁) l₁) :
      ∃ z₁' n₁', Goes (box G g) (pure ((r', z'), n')) l τ ((r, z₁'), n₁') l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' := by
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨_, _, goes_pure.2 ⟨rfl, rfl, rfl⟩, near⟩
  have moved : n'.moved = n.moved := by rw [near.notes]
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
      have := near.step' put
      rwa [← moved] at this
    · obtain ⟨lev, le, safe⟩ := (h.live _ (List.mem_of_getElem? hl)).next (tk.trans hq)
      have mid := h.took (r := r') hl
      rw [put] at go mid
      obtain ⟨s₁', go', e⟩ := settle_twin (a := a.took r') fit q moved ends mid (put_get ha _) le safe go
      exact ⟨_, _, go'.map _, near.step' e⟩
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
      have safe := safe_sign (i := a.party) (msg := msg) (past := a.transcript.past) (lev := levels l a.transcript.task a.own.1)
        ((h.live _ (List.mem_of_getElem? hl)).ready pool hp) ok.2.2
      have beg : begun z.s c (liftRun (gap P j ω' tot z.w n) a) pool ts msg = lifted (gap P j ω' tot z.w n) (begun z'.s c a pool ts msg) := by
        rw [← lifted_begun, ← hs]
      rw [beg] at go mid
      rw [len] at go
      obtain ⟨s₁', go', e⟩ := settle_twin (a := a.wave ts msg) fit _ moved ends mid begun_get le_rfl safe go
      exact ⟨_, _, go'.map _, near.step e⟩
    · exact still go
end MoulinMajority.Adaptive.More
