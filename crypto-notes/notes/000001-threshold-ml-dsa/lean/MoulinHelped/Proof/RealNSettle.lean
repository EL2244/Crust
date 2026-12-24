import MoulinHelped.Proof.Approvals.CoreLate
import MoulinHelped.Proof.LinkCoreSettle
import MoulinHelped.Proof.RealNFlow
open MoulinMajority MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core MoulinHelped.Linking.Core
open Common.Hop (leaves_bind leaves_map leaves_true)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

structure Waits (tags : List (Tag G)) (a : OnlineRun G) : Prop where
  ok : RunOk a
  more : ∀ k ∈ a.wait, ∃ m b, a.log.head? = some (m, b) ∧ Lists a.transcript.task a.party (fun _ _ => True) (.send m k) a.transcript.past ∧
    (a.party ∈ m.echo → (a.party, a.transcript, b.entry) ∈ tags)
theorem Waits.mono {tags tags' : List (Tag G)} {a : OnlineRun G} (h : Waits tags a) (u : tags ⊆ tags') : Waits tags' a :=
  ⟨h.ok, fun k e => let ⟨m, b, x, y, z⟩ := h.more k e; ⟨m, b, x, y, fun c => u (z c)⟩⟩
def Tagged (tags : List (Tag G)) (j : Party G) (d : Transcript G) (tags' : List (Tag G)) : Prop := tags' = tags ∨
  ∃ e, tags' = (j, d, e) :: tags ∧ (d.past.length + 1 = lastAt d.task → ∀ i i', e i = e i')
theorem Tagged.sub {tags tags' : List (Tag G)} {j d} (h : Tagged tags j d tags') : tags ⊆ tags' := by
  rcases h with rfl | ⟨e, rfl, -⟩
  exacts [List.Subset.refl _, List.subset_cons_self _ _]
def Puts (j : Party G) (d : Transcript G) (key : KeyInfo) : Prop :=
  Stores d.task j (d.past.length - 1) ∧ Ends d.task j d.past (.store key 0)
structure Settles (s : State G) (c : ℕ) (a : OnlineRun G) (b : Bool) (s' : State G) : Prop where
  runs : ∃ a', s'.runs = s.runs.set c a' ∧ a'.party = a.party ∧ a'.transcript = a.transcript ∧ Waits s'.tags a'
  tags : Tagged s.tags a.party a.transcript s'.tags
  keys : keys s' = keys s ∨ b = false ∧ ∃ key, keys s' = (a.party, key) :: keys s ∧ Puts a.party a.transcript key
  side : s'.fast = s.fast
theorem serve_leaves (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => r.2.runs = s.runs ∧ r.2.tags = s.tags ∧ r.2.fast = s.fast ∧
    keys r.2 = match x with | .store key _ => (a.party, key) :: keys s | _ => keys s) (s.serve a x) := by
  cases x with
  | store key share => exact ⟨rfl, rfl, rfl, rfl⟩
  | report key => exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact leaves_map _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem settle_leaves (wide : Bool → X Vals) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {s : State G} {a : OnlineRun G} {b : Bool}
    (h : s.runs[c]? = some a) (ok : RunOk a) (w : a.wait = none) (g : Good a.transcript.task a.party (Fin' a.transcript.task) p a.transcript.past b)
    (l : Lists a.transcript.task a.party (fun _ _ => True) p a.transcript.past) : Leaves (fun r => Settles s c a b r.2) (State.settle (hooks wide) c p s) := by
  have idle (κ o) (u : ∀ pool, κ = some (some pool) → ∃ S K, a.transcript.task = .batch S pool.key K) (tags) : Waits tags { a with result := κ, own := o } :=
    ⟨⟨fun k u => (by rw [show a.wait = some k from u] at w; cases w), u⟩, fun k u => by rw [show a.wait = some k from u] at w; cases w⟩
  induction p generalizing s b with
  | done x =>
    refine ⟨⟨a.ready x, ?_, rfl, rfl, idle _ _ (fun pool u => g.2 pool (by cases x <;> simp_all)) _⟩, .inl rfl, .inl rfl, rfl⟩
    show s.runs.modify c _ = _
    rw [List.modify_eq_set_getElem?, h]; rfl
  | fail =>
    refine ⟨⟨a, ?_, rfl, rfl, idle _ _ ok.kept _⟩, .inl rfl, .inl rfl, rfl⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact (List.set_getElem_self lt).symm
  | send m k ih =>
    simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    refine ⟨⟨_, rfl, rfl, rfl, ⟨fun k' u => (by cases u; exact ⟨m, _, rfl, g.2⟩), ok.kept⟩, fun k' u => ?_⟩, ?_, .inl rfl, rfl⟩
    · cases u
      exact ⟨m, _, rfl, l, fun c => by
        show _ ∈ (if _ then _ else _)
        rw [if_pos (show a.party ∈ m.echo from c)]; exact List.mem_cons_self⟩
    · simp only [Run.send]; split_ifs
      exacts [.inr ⟨_, rfl, fun e => (l.1 e).2.2.2 _⟩, .inl rfl]
  | ask x k ih =>
    simp only [State.settle, h, Option.elim]
    refine leaves_bind (p := s.serve a x) (serve_leaves s a x) fun r ⟨e₁, e₂, e₄, e₃⟩ => ?_
    refine leaves_mono (ih r.1 (e₁ ▸ h) (g.2 r.1) (l.2 r.1)) fun r' u => ⟨e₁ ▸ u.runs, e₂ ▸ u.tags, ?_, u.side.trans e₄⟩
    have k' := u.keys
    cases x with
    | store key share =>
      obtain ⟨rfl, st, -⟩ := g.1
      exact .inr ⟨rfl, key, (k'.resolve_right fun c => by simp [isStore] at c).trans e₃, st, l.1⟩
    | _ => simp only [isStore, Bool.or_false] at k' e₃; rw [← e₃]; exact k'

structure Enters (s : State G) (j : Party G) (d : Transcript G) (s' : State G) : Prop where
  runs : ∃ a', s'.runs = s.runs ++ [a'] ∧ a'.party = j ∧ a'.transcript = d ∧ Waits s'.tags a'
  tags : Tagged s.tags j d s'.tags
  keys : keys s' = keys s
  side : s'.fast = s.fast
theorem new_leaves (wide : Bool → X Vals) {p : PostCommit G (Option ReadyBatch)} {s : State G} {j d own}
    (g : Good d.task j (Fin' d.task) p d.past false) (l : Lists d.task j (fun _ _ => True) p d.past) (n : ¬ Stores d.task j (d.past.length - 1)) :
    Leaves (fun r => Enters s j d r.2)
      (State.settle (hooks wide) s.runs.length p { s with runs := s.runs ++ [⟨j, d, own, [], none, none⟩] }) := by
  refine leaves_mono (settle_leaves wide (a := ⟨j, d, own, [], none, none⟩) (by simp) ⟨nofun, nofun⟩ rfl g l) fun r u => ?_
  obtain ⟨a', e, u'⟩ := u.runs
  exact ⟨⟨a', by rw [e]; simp, u'⟩, u.tags, u.keys.resolve_right fun ⟨_, _, _, c⟩ => n c.1, u.side⟩
theorem enter_leaves (wide : Bool → X Vals) (e : Entry G) (s : State G) (m : e.party ∈ e.transcript.task.parties ∪ e.transcript.task.receivers)
    (n : e.transcript.past.length = Linking.passAt e.transcript.task) : Leaves (fun r => Enters s e.party e.transcript r.2) (State.enter (hooks wide) e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold State.enter
  cases t with
  | keygen ρ =>
    refine leaves_bind (P := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Good (.keygen ρ) j (Fin' (.keygen ρ)) r.2 past false ∧
      Lists (.keygen ρ) j (fun _ _ => True) r.2 past) (leaves_map _ fun _ => ⟨good_keying n, lists_keying (by simpa [Task.receivers] using m) n⟩)
      fun r u => new_leaves wide (d := ⟨_, past⟩) u.1 u.2 fun u => ?_
    simp only [Linking.passAt] at n; simp only [Stores, n] at u; cases u
  | batch S key K => exact new_leaves wide (d := ⟨_, past⟩) good_loading (lists_batch good_loading) id
  | reshare S key ρ =>
    exact new_leaves wide (d := ⟨_, past⟩) (good_handing n) (lists_handing n)
      (fun u => by have := u.2; simp only [Linking.passAt] at n; simp only [n] at this; cases this)
theorem wave_leaves (s : State G) (ok : ∀ a ∈ s.runs, Waits s.tags a) (e ts m) :
    Leaves (fun y => y.2 = s ∨ ∃ a a' S key K, s.runs[e]? = some a ∧ a.transcript.task = .batch S key K ∧ a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.wait = a.wait ∧
      Waits s.tags a' ∧ Enters { s with runs := s.runs.set e a' } a.party ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩ y.2)
      (State.answer realHooks (.sign e ts m) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact .inl rfl
  rcases hp : a.result with _ | _ | pool
  · simp only [State.answer, ha, hp]; exact .inl rfl
  · simp only [State.answer, ha, hp]; exact .inl rfl
  simp only [State.answer, ha, hp]
  generalize (s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs with c
  swap; · exact .inl rfl
  have A := ok a (List.mem_of_getElem? ha)
  obtain ⟨S, K, ht⟩ := A.ok.kept pool hp
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := ht
  obtain ⟨k, ek, g⟩ := good_signing (i := j) (S := S) (key := pool.key) (K := K) (pool := pool) (ts := ts) (m := m)
    (past := { request := (ts, m) } :: past)
  dsimp only
  rw [ek]
  generalize ha' : (⟨j, ⟨.batch S pool.key K, past⟩, own, log, wait, some (some _)⟩ : OnlineRun G) = a'
  have ok' : Waits s.tags a' := ha' ▸ ⟨⟨A.ok.wait, fun _ u => by cases u; exact ⟨S, K, rfl⟩⟩, A.more⟩
  have len : (s.runs.set e a').length = s.runs.length := List.length_set
  have hb : (s.runs.set e a' ++ [⟨j, ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩, own, [], none, none⟩])[s.runs.length]? =
      some ⟨j, ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩, own, [], none, none⟩ := by rw [← len]; simp
  rw [State.settle]
  simp only [hb, Option.elim, realHooks, id, State.serve]
  refine leaves_bind (P := fun r : Bytes × State G => r.2 = { s with
      attemptsSpent := met, runs := s.runs.set e a' ++ [⟨j, ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩, own, [], none, none⟩],
      sessions := (pool.key.keyNo, ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩, m, r.1) :: s.sessions }) (leaves_map _ fun _ => rfl) ?_
  rintro ⟨mu, s'⟩ u
  dsimp only at u
  subst u
  have := new_leaves (fun _ => drawWideMask) (j := j) (s := { s with
      attemptsSpent := met, runs := s.runs.set e a', sessions := (pool.key.keyNo, ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩, m, mu) :: s.sessions })
    (d := ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩) (own := own) (g mu).2 (lists_batch (g mu).2) id
  rw [len] at this
  exact leaves_mono this fun y u => .inr ⟨_, a', S, pool.key, K, rfl, rfl, ha' ▸ rfl, ha' ▸ rfl, ha' ▸ rfl, ok', u.runs, u.tags, u.keys, u.side⟩
structure Briefs (s : State G) (c : ℕ) (a : OnlineRun G) (s' : State G) : Prop where
  (runs : ∃ log, s'.runs = s.runs.set c { a with log := log }) (tags : s'.tags = s.tags) (keys : keys s' = keys s)
  side : ∀ y ∈ s'.fast.waits, y ∈ s.fast.waits ∨ y.1 = c ∧ ∀ r l, Storeless (y.2 r l)
theorem brief_leaves {c : ℕ} {x : Vals} {p : PostCommit G Unit} {s : State G} {a : OnlineRun G} (h : s.runs[c]? = some a) (g : Storeless p) :
    Leaves (fun r => Briefs s c a r.2) (State.fastSettle bared c x p s) := by
  have same : Briefs s c a s := ⟨⟨a.log, by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact (List.set_getElem_self lt).symm⟩, rfl, rfl, fun _ => .inl⟩
  induction p generalizing s with
  | done => exact same
  | fail => exact same
  | send m k _ =>
    simp only [State.fastSettle, h, Option.elim, bared, State.bare, map_pure]
    split_ifs <;> exact ⟨⟨_, rfl⟩, rfl, rfl, fun y u => (List.mem_cons.1 u).symm.imp_right fun e => by rw [e]; exact ⟨rfl, g⟩⟩
  | ask z k ih =>
    simp only [State.fastSettle, h, Option.elim]
    refine leaves_bind (p := s.serve a z) (serve_leaves s a z) fun r ⟨e₁, e₂, e₄, e₃⟩ => ?_
    have h' : r.2.runs[c]? = some a := e₁ ▸ h
    refine leaves_mono (ih r.1 h' (g.2 r.1) ⟨⟨a.log, by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h'; exact (List.set_getElem_self lt).symm⟩, rfl, rfl, fun _ => .inl⟩)
      fun r' u => ⟨e₁ ▸ u.runs, u.tags.trans e₂, u.keys.trans ?_, e₄ ▸ u.side⟩
    have := g.1
    cases z <;> first | exact e₃ | cases this
end MoulinHelped.ByteMove.Tie
