import MoulinHelped.Proof.Approvals.CoreFlow
import MoulinHelped.Proof.LinkMachBase
noncomputable section
namespace MoulinHelped.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (o : Oracles)

structure RunOk (a : OnlineRun G) : Prop where
  wait : ∀ k ∈ a.wait, ∃ m b, a.log.head? = some (m, b) ∧
    ∀ r l, (m.spread = false → l = r.list) → Good a.transcript.task a.party (Fin' a.transcript.task) (k r l) (r :: a.transcript.past) false
  kept : ∀ pool, a.result = some (some pool) → ∃ S K, a.transcript.task = .batch S pool.key K
def view (s : State G) : List (Party G × Transcript G) := s.runs.map fun a => (a.party, a.transcript)
def keys (s : State G) : List (Party G × KeyInfo) := s.stored.map fun y => (y.1, y.2.1)
def Free : Ask → Prop | .spend .. | .store .. | .report .. => False | _ => True
def Quiet {β : Type} : PostCommit G β → Prop
  | .done _ => True
  | .fail => True
  | .send _ k => ∀ r l, Quiet (k r l)
  | .ask x k => Free x ∧ ∀ y, Quiet (k y)
def WaitsOk (s : State G) : Prop := ∀ w ∈ s.fast.waits, ∃ a, s.runs[w.1]? = some a ∧ a.wait = none ∧
  (∃ S key K, a.transcript.task = .batch S key K) ∧ ∀ r l, Quiet (w.2 r l)
theorem waits_set {s : State G} {c : ℕ} {a a' : OnlineRun G} (wk : WaitsOk s) (h : s.runs[c]? = some a)
    (u : a.wait = none → a'.wait = none ∧ a'.transcript.task = a.transcript.task) {ws : List (ℕ × (Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G Unit))}
    (sub : ∀ v ∈ ws, v ∈ s.fast.waits) : ∀ v ∈ ws, ∃ b, (s.runs.set c a')[v.1]? = some b ∧ b.wait = none ∧
      (∃ S key K, b.transcript.task = .batch S key K) ∧ ∀ r l, Quiet (v.2 r l) := fun v m => by
  obtain ⟨b, hb, bw, bt, bq⟩ := wk v (sub v m)
  by_cases e : v.1 = c
  · rw [e, h] at hb; cases hb
    obtain ⟨w', t'⟩ := u bw
    exact ⟨a', by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1], w', t' ▸ bt, bq⟩
  · exact ⟨b, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hb, bw, bt, bq⟩
structure Settled (s : State G) (c : ℕ) (j : Party G) (d : Transcript G) (b : Bool) (y : Response G) (s' : State G) : Prop where
  runs : ∀ a ∈ s'.runs, RunOk a
  view : view s' = view s
  waves : s'.sessions = s.sessions
  tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ (τ.1, τ.2.1) = (j, d)
  flew : b = true → Flew y
  keys : if b = false ∧ Stores d.task j (d.past.length - 1) ∧ Flew y then ∃ key, keys s' = (j, key) :: keys s ∧ KeyedAt d.task d.past key
    else keys s' = keys s
  side : s'.fast = s.fast
  others : ∀ c' ≠ c, s'.runs[c']? = s.runs[c']?
theorem not_flew_quiet : ¬ Flew (.quiet : Response G) := fun ⟨_, e⟩ => by cases e
theorem at_serve (s : State G) (a : OnlineRun G) (x : Ask) (u : ∀ key A m, x ≠ .spend key A m) :
    At o (fun r => r.2.runs = s.runs ∧ r.2.sessions = s.sessions ∧ r.2.tags = s.tags ∧
      keys r.2 = (match x with | .store key _ => (a.party, key) :: keys s | _ => keys s) ∧ r.2.fast = s.fast) (s.serve a x) := by
  cases x with
  | spend key A m => exact (u _ _ _ rfl).elim
  | store key share => exact at_pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  | report key => exact at_pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact at_map (at_any fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
theorem view_set {s : State G} {c : ℕ} {a a' : OnlineRun G} (h : s.runs[c]? = some a) (e : (a'.party, a'.transcript) = (a.party, a.transcript)) :
    (s.runs.set c a').map (fun a => (a.party, a.transcript)) = view s := by
  rw [List.map_set, e]
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := List.set_getElem_self (as := s.runs.map fun a => (a.party, a.transcript)) (i := c) (by simpa using l)
  simpa [view] using this
theorem at_settle {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {s : State G} {a : OnlineRun G} {b : Bool} (h : s.runs[c]? = some a)
    (ok : ∀ a ∈ s.runs, RunOk a) (w : a.wait = none) (g : Good a.transcript.task a.party (Fin' a.transcript.task) p a.transcript.past b) :
    At o (fun r => Settled s c a.party a.transcript b r.1 r.2) (State.settle realHooks c p s) := by
  induction p generalizing s b with
  | done x =>
    obtain ⟨rfl, g⟩ := g
    have hd : State.settle realHooks c (.done x) s = pure (a.deposit x, { s with runs := s.runs.modify c (·.ready x) }) := by
      simp only [State.settle, h, Option.elim]
    have nf : ¬ (Stores a.transcript.task a.party (a.transcript.past.length - 1) ∧ Flew (a.deposit x)) := fun ⟨st, f⟩ => by
      unfold OnlineRun.deposit at f
      split_ifs at f with hx
      · obtain ⟨pool, rfl⟩ := Option.isSome_iff_exists.1 hx.1
        obtain ⟨S, K, e⟩ := g pool rfl
        rw [e] at st; exact st
      · exact not_flew_quiet f
    rw [hd]
    refine at_pure ⟨fun a' m => ?_, ?_, rfl, fun _ m => .inl m, nofun, by rw [if_neg fun u => nf u.2]; rfl, rfl, fun c' n => ?_⟩
    · rw [List.modify_eq_set_getElem? , h] at m
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      · exact ok _ m
      · refine ⟨fun k u => ?_, fun pool u => g pool ?_⟩
        · simp only [OnlineRun.ready, w] at u; cases u
        · simp only [OnlineRun.ready] at u; cases x <;> simp_all
    · show (s.runs.modify c _).map _ = _
      rw [List.modify_eq_set_getElem?, h]; exact view_set h rfl
    · show (s.runs.modify c _)[c']? = _
      rw [List.modify_eq_set_getElem?, h]; exact List.getElem?_set_ne (Ne.symm n)
  | fail =>
    obtain rfl : b = false := g
    exact at_pure ⟨ok, rfl, rfl, fun _ m => .inl m, nofun, by rw [if_neg fun u => not_flew_quiet u.2.2], rfl, fun _ _ => rfl⟩
  | send m k ih =>
    have e : State.settle realHooks c (.send m k) s = pure (.sent (m.body a.own.2), { s with
        runs := s.runs.set c (a.send m (m.body a.own.2) k s.tags).1, tags := (a.send m (m.body a.own.2) k s.tags).2 }) := by
      simp only [State.settle, h, Option.elim, realHooks, pure_bind, Option.getD]
    rw [e]
    refine at_pure ⟨fun a' u => ?_, view_set h rfl, rfl, fun τ u => ?_, fun _ => ⟨_, rfl⟩, ?_, rfl, fun c' n => List.getElem?_set_ne (Ne.symm n)⟩
    · rcases List.mem_or_eq_of_mem_set u with u | rfl
      · exact ok _ u
      · exact ⟨fun k' u => (by cases u; exact ⟨m, _, rfl, g.2⟩), (ok a (List.mem_of_getElem? h)).kept⟩
    · simp only [Run.send] at u; split_ifs at u
      · rcases List.mem_cons.1 u with rfl | u
        exacts [.inr rfl, .inl u]
      · exact .inl u
    · rw [if_neg fun u => by have := g.1.2 u.2.1; rw [u.1] at this; cases this]; rfl
  | ask x k ih =>
    have e : State.settle realHooks c (.ask x k) s = s.serve a x >>= fun r => State.settle realHooks c (k r.1) r.2 := by
      simp only [State.settle, h, Option.elim, realHooks, id]
    rw [e]
    refine at_bind (at_serve o s a x fun key A m u => by subst u; exact g.1) fun r ⟨e₁, e₂, e₃, e₄, e₅⟩ => ?_
    refine (ih r.1 (e₁ ▸ h) (e₁ ▸ ok) (g.2 r.1)).mono fun r' u => ?_
    refine ⟨u.runs, u.view.trans (by simp only [view, e₁]), u.waves.trans e₂, fun τ m => e₃ ▸ u.tags τ m,
      fun e => u.flew (by simp [e]), ?_, u.side.trans e₅, fun c' n => (u.others c' n).trans (by rw [e₁])⟩
    have k' := u.keys
    cases x with
    | store key share =>
      obtain ⟨rfl, st, ky⟩ := g.1
      rw [if_neg (by simp [isStore])] at k'
      rw [if_pos ⟨rfl, st, u.flew rfl⟩]; exact ⟨key, k'.trans e₄, ky⟩
    | _ => simp only [isStore, Bool.or_false] at k' e₄; rw [← e₄]; exact k'

theorem view_append {s : State G} (a : OnlineRun G) : (s.runs ++ [a]).map (fun a => (a.party, a.transcript)) = view s ++ [(a.party, a.transcript)] := by
  simp [view]
theorem ok_append {s : State G} {a : OnlineRun G} (ok : ∀ a ∈ s.runs, RunOk a) (w : a.wait = none) (k : a.result = none) :
    ∀ b ∈ s.runs ++ [a], RunOk b := fun b m => by
  rcases List.mem_append.1 m with m | m
  · exact ok b m
  · rw [List.mem_singleton.1 m]; exact ⟨fun _ u => (by rw [w] at u; cases u), fun _ u => by rw [k] at u; cases u⟩
structure Entered (s : State G) (a : Party G × Transcript G) (s' : State G) : Prop where
  (runs : ∀ a ∈ s'.runs, RunOk a) (view : view s' = view s ++ [a]) (keys : keys s' = keys s)
  tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ (τ.1, τ.2.1) = a
  side : s'.fast = s.fast
  waits : WaitsOk s → WaitsOk s'
theorem at_new {p : PostCommit G (Option ReadyBatch)} {s : State G} {j d own} (ok : ∀ a ∈ s.runs, RunOk a)
    (g : Good d.task j (Fin' d.task) p d.past false) (n : ¬ Stores d.task j (d.past.length - 1)) :
    At o (fun r => Entered s (j, d) r.2 ∧ r.2.sessions = s.sessions)
      (State.settle realHooks s.runs.length p { s with runs := s.runs ++ [⟨j, d, own, [], none, none⟩] }) := by
  refine (at_settle o (a := ⟨j, d, own, [], none, none⟩) (by simp) (ok_append ok rfl rfl) rfl g).mono fun r u => ?_
  have k := u.keys
  rw [if_neg fun e => n e.2.1] at k
  refine ⟨⟨u.runs, u.view.trans (view_append _), k, u.tags, u.side, fun wk w m => ?_⟩, u.waves⟩
  rw [u.side] at m
  obtain ⟨b, hb, bw, bt, bq⟩ := wk w m
  have lt : w.1 < s.runs.length := (List.getElem?_eq_some_iff.1 hb).1
  refine ⟨b, ?_, bw, bt, bq⟩
  rw [u.others w.1 (by omega)]
  simp [List.getElem?_append_left lt, hb]
theorem at_enter (e : Entry G) {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (n : e.transcript.past.length = Linking.passAt e.transcript.task) :
    At o (fun r => Entered s (e.party, e.transcript) r.2 ∧ r.2.sessions = s.sessions) (State.enter realHooks e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold State.enter
  cases t with
  | keygen ρ =>
    refine at_bind (at_map (U := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Good (.keygen ρ) j (Fin' (.keygen ρ)) r.2 past false)
      (at_any fun _ => good_keying n)) fun r u => at_new o (d := ⟨_, past⟩) ok u fun u => ?_
    simp only [Linking.passAt] at n; simp only [Stores, n] at u; cases u
  | batch S key K => exact at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ at_new o (d := ⟨_, past⟩) ok good_loading id
  | reshare S key ρ =>
    exact at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ at_new o (d := ⟨_, past⟩) ok (good_handing n)
      (fun u => by have := u.2; simp only [Linking.passAt] at n; simp only [n] at this; cases this)
theorem take_some {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags apart r p y} (h : a.take tags apart r p = some y) :
    ∃ k m b, a.wait = some k ∧ a.log.head? = some (m, b) ∧ ((∃ x, y = .inl x ∧ ¬ Flew x) ∨
      y = .inr (k r (if m.spread then p.received false else r.list)) ∧
        ∀ j ∈ m.echo.erase a.party, j ∉ G.corrupt → ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript) := by
  rcases hk : a.wait with _ | k
  · simp [Run.take, hk] at h
  rcases hm : a.log.head? with _ | ⟨m, b⟩
  · simp [Run.take, hk, hm] at h
  refine ⟨k, m, b, rfl, rfl, ?_⟩
  simp only [Run.take, hk, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  subst h
  generalize (if m.spread then p.received false else r.list) = l
  split_ifs with c
  · exact .inl ⟨_, rfl, not_flew_quiet⟩
  generalize hs : Finset.min (α := Party G) _ = mn
  rcases mn with _ | j
  · refine .inr ⟨rfl, fun j u n => ?_⟩
    by_contra ne
    have := Finset.min_eq_top.1 hs
    exact Finset.eq_empty_iff_forall_notMem.1 this j (Finset.mem_filter.2 ⟨u, .inr ⟨n, .inr fun τ m e => ne ⟨τ, m, e.1, e.2.1⟩⟩⟩)
  · exact .inl ⟨_, rfl, nofun⟩
theorem at_next {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (e r p) :
    At o (fun y => ¬ Flew y.1 ∧ y.2 = s ∨ ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
      (view s)[e]? = some (j, d) ∧ view y.2 = (view s).set e a ∧ (∀ a ∈ y.2.runs, RunOk a) ∧ y.2.sessions = s.sessions ∧
      (∀ τ ∈ y.2.tags, τ ∈ s.tags ∨ (τ.1, τ.2.1) = a) ∧ y.2.fast = s.fast ∧ (WaitsOk s → WaitsOk y.2) ∧
      if Stores d.task j d.past.length ∧ Flew y.1 then ∃ key, keys y.2 = (j, key) :: keys s ∧
        Keyed d.task (rhoIn d.task (d.reply 25).list) (d.reply 27).list key
      else keys y.2 = keys s) (State.answer realHooks (.next e r p) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  rcases hy : a.take s.tags (fun _ => False) r p with _ | y
  · simp only [State.answer, ha, hy]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  simp only [State.answer, ha, hy]
  obtain ⟨k, m, b, hk, hm, u⟩ := take_some hy
  let a' : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
  have A := ok a (List.mem_of_getElem? ha)
  have ok' : ∀ b ∈ s.runs.set e a', RunOk b := fun b m => (List.mem_or_eq_of_mem_set m).elim (ok b) fun e =>
    e ▸ ⟨nofun, A.kept⟩
  have v : (view s)[e]? = some (a.party, a.transcript) := by simp [view, ha]
  have v' : (s.runs.set e a').map (fun a => (a.party, a.transcript)) = (view s).set e (a.party, a'.transcript) := List.map_set
  rcases u with ⟨x, rfl, n⟩ | ⟨rfl, -⟩
  · exact at_pure (.inr ⟨a.party, a.transcript, v, v', ok', rfl, fun _ m => .inl m, rfl,
      fun wk => waits_set wk ha (fun e' => by rw [hk] at e'; cases e') fun _ m => m, by rw [if_neg fun u => n u.2]; rfl⟩)
  obtain ⟨m', b', hm', g⟩ := A.wait k hk
  rw [hm] at hm'; cases hm'
  have l : e < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine (at_settle o (a := a') (s := { s with runs := s.runs.set e a' }) (by simp [l]) ok' rfl
    (g r _ fun c => by simp [c])).mono fun y u => .inr ⟨a.party, a.transcript, v, u.view.trans v', u.runs, u.waves, u.tags, u.side, fun wk w m => ?_, ?_⟩
  · rw [u.side] at m
    obtain ⟨b, hb, bw, bt, bq⟩ := wk w m
    have ne : w.1 ≠ e := fun c => by rw [c, ha] at hb; cases hb; rw [hk] at bw; cases bw
    refine ⟨b, ?_, bw, bt, bq⟩
    rw [u.others w.1 ne]; show (s.runs.set e a')[w.1]? = _; rw [List.getElem?_set_ne (Ne.symm ne), hb]
  have k' := u.keys
  split_ifs with c
  · rw [if_pos ⟨rfl, c⟩] at k'
    obtain ⟨key, e₁, r', past', e₂, e₃⟩ := k'
    cases e₂; exact ⟨key, e₁, e₃⟩
  · rw [if_neg fun u => c u.2] at k'; exact k'
theorem at_wave {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (e ts m) :
    At o (fun y => ¬ Flew y.1 ∧ y.2 = s ∨ Flew y.1 ∧ ∃ j S key K past mu, let d : Transcript G := ⟨.batch S key K, { request := (ts, m) } :: past⟩
      (view s)[e]? = some (j, ⟨.batch S key K, past⟩) ∧ ts ≠ [] ∧ Entered s (j, d) y.2 ∧ y.2.sessions = (key.keyNo, d, m, mu) :: s.sessions)
      (State.answer realHooks (.sign e ts m) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  rcases hp : a.result with _ | _ | pool
  · simp only [State.answer, ha, hp]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  · simp only [State.answer, ha, hp]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  simp only [State.answer, ha, hp]
  generalize (s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs with c
  swap; · exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  have A := ok a (List.mem_of_getElem? ha)
  obtain ⟨S, K, ht⟩ := A.kept pool hp
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := ht
  obtain ⟨k, ek, g⟩ := good_signing (i := j) (S := S) (key := pool.key) (K := K) (pool := pool) (ts := ts) (m := m)
    (past := { request := (ts, m) } :: past)
  dsimp only
  rw [ek]
  generalize ha' : (⟨j, ⟨.batch S pool.key K, past⟩, own, log, wait, some (some _)⟩ : OnlineRun G) = a'
  have ea : (a'.party, a'.transcript) = (j, ⟨.batch S pool.key K, past⟩) := by rw [← ha']
  have ok' : ∀ b ∈ s.runs.set e a', RunOk b := fun b m => (List.mem_or_eq_of_mem_set m).elim (ok b) fun e =>
    e ▸ ha' ▸ ⟨A.wait, fun _ u => by cases u; exact ⟨S, K, rfl⟩⟩
  have len : (s.runs.set e a').length = s.runs.length := List.length_set
  let b : OnlineRun G := ⟨j, ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩, own, [], none, none⟩
  have hb : (s.runs.set e a' ++ [b])[s.runs.length]? = some b := by rw [← len]; simp
  rw [State.settle]
  simp only [b] at hb
  simp only [hb, Option.elim, realHooks, id, State.serve]
  refine at_bind (at_map (U := fun r : Bytes × State G => r.2 = { s with
      attemptsSpent := met, runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, r.1) :: s.sessions }) (at_any fun _ => rfl)) fun r u => ?_
  obtain ⟨mu, s'⟩ := r
  dsimp only at u
  subst u
  obtain ⟨⟨f, k', ef⟩, g⟩ := g mu
  have fl : At o (fun r => Flew r.1) (State.settle realHooks s.runs.length (k mu) { s with
      attemptsSpent := met, runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, mu) :: s.sessions }) := by
    rw [ef, State.settle]; simp only [b, hb, Option.elim, realHooks, pure_bind]; exact at_pure ⟨_, rfl⟩
  have st := at_settle o (c := s.runs.length) (a := b) (s := { s with
      attemptsSpent := met, runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, mu) :: s.sessions }) hb
    (ok_append (s := { s with runs := s.runs.set e a' }) ok' rfl rfl) rfl g
  intro y hy
  have u := st y hy
  have k₁ := u.keys
  rw [if_neg fun e => e.2.1] at k₁
  refine .inr ⟨fl y hy, j, S, pool.key, K, past, mu, by simp [view, ha], c.1, ⟨u.runs, u.view.trans ?_, k₁, u.tags, u.side, fun wk w m => ?_⟩, u.waves⟩
  · show (s.runs.set e a' ++ [b]).map _ = _
    rw [List.map_append, view_set ha ea]; rfl
  · rw [u.side] at m
    obtain ⟨b', hb', bw, bt, bq⟩ := waits_set (a' := a') wk ha (fun w' => ⟨by rw [← ha']; exact w', by rw [← ha']⟩) (fun v m => m) w m
    have lt : w.1 < s.runs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.1 hb').1
    refine ⟨b', ?_, bw, bt, bq⟩
    rw [u.others w.1 (by omega)]; show (s.runs.set e a' ++ [b])[w.1]? = _; rw [List.getElem?_append_left (by omega), hb']
end MoulinHelped.Approvals.Core
