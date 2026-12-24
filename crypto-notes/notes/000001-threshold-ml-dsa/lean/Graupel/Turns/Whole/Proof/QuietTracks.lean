import Graupel.Proof.LastMessage.QuietTracks
import Graupel.Turns.Whole.Statement.Layers.Watch
/-! Graupel with tokens: the record of the layer watch follows the memory of the members' public work. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Output Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters)
open Graupel.LastMessage (Does Exact sideOk onLeft exactTop)
variable {E : Engine} {S : Setup E} (R : Rosters S) (N : Links S) {C : Caps} (μ : Bytes → Bytes)

/-! ## The record after a call -/
/-- The record after the call x with its reply, where μ gives the digests of messages. -/
def Watched.next (s : Watched) : (x : Call C S) → x.Reply → Watched
  | .b1 j U _, some y => { s with run := update s.run y.1 (some (j, U)) }
  | .ready n x, true => { s with reply := update s.reply n x }
  | .w1 n I D m, some rid => (s.run n).elim s fun u => let e : Graupel.Party × SigningRun := (u.1, ⟨u.2, rid, s.reply n, I, D, μ m⟩)
      { s with signing := update s.signing n fun i => if i ∈ I then some e else s.signing n i, opened := e :: s.opened }
  | .steer n i x, some (some _) => { s with seeds := update s.seeds n (update (s.seeds n) i x) }
  | .close n i ls, some _ => { s with
      closed := ((s.signing n i).toList.map fun e => (e.1, e.2, s.seeds n i, ls, i)) ++ s.closed }
  | _, _ => s
/-- The layer changes its record with no call, or by the digest of one message. -/
theorem Watched.after_eq (s : Watched) (pk : PK) (x : Call C S) (r : x.Reply) :
    s.after pk x r = pure (s.next μ x r) ∨ ∃ m, s.after pk x r = (fun mu => s.next (fun _ => mu) x r) <$> muBelow pk m ∧
      s.next μ x r = s.next (fun _ => μ m) x r := by
  cases x
  case w1 n I D m =>
    rcases r with _ | rid
    · exact .inl rfl
    · simp only [after, next]
      cases s.run n
      exacts [.inl rfl, .inr ⟨m, rfl, rfl⟩]
  case steer => rcases r with _ | _ | _ <;> exact .inl rfl
  case b1 => cases r <;> exact .inl rfl
  case ready => cases r <;> exact .inl rfl
  case close => cases r <;> exact .inl rfl
  all_goals exact .inl rfl
/-- Only a close with a reply adds locks. -/
theorem Watched.next_closed (s : Watched) (x : Call C S) (r : x.Reply) : (s.next μ x r).closed = s.closed ∨
    ∃ n i ls, x = .close n i ls ∧
      (s.next μ x r).closed = ((s.signing n i).toList.map fun e => (e.1, e.2, s.seeds n i, ls, i)) ++ s.closed := by
  cases x
  case w1 n I D m =>
    rcases r with _ | rid
    · exact .inl rfl
    · simp only [next]; cases s.run n <;> exact .inl rfl
  case steer => rcases r with _ | _ | _ <;> exact .inl rfl
  case b1 => cases r <;> exact .inl rfl
  case ready => cases r <;> exact .inl rfl
  case close => cases r; exacts [.inl rfl, .inr ⟨_, _, _, rfl, rfl⟩]
  all_goals exact .inl rfl

/-! ## What a call does to the memory -/
/-- The memory after step W1. -/
def waved (m : Memory S) (n : ℕ) (j : Graupel.Party) (W : Content S) (msg : Bytes) : Memory S := { m with
  log := (j, W) :: m.log, tries := update m.tries n fun i => match m.tries n i with
    | .fixed a c => if i ∈ W.tries then .marked a W msg else .fixed a c
    | y => y }
def Step : (x : Call C S) → Memory S → x.Reply → Memory S → Prop
  | .ora _, m, _, m' => m' = m
  | .pass _, m, _, m' => ∃ e, m' = { m with e := e }
  | .b1 j U u, m, r, m' => r = none ∧ m' = m ∨ j ∈ U.hon R ∧ ∃ c, r = some (m.next, c) ∧ m' = { m with
      next := m.next + U.nb + 1, run := update m.run m.next (.sealed j U c), toward := update m.toward m.next u }
  | .b2 n L, m, _, m' => m' = m ∨ ∃ j U c, m.run n = .sealed j U c ∧ m' = { m with run := update m.run n (.listed j U L) }
  | .b3 n _, m, _, m' => m' = m ∨ ∃ j U L tau v, m.run n = .listed j U L ∧
      m' = { m with run := update m.run n (.held j U L tau v) }
  | .bind n .., m, _, m' => m' = m ∨ ∃ j U L tau v B, m.run n = .held j U L tau v ∧ B.task = U ∧
      m' = { m with run := update m.run n (.fixed j B) }
  | .b4 n i, m, _, m' => m' = m ∨ ∃ j B a c, m.run n = .fixed j B ∧ m.tries n i = .new ∧ a.party = j ∧ a.i = i ∧
      m' = m.put n i (.fixed a c)
  | .ready n x, m, r, m' => r = false ∧ m' = m ∨ r = true ∧ ∃ j B, m.run n = .fixed j B ∧
      m' = { m with run := update m.run n (.ready j B x) }
  | .w1 n I D msg, m, r, m' => r = none ∧ m' = m ∨ ∃ j B x, m.run n = .ready j B x ∧ (∀ i ∈ I, ∃ a c, m.tries n i = .fixed a c) ∧
      r = some (B.rid N) ∧ m' = waved m n j ⟨B, x, I, D, μ msg⟩ msg
  | .opens n i, m, _, m' => m' = m ∨ ∃ a W msg, m.tries n i = .marked a W msg ∧ m' = m.put n i (.opened a W)
  | .steer n i x, m, r, m' => r = none ∧ m' = m ∨ ∃ a W o, m.tries n i = .opened a W ∧ r = some o ∧
      m' = m.put n i (o.elim .over (.steered a W x))
  | .tell n i, m, _, m' => m' = m ∨ ∃ a W x o, m.tries n i = .steered a W x o ∧ m' = m.put n i (.told a W x o)
  | .close n i ls, m, r, m' => r = none ∧ m' = m ∧ (∀ a W x o l', m.tries n i = .told a W x o → ls i ≠ some l') ∨
      ∃ a W x o l', m.tries n i = .told a W x o ∧ ls i = some l' ∧ r.isSome ∧ m' = m.put n i (.locked a W x o ls)
  | .respond n i _, m, r, m' => r = none ∧ m' = m ∨
      ∃ a W x o ls, m.tries n i = .locked a W x o ls ∧ r.isSome ∧ m' = m.put n i .over
/-- The steps on secrets that open a commitment or send a lock come from the memory. -/
def Made (x : Call C S) (m : Memory S) : Op C S → Prop
  | .opens a W msg => ∃ n i, x = .opens n i ∧ m.tries n i = .marked a W msg
  | .close a W r o ls l' => ∃ n i, x = .close n i ls ∧ m.tries n i = .told a W r o ∧ ls i = some l'
  | _ => True
variable (g : Bytes → Out) (pk : PK)
def exactCall : (x : Call C S) → x.Reply → Prop | .ora (.inl z), o => exactTop g pk z o | _, _ => True
def exactOp : (x : Op C S) → x.Reply → Prop | .ora (.inl z), o => exactTop g pk z o | _, _ => True
theorem answer_step {T : Table E} (e : T.pk.encode = pk.encode) (x : Call C S) (m : Memory S) :
    Does (sideOk (exactOp g pk)) (onLeft (Made x m)) (fun r => exactCall g pk x r.1 ∧ Step R N (muOf g pk) x m r.1 r.2)
      (answer R N T x m) := by
  have ask {y : Op C S} (h : Made x m y) : Does (sideOk (exactOp g pk)) (onLeft (Made x m)) (fun _ => True) (op y) := .ask h
  have tests (P st L y) : Does (sideOk (exactOp g pk)) (onLeft (Made x m)) (fun _ => True) (tested (C := C) (S := S) P st L y) :=
    .over (.each fun k => by split_ifs; exacts [ask trivial, trivial]) fun _ => trivial
  have top (z) : Does (sideOk (exactOp g pk)) (onLeft (Made x m)) (fun _ => True) (asking (C := C) (S := S) z) := ask trivial
  cases x with
  | ora z => exact .map (.call (x := Sum.inl (Op.ora z)) trivial) fun o u => ⟨by cases z; exacts [u, trivial], rfl⟩
  | pass y =>
    cases y <;> simp only [answer] <;> split_ifs <;> first
      | exact .over (ask trivial) fun _ => ⟨trivial, _, rfl⟩ | exact ⟨trivial, _, rfl⟩
  | b1 j U u =>
    simp only [answer]; split_ifs with h
    · refine .over (ask trivial) fun c => ⟨trivial, ?_⟩
      cases c; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨h.2.1, _, rfl, rfl⟩]
    · exact ⟨trivial, .inl ⟨rfl, rfl⟩⟩
  | b2 n L =>
    simp only [answer]; split
    · split_ifs; exacts [.over (ask trivial) fun _ => ⟨trivial, .inr ⟨_, _, _, ‹_›, rfl⟩⟩, ⟨trivial, .inl rfl⟩]
    · exact ⟨trivial, .inl rfl⟩
  | b3 n y =>
    simp only [answer]; split
    · refine (tests ..).then fun
        | none => ⟨trivial, .inl rfl⟩
        | some _ => (top _).then fun _ => Does.then (.each fun _ => (top _).then fun _ => top _) fun _ => ⟨trivial, ?_⟩
      dsimp only; split_ifs; exacts [.inr ⟨_, _, _, _, _, ‹_›, rfl⟩, .inl rfl]
    · exact ⟨trivial, .inl rfl⟩
  | bind n k I =>
    simp only [answer]; split
    · split_ifs; exacts [⟨trivial, .inr ⟨_, _, _, _, _, _, ‹_›, rfl, rfl⟩⟩, ⟨trivial, .inl rfl⟩]
    · exact ⟨trivial, .inl rfl⟩
  | b4 n i =>
    simp only [answer]; split
    · split
      · refine .over (ask trivial) fun y => ⟨trivial, ?_⟩
        cases y; exacts [.inl rfl, .inr ⟨_, _, _, _, ‹_›, ‹_›, rfl, rfl, rfl⟩]
      · exact ⟨trivial, .inl rfl⟩
    · exact ⟨trivial, .inl rfl⟩
  | ready n y =>
    simp only [answer]; split
    · split_ifs; exacts [⟨trivial, .inr ⟨rfl, _, _, ‹_›, rfl⟩⟩, ⟨trivial, .inl ⟨rfl, rfl⟩⟩]
    · exact ⟨trivial, .inl ⟨rfl, rfl⟩⟩
  | w1 n I D msg =>
    simp only [answer]; split
    · split_ifs with h
      · refine .map (.digest (g := g) e (fun y => .call (x := Sum.inl (Op.ora (.inl (.inl (.inl (.inl (.h y))))))) trivial) msg) ?_
        rintro _ rfl
        exact ⟨trivial, .inr ⟨_, _, _, ‹_›, h.2, rfl, rfl⟩⟩
      · exact ⟨trivial, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨trivial, .inl ⟨rfl, rfl⟩⟩
  | opens n i =>
    simp only [answer]; split
    · exact .over (ask ⟨_, _, rfl, ‹_›⟩) fun _ => ⟨trivial, .inr ⟨_, _, _, ‹_›, rfl⟩⟩
    · exact ⟨trivial, .inl rfl⟩
  | steer n i y =>
    simp only [answer]; split
    · exact (tests ..).then fun
        | none => ⟨trivial, .inl ⟨rfl, rfl⟩⟩
        | some _ => .over (Does.then (.each fun _ => top _) fun _ => .over (.each fun _ => .over (top _) fun _ => trivial)
            fun _ => trivial) fun _ => ⟨trivial, .inr ⟨_, _, _, ‹_›, rfl, rfl⟩⟩
    · exact ⟨trivial, .inl ⟨rfl, rfl⟩⟩
  | tell n i =>
    simp only [answer]; split
    · exact .over (ask trivial) fun _ => ⟨trivial, .inr ⟨_, _, _, _, ‹_›, rfl⟩⟩
    · exact ⟨trivial, .inl rfl⟩
  | close n i ls =>
    simp only [answer]; split
    · exact .over (ask ⟨_, _, rfl, ‹_›, ‹_›⟩) fun _ => ⟨trivial, .inr ⟨_, _, _, _, _, ‹_›, ‹_›, rfl, rfl⟩⟩
    · next h => exact ⟨trivial, .inl ⟨rfl, rfl, h⟩⟩
  | respond n i y =>
    simp only [answer]; split
    · exact .over (ask trivial) fun _ => ⟨trivial, .inr ⟨_, _, _, _, _, ‹_›, rfl, rfl⟩⟩
    · exact ⟨trivial, .inl ⟨rfl, rfl⟩⟩

/-! ## The record follows the memory -/
def waveOf (W : Content S) : SigningRun := ⟨W.task, W.rid N, W.reply, W.tries, W.signers, W.mu⟩
/-- The party and the task of a run. -/
def owner : Run S → Option (Graupel.Party × Task)
  | .none => none
  | .sealed j U _ | .listed j U _ | .held j U .. => some (j, U)
  | .fixed j B | .ready j B _ => some (j, B.task)
/-- The member and the signing run of a try after step W1. -/
def signing : Try S → Option (At S × Content S)
  | .marked a W _ | .opened a W | .steered a W .. | .told a W .. | .locked a W .. => some (a, W)
  | _ => none
/-- The openers that a try was sent. -/
def steering : Try S → Option Seeds | .steered _ _ x _ | .told _ _ x _ | .locked _ _ x .. => some x | _ => none
structure Tracks (s : Watched) (m : Memory S) : Prop where
  fresh : ∀ n, m.next ≤ n → m.run n = .none ∧ ∀ i, m.tries n i = .new
  run : ∀ n u, owner (m.run n) = some u → s.run n = some u ∧ u.1 ∈ u.2.hon R
  reply : ∀ n j B x, m.run n = .ready j B x → s.reply n = x
  fixed : ∀ n i a c, m.tries n i = .fixed a c → a.i = i ∧ ∃ U, owner (m.run n) = some (a.party, U)
  wave : ∀ n i a W, signing (m.tries n i) = some (a, W) →
    s.signing n i = some (a.party, waveOf N W) ∧ a.i = i ∧ (a.party, W) ∈ m.log ∧ i ∈ W.tries
  marked : ∀ n i a W msg, m.tries n i = .marked a W msg → W.mu = μ msg
  seeds : ∀ n i x, steering (m.tries n i) = some x → s.seeds n i = x
  logged : ∀ e ∈ m.log, e.1 ∈ e.2.task.hon R
  opened : s.opened = m.log.map fun e => (e.1, waveOf N e.2)
  closed : ∀ d ∈ s.closed, (d.2.2.2.1 d.2.2.2.2).isSome ∧ ∃ W, (d.1, W) ∈ m.log ∧ d.2.1 = waveOf N W ∧ d.2.2.2.2 ∈ W.tries
variable {R N μ} {s : Watched} {m m' : Memory S}
theorem tracks_start (e toward a b) : Tracks R N μ ⟨fun _ => none, a, fun _ _ => none, b, [], []⟩
    ⟨e, 0, fun _ => .none, toward, fun _ _ => .new, []⟩ :=
  ⟨fun _ _ => ⟨rfl, fun _ => rfl⟩, nofun, nofun, nofun, nofun, nofun, nofun, nofun, rfl, nofun⟩
theorem put_same (n i y) : (m.put n i y).tries n i = y := by simp only [Memory.put, update_self]
theorem put_ne {n i n' i'} (y) (h : ¬ (n' = n ∧ i' = i)) : (m.put n i y).tries n' i' = m.tries n' i' := by
  by_cases e : n' = n
  · subst e; simp only [Memory.put, update_self]; exact update_of_ne (fun e => h ⟨rfl, e⟩) ..
  · simp only [Memory.put, update_of_ne e]
/-- A run moves on, with the same party and task. -/
theorem Tracks.moved (h : Tracks R N μ s m) {n : ℕ} {y : Run S} (same : owner y = owner (m.run n)) (old : m.run n ≠ .none)
    {reply : ℕ → Totals} (off : ∀ k, k ≠ n → reply k = s.reply k) (at' : ∀ j B x, y = .ready j B x → reply n = x) :
    Tracks R N μ { s with reply := reply } { m with run := update m.run n y } := by
  have own (k) : owner (update m.run n y k) = owner (m.run k) := by
    by_cases e : k = n
    · subst e; rw [update_self, same]
    · rw [update_of_ne e]
  refine ⟨fun k hk => ⟨?_, (h.fresh k hk).2⟩, fun k u e => h.run k u (own k ▸ e), fun k j B x e => ?_,
    fun k i a c e => (h.fixed k i a c e).imp_right (.imp fun _ u => (own k).trans u), h.wave, h.marked, h.seeds, h.logged,
    h.opened, h.closed⟩
  · exact (update_of_ne (by rintro rfl; exact old (h.fresh _ hk).1) ..).trans (h.fresh k hk).1
  · dsimp only at e
    by_cases u : k = n
    · subst u; rw [update_self] at e; exact at' j B x e
    · rw [update_of_ne u] at e; exact (off k u).trans (h.reply k j B x e)
/-- One try moves on. -/
theorem Tracks.put (h : Tracks R N μ s m) {n : ℕ} {i : Fin 56} {y : Try S} (lt : n < m.next)
    (fixed : ∀ a c, y = .fixed a c → a.i = i ∧ ∃ U, owner (m.run n) = some (a.party, U))
    (wave : ∀ u, signing y = some u → signing (m.tries n i) = some u) (marked : ∀ a W msg, y ≠ .marked a W msg)
    {seeds : ℕ → Fin 56 → Seeds} (off : ∀ n' i', ¬ (n' = n ∧ i' = i) → seeds n' i' = s.seeds n' i')
    (at' : ∀ x, steering y = some x → seeds n i = x) : Tracks R N μ { s with seeds := seeds } (m.put n i y) := by
  refine ⟨fun k hk => ⟨(h.fresh k hk).1, fun j => (put_ne y fun e => ?_).trans ((h.fresh k hk).2 j)⟩, h.run, h.reply,
    fun k j a c e => ?_, fun k j a W e => ?_, fun k j a W msg e => ?_, fun k j x e => ?_, h.logged, h.opened, h.closed⟩
  · exact absurd (e.1 ▸ hk :) (Nat.not_le.2 lt)
  all_goals
    by_cases u : k = n ∧ j = i
    on_goal 1 => obtain ⟨rfl, rfl⟩ := u; rw [put_same] at e
    on_goal 2 => rw [put_ne y u] at e
  exacts [fixed a c e, h.fixed k j a c e, h.wave _ _ a W (wave _ e), h.wave k j a W e, (marked _ _ _ e).elim,
    h.marked k j a W msg e, at' x e, (off k j u).trans (h.seeds k j x e)]
theorem Tracks.lt (h : Tracks R N μ s m) {n i} (u : m.tries n i ≠ .new) : n < m.next :=
  Nat.not_le.1 fun v => u ((h.fresh n v).2 i)
theorem tracks_next {x : Call C S} {r : x.Reply} (h : Tracks R N μ s m) (step : Step R N μ x m r m') :
    Tracks R N μ (s.next μ x r) m' := by
  cases x with
  | ora z => exact (step : m' = m) ▸ h
  | pass y =>
    obtain ⟨e, rfl⟩ := step
    exact ⟨h.fresh, h.run, h.reply, h.fixed, h.wave, h.marked, h.seeds, h.logged, h.opened, h.closed⟩
  | b1 j U u =>
    obtain ⟨rfl, rfl⟩ | ⟨hon, c, rfl, rfl⟩ := step
    · exact h
    have new := h.fresh _ le_rfl
    refine ⟨fun k hk => ⟨(update_of_ne (by dsimp only at hk; omega) ..).trans (h.fresh k (by dsimp only at hk; omega)).1,
      (h.fresh k (by dsimp only at hk; omega)).2⟩, fun k v e => ?_, fun k j B y e => ?_, fun k i a c e => ?_, h.wave, h.marked,
      h.seeds, h.logged, h.opened, h.closed⟩
    all_goals by_cases w : k = m.next
    · subst w; dsimp only at e; rw [update_self] at e; cases e; exact ⟨update_self .., hon⟩
    · dsimp only at e; rw [update_of_ne w] at e; exact ⟨(update_of_ne w ..).trans (h.run k v e).1, (h.run k v e).2⟩
    · subst w; dsimp only at e; rw [update_self] at e; cases e
    · dsimp only at e; rw [update_of_ne w] at e; exact h.reply k j B y e
    · subst w; cases (new.2 i).symm.trans e
    · dsimp only; rw [update_of_ne w]; exact h.fixed k i a c e
  | b2 n L =>
    obtain rfl | ⟨j, U, c, e, rfl⟩ := step
    exacts [h, h.moved (by rw [e]; rfl) (by rw [e]; nofun) (fun _ _ => rfl) nofun]
  | b3 n y =>
    obtain rfl | ⟨j, U, L, tau, v, e, rfl⟩ := step
    exacts [h, h.moved (by rw [e]; rfl) (by rw [e]; nofun) (fun _ _ => rfl) nofun]
  | bind n k I =>
    obtain rfl | ⟨j, U, L, tau, v, B, e, rfl, rfl⟩ := step
    exacts [h, h.moved (by rw [e]; rfl) (by rw [e]; nofun) (fun _ _ => rfl) nofun]
  | b4 n i =>
    obtain rfl | ⟨j, B, a, c, e, -, rfl, rfl, rfl⟩ := step
    · exact h
    refine h.put (y := .fixed a c) (Nat.not_le.1 fun v => ?_) (fun _ _ u => ?_) nofun nofun (fun _ _ _ => rfl) nofun
    · cases (h.fresh n v).1.symm.trans e
    · cases u; exact ⟨rfl, _, by rw [e]; rfl⟩
  | ready n y =>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, j, B, e, rfl⟩ := step
    · exact h
    exact h.moved (by rw [e]; rfl) (by rw [e]; nofun) (fun _ u => update_of_ne u ..) fun _ _ _ u => by
      cases u; exact update_self ..
  | w1 n I D msg =>
    obtain ⟨rfl, rfl⟩ | ⟨j, B, y, e, all, rfl, rfl⟩ := step
    · exact h
    obtain ⟨run, hon⟩ := h.run n (j, B.task) (by rw [e]; rfl)
    have lt : n < m.next := Nat.not_le.1 fun v => by cases (h.fresh n v).1.symm.trans e
    let W : Content S := ⟨B, y, I, D, μ msg⟩
    have off {k} (w : k ≠ n) : (waved m n j W msg).tries k = m.tries k := update_of_ne w ..
    have inside {i} (w : i ∈ I) : ∃ a, (waved m n j W msg).tries n i = .marked a W msg ∧ a.i = i ∧ a.party = j := by
      obtain ⟨a, c, u⟩ := all i w
      obtain ⟨ai, U, o⟩ := h.fixed n i a c u
      rw [e] at o
      refine ⟨a, ?_, ai, (Prod.mk.inj (Option.some.inj o)).1.symm⟩
      simp only [waved, update_self, u]; exact if_pos w
    have out {i} (w : i ∉ I) : (waved m n j W msg).tries n i = m.tries n i := by
      simp only [waved, update_self]; split
      · next u => rw [u]; exact if_neg w
      · rfl
    have keep (k i) : (waved m n j W msg).tries k i = m.tries k i ∧ ¬ (k = n ∧ i ∈ I) ∨
        k = n ∧ i ∈ I ∧ ∃ a, (waved m n j W msg).tries k i = .marked a W msg ∧ a.i = i ∧ a.party = j := by
      by_cases w : k = n
      · subst w; by_cases w' : i ∈ I
        exacts [.inr ⟨rfl, w', inside w'⟩, .inl ⟨out w', fun z => w' z.2⟩]
      · exact .inl ⟨congrFun (off w) i, fun z => w z.1⟩
    simp only [Watched.next, run, Option.elim, h.reply n j B y e]
    refine ⟨fun k hk => ⟨(h.fresh k hk).1, fun i => (congrFun (off (by rintro rfl; exact Nat.not_le.2 lt hk)) i).trans
      ((h.fresh k hk).2 i)⟩, h.run, h.reply, fun k i a c u => ?_, fun k i a W' u => ?_, fun k i a W' msg' u => ?_,
      fun k i x u => ?_, fun d hd => ?_, congrArg (_ :: ·) h.opened, fun d hd => ?_⟩
    · obtain ⟨w, -⟩ | ⟨-, -, _, w, -⟩ := keep k i <;> rw [w] at u
      exacts [h.fixed k i a c u, nomatch u]
    · obtain ⟨w, z⟩ | ⟨rfl, z, _, w, ai, aj⟩ := keep k i <;> rw [w] at u
      · obtain ⟨p, q, t, v⟩ := h.wave k i a W' u
        refine ⟨Eq.trans ?_ p, q, List.mem_cons_of_mem _ t, v⟩
        by_cases o : k = n
        · subst o; dsimp only; rw [update_self]; exact if_neg fun v => z ⟨rfl, v⟩
        · dsimp only; rw [update_of_ne o]
      · cases u; subst aj
        refine ⟨?_, ai, List.mem_cons_self .., z⟩
        dsimp only; rw [update_self]; exact if_pos z
    · obtain ⟨w, -⟩ | ⟨-, -, _, w, -⟩ := keep k i <;> rw [w] at u
      · exact h.marked k i a W' msg' u
      · cases u; rfl
    · obtain ⟨w, -⟩ | ⟨-, -, _, w, -⟩ := keep k i <;> rw [w] at u
      exacts [h.seeds k i x u, nomatch u]
    · rcases List.mem_cons.1 hd with rfl | hd
      exacts [hon, h.logged d hd]
    · exact (h.closed d hd).imp_right (.imp fun _ u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩)
  | opens n i =>
    obtain rfl | ⟨a, W, msg, e, rfl⟩ := step
    exacts [h, h.put (y := .opened a W) (h.lt (by rw [e]; nofun)) nofun (fun _ u => by rw [e]; exact u) nofun (fun _ _ _ => rfl) nofun]
  | steer n i y =>
    obtain ⟨rfl, rfl⟩ | ⟨a, W, o, e, rfl, rfl⟩ := step
    · exact h
    rcases o with _ | o
    · exact h.put (y := .over) (h.lt (by rw [e]; nofun)) nofun nofun nofun (fun _ _ _ => rfl) nofun
    refine h.put (y := .steered a W y o) (h.lt (by rw [e]; nofun)) nofun (fun _ u => by rw [e]; exact u) nofun
      (fun n' i' u => ?_) fun _ u => ?_
    · by_cases w : n' = n
      · subst w; rw [update_self]; exact update_of_ne (fun v => u ⟨rfl, v⟩) ..
      · rw [update_of_ne w]
    · cases u; rw [update_self, update_self]
  | tell n i =>
    obtain rfl | ⟨a, W, y, o, e, rfl⟩ := step
    exacts [h, h.put (y := .told a W y o) (h.lt (by rw [e]; nofun)) nofun (fun _ u => by rw [e]; exact u) nofun
      (fun _ _ _ => rfl) fun x u => h.seeds n i x (by rw [e]; exact u)]
  | close n i ls =>
    obtain ⟨rfl, rfl, -⟩ | ⟨a, W, y, o, l', e, v, w, rfl⟩ := step
    · exact h
    obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 w
    have k := h.put (n := n) (i := i) (y := .locked a W y o ls) (seeds := s.seeds) (h.lt (by rw [e]; nofun)) nofun
      (fun _ u => by rw [e]; exact u) nofun (fun _ _ _ => rfl) fun x u => h.seeds n i x (by rw [e]; exact u)
    obtain ⟨p, -, t, z⟩ := h.wave n i a W (by rw [e]; rfl)
    refine ⟨k.fresh, k.run, k.reply, k.fixed, k.wave, k.marked, k.seeds, k.logged, k.opened, fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · rw [p] at hd; obtain rfl := List.mem_singleton.1 hd
      exact ⟨Option.isSome_iff_exists.2 ⟨l', v⟩, W, t, rfl, z⟩
    · exact h.closed d hd
  | respond n i y =>
    obtain ⟨rfl, rfl⟩ | ⟨a, W, y, o, ls, e, -, rfl⟩ := step
    exacts [h, h.put (y := .over) (h.lt (by rw [e]; nofun)) nofun nofun nofun (fun _ _ _ => rfl) nofun]
/-- The lock that a close of a told try adds. -/
theorem Tracks.closes (h : Tracks R N μ s m) {n i a W x o} (e : m.tries n i = .told a W x o) (ls : Ls) :
    ((s.signing n i).toList.map fun e => (e.1, e.2, s.seeds n i, ls, i)) = [(a.party, waveOf N W, x, ls, i)] := by
  rw [(h.wave n i a W (by rw [e]; rfl)).1, h.seeds n i x (by rw [e]; rfl)]; rfl
end Graupel.Proof.Two.Whole.Wide.Tokens
