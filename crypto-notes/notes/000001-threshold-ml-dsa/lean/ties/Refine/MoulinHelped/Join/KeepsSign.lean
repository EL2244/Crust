import Refine.MoulinHelped.Join.KeepsStep
import Refine.MoulinHelped.Join.OnlineState
open MoulinHelped
/-! # The start of an online phase keeps the tie -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

theorem part_short {y : Bytes} (i : ℕ) : (part y i).length ≤ y.length := by
  unfold part
  rcases e : decodeParts y with _ | l
  · simp
  rcases u : l[i]? with _ | x <;> simp only [Option.getD_some, List.getD_eq_getElem?_getD, u]
  · simp
  · rw [← Byte.decode_sound _ _ e]; exact Byte.length_lt_of_mem (List.mem_of_getElem? u)
/-- The task of a ready batch is on the key of the session's share, among the holders, with the signers that the task names. -/
theorem TaskTie.ready {e : Session G} {l} (h : TaskTie w s e l) (nk : ¬ Keying e.task) (k0 : l.task.slots = 0) :
    (l.task.signers = World.keepers e ∧ l.task.parties = holdersOf e.party e.task) ∧ ∃ z ∈ e.base, ∃ key S K, KeyOf w s z key ∧ l.task = .batch S key K := by
  have := h.2
  revert this
  rcases e.base with _ | z
  · exact fun a => absurd (.inl a.2) nk
  rintro ⟨key, a, ⟨_, _, -, b⟩ | ⟨S, K, b, -, -, d, -⟩⟩
  · exact absurd (.inr b) nk
  rcases b with b | b
  · exact ⟨⟨b ▸ d.1, (Task.holders_plain k0).symm.trans (b ▸ d.2)⟩, z, rfl, key, S, K, a, b⟩
  · refine ⟨⟨by rw [b.1, Task.after_keepers]; exact d.1, by rw [b.1, Task.after_old]; exact d.2⟩, z, rfl, key, ?_⟩
    rw [b.1]; rcases K with ⟨_, _ | _, _, _⟩ <;> exact ⟨_, _, a, rfl⟩
/-- The state of the game after the start of an online phase of either kind. -/
theorem online_opened {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch} (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes}
    {kind : Fin 256} (hW : OnlineOk s H pool data ts msg kind) (hk : kind = 1 ∧ H.l.party ∈ H.l.task.signers ∨ kind = 2) (hbatch : ∃ S key K, H.l.task = .batch S key K)
    (hold : H.l.party ∈ H.l.task.parties) (h3 : 3 ≤ H.l.n) (low : ∀ τ, pool.image τ ≠ none → τ < H.l.task.attempts) (f : Feed) {l e a} (hl : s.1.1.links[c]? = some l) (hat : l.runBelow = .inr e) (ha : s.1.2.2.2.runs[e]? = some a) :
    let z := s.1.2.2.2; let dg : Transcript G := ⟨a.transcript.task, { request := (ts, msg), fast := kind = 1 } :: a.transcript.past⟩
    ∃ l' log wait tags side, (l'.party = l.party ∧ l'.task = l.task ∧ l'.parts = l.parts ∧ l'.sid = l.sid ∧ l'.n = l.n ∧ l'.attempts = ts.length ∧ l'.runBelow = .inr z.runs.length) ∧
      (∀ g ∈ wait, ∀ r v, Cored.Pools X a.transcript.task (g r v)) ∧ (∀ τ ∈ tags, τ ∈ z.tags ∨ τ.1 = a.party ∧ τ.2.1 = dg) ∧
      (∀ i < z.runs.length, side.waits.lookup i = z.fast.waits.lookup i) ∧ (side.marks = z.fast.marks ∨ ∃ y, side.marks = ((a.party, dg), y) :: z.fast.marks) ∧
      (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f).2 = (({ s.1.1 with links := s.1.1.links ++ [l'] }, (s.1.2.2.1, { z with
        attemptsSpent := z.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0
        sessions := (pool.key.keyNo, dg, msg, Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)) :: z.sessions
        runs := z.runs.set e { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } ++
          [⟨a.party, dg, a.own, log, wait, none⟩]
        tags := tags, fast := side }), s.2), f) := by
  intro z dg
  rcases hk with ⟨rfl, hj⟩ | rfl
  · obtain ⟨l₁, e₁, a₁, l', log, kf, y, q1, q2, q3, q4, q5⟩ := brief_state k X ch hR hW hbatch hj h3 low f
    cases hl.symm.trans q1; cases hat.symm.trans q2; cases ha.symm.trans q3
    exact ⟨l', log, none, z.tags, _, q4, nofun, fun _ h => .inl h, fun i hi => List.lookup_cons_ne' hi.ne, .inr ⟨y, rfl⟩, q5⟩
  · obtain ⟨l₁, e₁, a₁, Kw, q1, q2, q3, -, -, -, -, q5⟩ := online_state k X ch hR hW hbatch hold f
    cases hl.symm.trans q1; cases hat.symm.trans q2; cases ha.symm.trans q3
    refine ⟨onlineOpen X l z.runs.length ts msg, [({ echo := a.transcript.task.parties }, {})],
      some fun r l => Kw (Tables.valueOf X.ora (digest MoulinHelped.hash (pool.key.pk pool.A) msg)) r l >>= onlineFin, (a.party, dg, ({} : Message G).entry) :: z.tags, z.fast,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rintro _ ⟨⟩ r l; exact Cored.pools_bind _ _ fun _ => Cored.pools_none _ _,
      fun τ h => (List.mem_cons.1 h).elim (fun v => .inr (v ▸ ⟨rfl, rfl⟩)) .inl, fun _ _ => rfl, .inl rfl, q5.trans ?_⟩
    simp only [onlineSettled, onlineState]
    rw [List.set_append_right _ _ (by simp [z]), List.length_set, Nat.sub_self, List.set_cons_zero]; rfl
variable {c : ℕ} {request : Bytes}
theorem sign_held (h : ¬ (request.length < 2 ^ 60 ∧ ¬ t.2[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255])) (f : Feed) :
    relayAt k X ch (.sign c request) t s f = ((none, t), s, f) := by
  unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at h ⊢; rw [if_neg h]; rfl
theorem sign_sent (h : request.length < 2 ^ 60 ∧ ¬ t.2[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255]) (f : Feed) : relayAt k X ch (.sign c request) t s f =
    (let g := wireAt k X ch (.sign c request) (hedged s 3).1.1 ((hedged s 3).1.2.2, (hedged s 3).2) f
     ((g.1, t.1, if g.1.isSome then t.2 ++ (t.2[c]?.map ({ · with online := true, replies := 0, request := request })).toList else t.2), joined g.2.1, g.2.2)) := by
  unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at h ⊢; rw [if_pos h]; rfl
/-- What the move on a request must give. -/
abbrev Signed (k : Kit G) (X : Tables) (Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop) (Signs : Phases G) (n : ℕ) (t : Count × List (Seen G)) (s : OnState G) (ch : Pick) (u : Fin 2 → Fin 64 → Fin 256)
    (c : ℕ) (request : Bytes) (z : Option Bytes × World G) : Prop := let y := relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩
  z.1 = y.1.1 ∧ Tied k X Ready Signs (n + 1) z.2 y.1.2 y.2.1
theorem sign_refused (T : Tied k X Ready Signs n w t s) (h : ∀ l e a pool, s.1.1.links[c]? = some l → l.runBelow = .inr e → s.1.2.2.2.runs[e]? = some a →
    a.result = some (some pool) → a.party = l.party ∧ a.transcript.task = l.task ∧ ¬ OnlinePasses { l := l } pool request) : Signed k X Ready Signs n t s ch u c request (none, w) := by
  unfold Signed
  by_cases d : request.length < 2 ^ 60 ∧ ¬ t.2[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255]
  swap
  · rw [sign_held d]; exact ⟨rfl, T.more⟩
  · rw [sign_sent d, wire_online_refused k X ch (hedged s 3).1.1 ((hedged s 3).1.2.2, (hedged s 3).2) _ h]
    exact ⟨rfl, (T.hedged 3).more⟩
/-- A request on a ready batch, for either kind of phase: At reads the phase, and f names its state. -/
theorem signed_ready (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (hn : s.1.2.2.2.attemptsSpent + min 256 (part request 1).length ≤ G.maxAttempts) (short : request.length < 2 ^ 60) {party task base id b}
    (he : w.sessions[c]? = some ⟨party, task, base, .ready b, id⟩) {σ : Type} {At : Here G → OutputShares → ReadyBatch → σ → Stage G (Last Bool) → Prop} (f : σ → Stands)
    (hf : ∀ x, (∃ z, f x = .signs c z) ∨ ∃ z, f x = .briefs c z)
    (stand : ∀ x w' s' j e' r', e'.stands = f x → PhaseTie X w' s' Ready Signs At j e' r' c x → StandTie k X w' s' Ready Signs j e' r')
    {call : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort × moulin_helped.deposit.Ready)} {Q : Here G → Prop}
    (gone : Signs.erased b → WP.spec call fun r => r = (.Err .Task, b))
    (claim : ∀ H keep p, Ready b H keep p → WP.spec call fun r => if Q H then
      Starts (At H keep p) (next X ((onlineRun X.K keep p request).run H).run (lineOf k w party 3 u)) r.1 ∧
        (if r.1 matches .Ok _ then Ready r.2 H keep (spent p request) else r.2 = b) else r = (.Err .Task, b))
    (hQ : ∀ H p, (Q H → (part request 2).take 1 ≠ [255]) ∧ (H.l.party = party →
      H.l.task.signers = World.keepers ⟨party, task, base, .ready b, id⟩ → OnlinePasses H p request → (part request 2).take 1 ≠ [255] → Q H)) :
    Signed k X Ready Signs n t s ch u c request (w.after call fun
      | (.Ok (x, m), b') => (some (bytes m.val), { w.put c ⟨party, task, base, .ready b, id⟩ (.ready b') with
          sessions := (w.put c ⟨party, task, base, .ready b, id⟩ (.ready b')).sessions ++ [⟨party, task, base, f x, id⟩]
          signed := (⟨party, task, base, .ready b, id⟩, request) :: w.signed })
      | (.Err a, b') => (heard a, w.put c ⟨party, task, base, .ready b, id⟩ (.ready b'))) := by
  have lt := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨r, hr⟩ : ∃ r, t.2[c]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ lt)⟩
  obtain ⟨p1, p2, p3, p4, nk, ni, S⟩ := T.sessions c _ r he hr
  obtain ⟨off, root⟩ : r.online = false ∧ r.root = c := T.extra.placed c _ r he hr
  have still : w.put c ⟨party, task, base, .ready b, id⟩ (.ready b) = w := by unfold World.put; rw [set_same he]
  rcases S with ⟨d, er⟩ | ⟨live, H, keep, p, l, R, En, Cl, hl, LT, old, n3, lost⟩
  · obtain ⟨_, rfl, ev⟩ := w.after_spec (gone er) _
    rw [ev]; unfold Signed
    rw [sign_held fun c => c.2.1 (by simp [hr, d])]; exact ⟨rfl, by dsimp only; rw [still]; exact T.more⟩
  obtain ⟨⟨v, b'⟩, ev, -⟩ := WP.spec_imp_exists (claim H keep p R)
  subst ev
  rw [after_ok]
  simp only [WP.spec_ok] at claim gone
  obtain ⟨l₀, i, a, h1, hS, hSec, hat, ha, hseat, hkeep, htask, hkept, hok, h2, hmk, hbare, htaken, hround, k0, rid1, rid2, rid3⟩ := _root_.id En
  cases hl.symm.trans h1
  have tH : H.l.task = l.task := hS.t.symm
  have sH : H.l.party = party := hS.party.symm.trans LT.party
  by_cases A : OnlinePasses H p request ∧ (part request 2).take 1 ≠ [255]
  swap
  · obtain ⟨rfl, rfl⟩ : v = .Err .Task ∧ b' = b := by
      have := claim H keep p R
      split at this
      · rw [online_fails fun z => A ⟨z, (hQ H p).1 ‹_›⟩] at this
        obtain ⟨⟨ab, rfl, rfl⟩, z⟩ := this
        exact ⟨rfl, z⟩
      · exact Prod.mk.inj this
    show Signed _ _ _ _ _ _ _ _ _ _ _ (none, _)
    rw [still]
    by_cases mark : (part request 2).take 1 = [255]
    · unfold Signed; rw [sign_held fun c => c.2.2 mark]; exact ⟨rfl, T.more⟩
    refine sign_refused T fun l' i' a' pool a1 a2 a3 a4 => ?_
    cases hl.symm.trans a1; cases hat.symm.trans a2; cases ha.symm.trans a3; cases hkept.symm.trans a4
    refine ⟨hseat.trans hS.party.symm, htask.trans tH, fun ⟨sid, ts, msg, kind, z1, z2, z3⟩ => A ⟨⟨sid, ts, msg, kind, z1, z2.trans hS.rid, ?_⟩, mark⟩⟩
    rw [tH, ← hS.party]; exact z3
  obtain ⟨A, mark⟩ := A
  obtain ⟨st1, st2⟩ := (if_pos ((hQ H p).2 sH (tH ▸ (LT.task.ready nk (hS.t ▸ k0)).1.1) A mark)).mp (claim H keep p R)
  obtain ⟨⟨hkp, hold⟩, z, hz, key, S, K, kz, ht⟩ := LT.task.ready nk (hS.t ▸ k0)
  have attempts : H.l.task.attempts ≠ 0 := tH ▸ (LT.task.batch nk).1
  obtain ⟨m, g', L, eq, RU⟩ := online_waits (X := X) (keep := keep) ⟨E.laid.ok, tH ▸ hok, E.bits⟩ k0 attempts (by rw [tH, sH]; exact old) (hS.n ▸ n3)
    (fun τ v => (E.online.low b H keep p R τ v).1) A (lineOf k w party 3 u)
  obtain ⟨sid, ts, msg, kind, hd, z1, z2, zk, z3, z4, z5, z6⟩ := A
  have T₁ := T.hedged 3
  have l0 : l.attempts = 0 := by by_contra v; exact nomatch off.symm.trans (LT.online.2 v)
  have hW : OnlineOk (hedged s 3) H p request (ts.tail.map (·.val)) msg kind := ⟨sid, ts, hd, z1, z2, rfl, ⟨z3, hS.attempts ▸ l0⟩, z4, z5, by
    have len := (mem_Icc.1 z3).2
    rw [part, hd] at hn; simp only [List.length_map, List.length_tail, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero] at len hn ⊢
    show s.1.2.2.2.attemptsSpent + _ ≤ _; split <;> omega⟩
  have En₁ : EndedL (hedged s 3) c H keep (some p) :=
    ⟨l, i, a, hl, hS, ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, hat, ha, hseat, hkeep, htask, hkept, hok, h2, hmk,
      hbare, htaken, hround, k0, rid1, rid2, rid3⟩
  have kd : kind = 1 ∧ H.l.party ∈ H.l.task.signers ∨ kind = 2 := zk.imp_left fun v => ⟨v, z6 v⟩
  have AG := online_joined k X ch En₁ hW kd ⟨S, key, K, tH.trans ht⟩ (by rw [tH, sH]; exact old) (hS.n ▸ n3) (fun τ v => (E.online.low b H keep p R τ v).2) (lineOf k w party 3 u).host ⟨List.ofFn u, 0⟩
    (by rw [sH]; exact host_line T party 3 0)
  obtain ⟨l', log, wait, tags, side, ⟨f1, f2, f3, f4, f5, f6, f7⟩, pools, tg, waits, marks, state⟩ := online_opened (k := k) (X := X) (ch := ch) En₁ hW kd
    ⟨S, key, K, tH.trans ht⟩ (by rw [tH, sH]; exact old) (hS.n ▸ n3) (fun τ v => (E.online.low b H keep p R τ v).2) ⟨List.ofFn u, 0⟩ hl hat ha
  have FR := wire_framed k X ch T₁.well.apart T₁.well.names (.sign c request) ⟨List.ofFn u, 0⟩
  have CB := coreBare_wire k X ch T₁.well.bare (.sign c request) ⟨List.ofFn u, 0⟩
  unfold Signed
  rw [sign_sent ⟨short, by simp [hr, live], mark⟩]
  rw [← E.kem] at AG
  change Agree k _ _ _ _ _ (next X _ (lineOf k w party 3 u)) at AG
  generalize wireAt k X ch (.sign c request) _ _ _ = g at AG state FR CB
  obtain ⟨y, g⟩ := g
  dsimp only at state; subst state
  rw [eq] at AG st1
  obtain ⟨st, mv, rfl, bm, At'⟩ := st1
  obtain ⟨y1, p', rfl, J, -⟩ := AG
  dsimp only at y1; subst y1
  have ia := (List.getElem?_eq_some_iff.1 ha).1
  have fa := T.well.sound.late a (List.mem_of_getElem? ha)
  obtain ⟨S', K', pt, pA⟩ := fa.2.1 p hkept
  obtain rfl : key = p.key := by have := (ht.symm.trans (tH.symm.trans htask.symm)).trans pt; cases this; rfl
  set dg : Transcript G := ⟨a.transcript.task, { request := (ts.tail.map (·.val), msg), fast := kind = 1 } :: a.transcript.past⟩
  have sp : ({ p with image := fun τ => if τ ∈ ts.tail.map (·.val) then none else p.image τ } : ReadyBatch) = spent p request := by simp [spent, hd]
  have ne : ts.tail.map (·.val) ≠ [] := List.length_pos_iff.1 (mem_Icc.1 z3).1
  have opens : OpensOn dg request := ⟨_, rfl, ne, by
    rw [Cored.reply_one_cons _ _ rid3, rid1, show List.ofFn (fix 64 H.l.sid) = _ from ofFn_fix _ _ rid2, ← z1, ← z2, ← Byte.decode_sound _ _ hd]
    rcases zk with rfl | rfl <;> rfl⟩
  have parts : part request 0 = sid ∧ part request 1 = ts ∧ part request 2 = msg := by simp [part, hd]
  have idr : id = some (part request 0) := by rw [parts.1, z1, ← hS.rid]; exact LT.id (by omega)
  have unasked (x) (hx : x ∈ w.signed) (v : x.1.party = party) : x.2 ≠ request := fun q => by
    obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ ne
    exact z5 τ hτ (lost x hx v (q ▸ idr) τ (by rw [q, parts.2.1]; exact hτ))
  refine ⟨congrArg some bm, ?_⟩
  simp only [Option.isSome_some, if_true, hr, Option.map_some, Option.toList_some]
  set e : Session G := ⟨party, task, base, .ready b, id⟩
  set w' : World G := { w.put c e (.ready b') with
    sessions := (w.put c e (.ready b')).sessions ++ [⟨party, task, base, f st, id⟩], signed := (e, request) :: w.signed } with hw'
  have ses (j : ℕ) (x) (h : w'.sessions[j]? = some x) : j = c ∧ x = { e with stands := .ready b' } ∨ j = w.sessions.length ∧ x = { e with stands := f st } ∨
      j ≠ c ∧ w.sessions[j]? = some x := by
    simp only [hw', World.put, List.getElem?_append, List.length_set] at h
    split at h
    · by_cases v : c = j
      · subst v; exact .inl ⟨rfl, set_self he h⟩
      · exact .inr (.inr ⟨Ne.symm v, (List.getElem?_set_ne v).symm.trans h⟩)
    · obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 h
      exact .inr (.inl ⟨by simp at v; omega, by simp [e]⟩)
  have at_c : w'.sessions[c]? = some { e with stands := .ready b' } := by
    simp only [hw', World.put]; rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_self lt]
  have stay (j : ℕ) (x) (v : j ≠ c) (h : w.sessions[j]? = some x) : w'.sessions[j]? = some x := by
    simp only [hw', World.put]
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_set_ne (Ne.symm v), h]
  have nm : ¬ (f st).Making ∧ ∀ z, f st ≠ .ready z := by rcases hf st with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact ⟨_root_.id, nofun⟩
  have old' (j : ℕ) (x) (h : w'.sessions[j]? = some x) (mk : x.stands.Making) : w.sessions[j]? = some x := by
    rcases ses j x h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, v⟩
    exacts [mk.elim, (nm.1 mk).elim, v]
  have seen (j : ℕ) (x) (h : (t.2 ++ [{ r with online := true, replies := 0, request := request }])[j]? = some x) :
      j = w.sessions.length ∧ x = { r with online := true, replies := 0, request := request } ∨ t.2[j]? = some x := by
    rw [List.getElem?_append] at h
    split at h
    · exact .inr h
    · obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 h
      exact .inl ⟨by have := T.seen; simp at v; omega, by simp⟩
  have g : Grown Ready Signs t.2 (some c) w (hedged s 3) w' _ := ⟨FR.2.2, T₁.well.names, rfl, fun _ h => h, fun _ h => h, List.prefix_refl _,
    ⟨[], rfl, nofun, Nat.zero_le _⟩, fun j x bt _ hx hs => by
      by_cases v : j = c
      · subst v; cases he.symm.trans hx; cases hs
        refine ⟨_, at_c, b', rfl, fun er => (nomatch gone er), fun H' keep' p' R' => ⟨spent p' request, ?_, rfl, rfl, rfl⟩⟩
        have := claim H' keep' p' R'
        split at this
        exacts [this.2, nomatch this]
      · exact ⟨x, stay j x v hx, bt, hs, _root_.id, fun _ _ p h => ⟨p, h, rfl, rfl, rfl⟩⟩,
    fun x hx i' hi => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
      by_cases v : j = c
      · subst v; cases he.symm.trans hj; exact ⟨_, List.mem_of_getElem? at_c, rfl, hi⟩
      · exact ⟨x, List.mem_of_getElem? (stay j x v hj), rfl, hi⟩,
    fun x hx mk i' hi => let ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx; .inl ⟨x, List.mem_of_getElem? (old' j x hj mk), rfl, hi, mk⟩,
    fun j l₁ i₁ a₁ r₁ _ b1 b2 _ _ b3 b4 b5 => ⟨waits i₁ (List.getElem?_eq_some_iff.1 b3).1, by
      rcases marks with v | ⟨_, v⟩ <;> erw [v]
      refine List.lookup_cons_ne' fun q => ?_
      obtain ⟨q1, q2⟩ := Prod.mk.inj q
      obtain ⟨x, hx, v1, v2⟩ := T.extra.logged r₁ (List.mem_of_getElem? b1) b2
      exact unasked x hx (v1.trans (b4.symm.trans (q1.trans (hseat.trans sH)))) (v2.trans ((q2 ▸ b5).unique ⟨[], dg, rfl, nofun, opens⟩))⟩,
    fun x hx => (List.mem_cons.1 hx).symm.imp_right fun (v : x = (e, request)) j x' b₁ ne hx' q pp ii => ne (congrArg some
      (T.extra.sole j c x' e b₁ b hx' he q rfl (v ▸ pp :) (idr.trans (by rw [ii, v]))))⟩
  have lc : c < s.1.1.links.length := T.links ▸ lt
  have lk : (s.1.1.links ++ [l'])[c]? = some l := by rw [List.getElem?_append_left lc, hl]
  have made : (∃ x ∈ w'.sessions, x.party = party ∧ x.id = some (part request 0)) ∧ ∀ x ∈ w'.sessions, x.party = party → x.id = some (part request 0) → ¬ x.stands.Making :=
    ⟨⟨_, List.mem_of_getElem? at_c, rfl, idr⟩, fun x hx q1 q2 mk => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
      have hj₀ := old' j x hj mk
      cases T.distinct j c x e hj₀ he mk q1.symm (idr.trans q2.symm) (by rw [q2]; nofun)
      cases he.symm.trans hj₀; exact mk⟩
  refine T₁.next g ⟨FR.1, FR.2.1, CB, ⟨T.well.sound.plain, fun x hx => ?_⟩, T.well.barred, T.well.wirePk, T.well.safePk⟩ T.whole T.count T.committees T.once
    (fun _ h => .inl h) (by simp [joined, hedged, hw', World.put, T.links]) (by simp [hw', World.put, T.seen]) (fun j x y hx hy => ?_)
    (fun j j' x x' hx hx' mk pp ii ne => ?_) T.lengths (fun _ h => .inl h)
    (.cons ⟨parts.2.2.symm, by rw [show dg.task = l.task from htask.trans tH]; exact hkp, opens, made, z, hz, _, kz, rfl, by rw [← pA]⟩ (T₁.started.imp fun _ _ h => h.grow g))
    (fun τ h => (tg τ h).imp_right fun (v : τ.1 = a.party ∧ τ.2.1 = dg) => .inr ⟨_, List.mem_cons_self, (v.1.trans (hseat.trans sH)).symm, v.2 ▸ opens⟩)
    (List.subset_cons_self _ _) (fun _ h => h) (fun _ h => .inl h) (T.runs.trans (Nat.le_succ _)) T.led T.rings
    (by have := T.met; have := (mem_Icc.1 z3).2; show s.1.2.2.2.attemptsSpent + _ ≤ _; split <;> omega)
    ⟨fun j x y hx hy => ?_, fun j j' x x' b₁ b₂ hx hx' q q' pp ii => ?_, fun j j' x x' hx hx' q q' pp ii => ?_, fun x hx q => ?_, fun y hy => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact T.well.sound.late x hx
      · exact ⟨fa.1, by rintro _ ⟨⟩; exact ⟨S', K', pt, pA⟩, fa.2.2⟩
    · rw [List.mem_singleton.1 hx]
      obtain ⟨⟨n1, y, hy, n2, n3⟩, -⟩ := fa
      exact ⟨⟨nofun, y, hy, n2.trans (congrArg Broadcast.sid (Cored.reply_one_cons _ _ n1).symm), n3⟩, nofun, pools⟩
  · rcases ses j x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨v, hx⟩
    · rw [List.getElem?_append_left (T.seen ▸ lt), hr] at hy; cases hy
      refine .inr ⟨p1, p2, p3, p4, nk, ni, .inr ⟨live, H, keep, _, l, st2, ⟨l, i, { a with result := some (some (spent p request)) }, lk, hS, g.framed.secrets T₁.well.names hl
        ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, hat, ?_, hseat, hkeep, htask, rfl, hok, h2, hmk, hbare, htaken,
        hround, k0, rid1, rid2, rid3⟩, fun l' h => ?_, lk, ⟨LT.party, TaskTie.grow g (e := e) LT.task, LT.first, LT.id, LT.online, LT.replies, LT.late, LT.member⟩, old, n3,
        fun x hx q1 q2 τ hτ => ?_⟩⟩
      · rw [← sp]; exact (List.getElem?_append_left (by simpa [hedged] using ia)).trans (List.getElem?_set_self ia)
      · cases lk.symm.trans h; exact Cl _ hl
      · rw [← sp]
        show (if _ then _ else _) = _
        split
        · rfl
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [absurd (parts.2.1 ▸ hτ) ‹_›, lost x hx q1 q2 τ hτ]
    · rw [← T.seen, List.getElem?_concat_length] at hy; cases hy
      have nl : (s.1.1.links ++ [l'])[w.sessions.length]? = some l' := by rw [← T.links, List.getElem?_concat_length]
      have run {l₁ i₁ a₁} (v1 : (s.1.1.links ++ [l'])[w.sessions.length]? = some l₁) (v2 : l₁.runBelow = .inr i₁) (v3 : (s.1.2.2.2.runs.set i
          { a with result := some (some { p with image := fun τ => if τ ∈ ts.tail.map (·.val) then none else p.image τ }) } ++
            [(⟨a.party, dg, a.own, log, wait, none⟩ : OnlineRun G)])[i₁]? = some a₁) : a₁ = ⟨a.party, dg, a.own, log, wait, none⟩ := by
        cases nl.symm.trans v1; cases f7.symm.trans v2
        rw [List.getElem?_append_right (by simp [hedged])] at v3
        simpa [hedged] using v3.symm
      have tt := TaskTie.grow g (e := e) LT.task
      unfold TaskTie at tt; rw [← f2, ← f3, ← f5] at tt
      refine .inr ⟨p1, p2, p3, p4, stand st _ _ _ _ _ rfl ⟨nk, ni, _, at_c, b', rfl, .inr ⟨H, keep, p, _, _, At', st2, rfl, rfl, rfl,
        ⟨live, p', _, rfl, T.links ▸ J, fun l₁ i₁ a₁ v1 v2 v3 => by rw [run v1 v2 v3], nl, ⟨f1.trans LT.party, tt, f5 ▸ LT.first, f4 ▸ f5 ▸ LT.id,
          ⟨fun _ => f6 ▸ mt List.length_eq_zero_iff.1 ne, fun _ => rfl⟩, nofun, fun _ => ⟨f5 ▸ n3, nk⟩, f1 ▸ f2 ▸ LT.member⟩,
          fun l₁ i₁ a₁ v1 _ v2 v3 => by rw [run v1 v2 v3]; exact ⟨[], dg, rfl, nofun, opens⟩⟩, ?_⟩⟩⟩
      have home : H.l.task.f = G.f (G.committee r.party) := by
        rw [p1, tH, Task.f]; exact congrArg G.f (Finset.mem_filter.1 (hok.1 old)).2.symm
      rw [tH, hold, ← tH, home] at RU
      unfold Seen.calm Seen.rounds
      rw [show Seen.Fits _ = FitsAt (holdersOf party task) (G.f (G.committee r.party)) by unfold Seen.Fits FitsAt; simp only [p1, p2]; rfl]
      exact RU
    · rw [List.getElem?_append_left (T.seen ▸ (List.getElem?_eq_some_iff.1 hx).1)] at hy
      exact .inl ⟨fun z => v (Option.some.inj z).symm, hx, hy⟩
  · have hx₀ := old' j x hx mk
    have same (y) (h : y.party = party ∧ y.id = id) (v : x' = y) : j = c := (T.distinct j c x e hx₀ he mk (by rw [← pp, v]; exact h.1.symm)
      (by rw [← ii, v]; exact h.2.symm) ne).symm
    rcases ses j' x' hx' with ⟨rfl, v⟩ | ⟨-, v⟩ | ⟨-, v⟩
    · exact (same _ ⟨rfl, rfl⟩ v).symm
    · cases same _ ⟨rfl, rfl⟩ v; cases he.symm.trans hx₀; exact mk.elim
    · exact T.distinct j j' x x' hx₀ v mk pp ii ne
  · rcases ses j x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨v, hx⟩
    · rw [List.getElem?_append_left (T.seen ▸ lt), hr] at hy; cases hy; exact ⟨off, root⟩
    · rw [← T.seen, List.getElem?_concat_length] at hy; cases hy
      unfold Placed; rcases hf st with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact ⟨rfl, root⟩
    · rw [List.getElem?_append_left (T.seen ▸ (List.getElem?_eq_some_iff.1 hx).1)] at hy
      exact T.extra.placed j x y hx hy
  · have back (j : ℕ) (x : Session G) (z) (hx : w'.sessions[j]? = some x) (q : x.stands = .ready z) : ∃ (x₀ : Session G) (z₀ : _), w.sessions[j]? = some x₀ ∧ x₀.stands = .ready z₀ ∧
        x₀.party = x.party ∧ x₀.id = x.id := by
      rcases ses j x hx with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, v⟩
      exacts [⟨e, b, he, rfl, rfl, rfl⟩, absurd q (nm.2 z), ⟨x, z, v, q, rfl, rfl⟩]
    obtain ⟨x₀, _, a1, a2, a3, a4⟩ := back j x b₁ hx q
    obtain ⟨x₁, _, d1, d2, d3, d4⟩ := back j' x' b₂ hx' q'
    exact T.extra.sole j j' x₀ x₁ _ _ a1 d1 a2 d2 (d3.trans (pp.trans a3.symm)) (d4.trans (ii.trans a4.symm))
  · have no (j : ℕ) (x : Seen G) (h : t.2[j]? = some x) (q : x.online = true) (pp : x.party = r.party) : x.request ≠ request := fun v =>
      let ⟨y, hy, v1, v2⟩ := T.extra.logged x (List.mem_of_getElem? h) q; unasked y hy (v1.trans (pp.trans p1)) (v2.trans v)
    rcases seen j x hx with ⟨rfl, rfl⟩ | h <;> rcases seen j' x' hx' with ⟨v, rfl⟩ | h'
    exacts [v, absurd ii (no j' x' h' q' pp), absurd ii.symm (no j x h q pp.symm), T.extra.asked j j' x x' h h' q q' pp ii]
  · rcases List.mem_append.1 hx with m | m
    · obtain ⟨y, hy, v⟩ := T.extra.logged x m q; exact ⟨y, List.mem_cons_of_mem _ hy, v⟩
    · cases List.mem_singleton.1 m; exact ⟨_, List.mem_cons_self, p1.symm, rfl⟩
  · have keep' (y) (h : y ∈ s.1.2.2.2.fast.marks) := (T.extra.marks y h).imp_right (c := ∃ x ∈ w'.signed, x.1.party = y.1.1 ∧ OpensOn y.1.2 x.2)
      fun ⟨x, hx, v⟩ => ⟨x, List.mem_cons_of_mem (e, request) hx, v⟩
    rcases marks with v | ⟨_, v⟩ <;> erw [v] at hy
    · exact keep' y hy
    · exact (List.mem_cons.1 hy).elim (fun q => .inr ⟨_, List.mem_cons_self, q ▸ (hseat.trans sH).symm, q ▸ opens⟩) (keep' y)
theorem tied_sign' (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (c request) (hn : s.1.2.2.2.attemptsSpent + min 256 (part request 1).length ≤ G.maxAttempts) :
    Kept' k X Ready Signs n w t s ch u (.sign c request) := by
  show Signed k X Ready Signs n t s ch u c request (if request.length < 2 ^ 60 then w.sign X c request else (none, w))
  by_cases short : request.length < 2 ^ 60
  swap
  · rw [if_neg short]; unfold Signed; rw [sign_held fun c => short c.1]; exact ⟨rfl, T.more⟩
  rw [if_pos short]
  unfold World.sign
  rcases he : w.sessions[c]? with _ | e
  · exact sign_refused T fun l _ _ _ h => absurd (List.getElem?_eq_some_iff.1 h).1 (by rw [T.links]; exact not_lt.2 (List.getElem?_eq_none_iff.1 he))
  obtain ⟨r, hr⟩ : ∃ r, t.2[c]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ (List.getElem?_eq_some_iff.1 he).1)⟩
  obtain ⟨-, -, -, -, S⟩ := T.sessions c e r he hr
  have idle (h : r.dropped = true ∨ Unkept c s) : Signed k X Ready Signs n t s ch u c request (none, w) := by
    rcases h with h | h
    · unfold Signed; rw [sign_held fun c => c.2.1 (by simp [hr, h])]; exact ⟨rfl, T.more⟩
    · exact sign_refused T fun l i a pool a1 a2 a3 a4 => absurd ((h l i a a1 a2 a3).symm.trans a4) nofun
  have un {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {g} (F : Tracks X w s ready c e r g) : r.dropped = true ∨ Unkept c s := by
    cases g
    exacts [let ⟨_, _, _, _, _, U, _⟩ := F; .inr U, let ⟨_, _, _, _, _, U, _⟩ := F; .inr U, F.imp_right (·.2)]
  have wave {σ : Type} {At : Here G → OutputShares → ReadyBatch → σ → Stage G (Last Bool) → Prop} {b st} (S : PhaseTie X w s Ready Signs At c e r b st) :
      r.dropped = true ∨ Unkept c s := by
    obtain ⟨-, -, _, -, _, -, ⟨d, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, F, -⟩⟩ := S
    exacts [.inl d, un F]
  obtain ⟨party, task, base, stands, id⟩ := e
  unfold StandTie at S
  rcases stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | ⟨b, st⟩ | _ <;> dsimp only at S ⊢
  · obtain ⟨-, _, _, -, -, -, F⟩ := S; exact idle (un F)
  · obtain ⟨-, -, _, _, -, -, -, F⟩ := S; exact idle (un F)
  · obtain ⟨-, -, _, _, -, -, F, -⟩ := S; exact idle (un F)
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact idle (un F)
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact idle (un F)
  rotate_left
  · exact idle (wave S)
  · exact idle (wave S)
  · exact idle (S.imp_right (·.2))
  have mshort : (part request 2).length < 2 ^ 60 := (part_short 2).trans_lt short
  have l1 : (slice request).val.length < 2 ^ 60 := by rw [← bytes_length, bytes_of_slice E.bits short]; exact short
  have l2 : (slice (part request 2)).val.length < 2 ^ 60 := by rw [← bytes_length, bytes_of_slice E.bits mshort]; exact mshort
  split
  · rename_i kd
    refine signed_ready E T hn short he (.briefs c) (fun _ => .inr ⟨_, rfl⟩) (fun x w' s' j e' r' v h => by unfold StandTie; rw [v]; exact h)
      (Q := fun H => Named request (part request 2) 1 ∧ H.l.party ∈ H.l.task.signers) (fun er => (E.online.erased b er).2.1 _ _ l1 l2) (fun H keep p R => ?_)
      fun H p => ⟨fun q => q.1.2.2, fun _ _ ⟨_, _, _, kind, hd, z⟩ m => ⟨⟨rfl, kd, m⟩, z.2.2.2.2.2.2 (by simpa [part, hd] using kd)⟩⟩
    have := E.online.short b H keep p _ _ (lineOf k w party 3 u) R ⟨rfl, rfl, nofun, rfl, nofun⟩ l1 l2
    rw [bytes_of_slice E.bits short, bytes_of_slice E.bits mshort] at this
    exact WP.spec_mono this fun ⟨v, _⟩ h => by cases v <;> split <;> rename_i q <;> first | exact (if_pos q).mp h | exact (if_neg q).mp h
  · rename_i kd
    refine signed_ready E T hn short he (.signs c) (fun _ => .inl ⟨_, rfl⟩) (fun x w' s' j e' r' v h => by unfold StandTie; rw [v]; exact h)
      (Q := fun H => Named request (part request 2) 2 ∧
        (decide (party ∈ World.keepers ⟨party, task, base, .ready b, id⟩) ↔ H.l.party ∈ H.l.task.signers))
      (fun er => (E.online.erased b er).1 _ _ _ l1 l2) (fun H keep p R => ?_)
      fun H p => ⟨fun q => q.1.2.2, fun e1 e2 ⟨_, _, _, kind, hd, z⟩ m => ⟨⟨rfl, ?_, m⟩, by rw [e1, e2, decide_eq_true_iff]⟩⟩
    · have := E.online.long b H keep p _ _ (lineOf k w party 3 u) (decide (party ∈ World.keepers ⟨party, task, base, .ready b, id⟩)) R ⟨rfl, rfl, nofun, rfl, nofun⟩ l1 l2
      rw [bytes_of_slice E.bits short, bytes_of_slice E.bits mshort] at this
      exact WP.spec_mono this fun ⟨v, _⟩ h => by cases v <;> split <;> rename_i q <;> first | exact (if_pos q).mp h | exact (if_neg q).mp h
    · have : part request 3 = [kind] := by simp [part, hd]
      rcases z.2.2.1 with rfl | rfl
      exacts [absurd this kd, this]
theorem tied_sign (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (hn : n < M) (c request) :
    Kept' k X Ready Signs n w t s ch u (.sign c request) := tied_sign' E T c request (by have := T.met; have := E.reach.2.2.2; omega)
end Refine.Helped
