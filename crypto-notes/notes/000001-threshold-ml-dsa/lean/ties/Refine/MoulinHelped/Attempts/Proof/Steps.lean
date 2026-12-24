import Refine.MoulinHelped.Attempts.Proof.Signed
import Refine.MoulinHelped.Join.Top
open MoulinHelped
/-! # What a move of the relay adds to the counts of the game on bytes -/
noncomputable section
namespace Refine.Helped.Attempts
open Rust hiding le
open Refine.MoulinHelped.Attempts Refine.Helped.Msg Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick}

/-- The game holds at most a more runs before the commit point, and the same count of attempts. -/
def Adds (a : ℕ) (s s' : OnState G) : Prop :=
  s'.1.2.2.1.runs.length ≤ s.1.2.2.1.runs.length + a ∧ s'.1.2.2.2.attemptsSpent = s.1.2.2.2.attemptsSpent
theorem Adds.refl (a) (s : OnState G) : Adds a s s := ⟨Nat.le_add_right .., rfl⟩

/-- A start that the steps refuse leaves the state. -/
theorem start_quiet {v : Wires G} {b : Cored.Under G} {f : Feed} {j data parts t₀ keys} (e : testsOf X v j data = some (parts, t₀, keys))
    (h : ¬ (t₀.Ok ∧ j ∈ (t₀.parties ∪ t₀.receivers) \ G.corrupt ∧ b.1.1.runs.length < G.maxRuns ∧ (b.1.2.share t₀ j).isSome ∧
      (t₀.IsLeader j → b.1.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t₀.cap.1) < t₀.cap.2))) :
    wireAt k X ch (.start j data) v b f = (none, (v, b), f) := by
  show (let y := runW k X ch (MoulinHelped.startRun k j data) v b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) = _
  rw [opening_eq, runW_bind, runW_get]; dsimp only
  rw [open_tests, e]
  dsimp only
  unfold openRest
  rw [runW_bind, runW_count]; dsimp only
  have u : vaultAt k X ch (.start j t₀) b f = (.quiet, b, f) := by
    obtain ⟨⟨z, st⟩, sb⟩ := b
    have e : coreAt X ch (.move (.start j t₀)) (z, st) f = (.quiet, (z, st), f) := by
      have a : (MoulinHelped.answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t₀) z).run st = (pure ((.quiet, z), st) : Box.X _) := by
        simp only [MoulinHelped.answer, mode, StateT.run_bind]
        show (pure ((st.share t₀ j).isSome, st) >>= _ : Box.X _) = _
        rw [LawfulMonad.pure_bind]
        simp only
        rw [if_neg h]; rfl
      unfold coreAt
      simp only [StepCall.answer, host, a]
      rfl
    unfold vaultAt
    simp only [Vault.answer, bare]
    show (let w := coreAt X ch (.move (.start j t₀)) (z, st) f; (w.1, (w.2.1, sb), w.2.2)) = _
    rw [e]
  rw [runW_bind, runW_down, u]; rfl
theorem adds_start (T : Tied k X Ready Signs n w t s) (j task f) : Adds 1 s (relayAt k X ch (.start j task) t s f).2.1 := by
  by_cases ad : w.count.Admits k j task
  swap
  · have e : relayAt k X ch (.start j task) t s f = ((none, t), s, f) := by
      obtain ⟨a, b⟩ := t
      obtain rfl : a = w.count := T.count
      unfold relayAt; simp only [relayed, if_neg ad]; rfl
    rw [e]; exact .refl ..
  rw [relay_start T ad]
  rcases e : testsOf X s.1.1 j task with _ | ⟨parts, t₀, keys⟩
  · rw [wire_start_refused k X ch _ _ _ fun _ _ _ h => by rw [e] at h; cases h]; exact .refl ..
  by_cases c : t₀.Ok ∧ j ∈ (t₀.parties ∪ t₀.receivers) \ G.corrupt ∧ s.1.2.2.1.runs.length < G.maxRuns ∧ (s.1.2.2.2.share t₀ j).isSome ∧
      (t₀.IsLeader j → s.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t₀.cap.1) < t₀.cap.2)
  · obtain ⟨⟨b1, -⟩, -⟩ := start_state (k := k) (ch := ch) (b := (s.1.2.2, (hedged s (firstCall task)).2)) (f := f) e c
    exact ⟨(congrArg (·.1.runs.length) b1).le.trans (by simp), congrArg (·.2.attemptsSpent) b1⟩
  · rw [start_quiet (b := (s.1.2.2, (hedged s (firstCall task)).2)) e c]; exact .refl ..
theorem adds_committee (ρ y f) : Adds 0 s (relayAt k X ch (.committee ρ y) t s f).2.1 := by
  by_cases hρ : (G.members ρ).Nonempty
  · have e : relayAt k X ch (.committee ρ y) t s f = (let g := wireAt k X ch (.committee ρ y) s.1.1 (s.1.2.2, s.2) f
        ((g.1, t), joined g.2.1, g.2.2)) := by
      unfold relayAt; simp only [relayed, if_pos hρ]; rfl
    rw [e, wire_committee]
    dsimp only
    split <;> exact .refl ..
  · have e : relayAt k X ch (.committee ρ y) t s f = ((none, t), s, f) := by
      unfold relayAt; simp only [relayed, if_neg hρ]; rfl
    rw [e]; exact .refl ..
theorem adds_reply (T : Tied k X Ready Signs n w t s) (c y f) : Adds 0 s (relayAt k X ch (.reply c y) t s f).2.1 := by
  rcases hr : t.2[c]? with _ | r
  · have e : relayAt k X ch (.reply c y) t s f = ((none, t), s, f) := by
      obtain ⟨a, b⟩ := t
      unfold relayAt; simp only [relayed] at hr ⊢; simp only [hr]; rfl
    rw [e]; exact .refl ..
  by_cases h : y.length < 2 ^ 60 ∧ ¬ r.dropped
  swap
  · have e : relayAt k X ch (.reply c y) t s f = ((none, t), s, f) := by
      obtain ⟨a, b⟩ := t
      unfold relayAt; simp only [relayed] at hr ⊢; simp only [hr, if_neg h]; rfl
    rw [e]; exact .refl ..
  rw [relay_reply hr h]
  split
  · exact .refl ..
  have B := (T.hedged 3).well.bare
  exact ⟨(wire_reply_below k X ch B c _ _ f).1.le, (wire_reply_keeps k X ch B c _ _ f).2.2.1⟩
theorem adds_stop (c f) : Adds 0 s (relayAt k X ch (.stop c) t s f).2.1 := by
  cases d : t.2[c]?.any (·.dropped)
  · have e : relayAt k X ch (.stop c) t s f = (let g := wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f; ((g.1, t.1, t.2.modify c fun e => { e with dropped := e.online }), joined g.2.1, g.2.2)) := by
      unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at d ⊢; rw [if_neg (by simp [d])]; rfl
    rw [e]
    exact ⟨(by simpa [Cored.indexed] using congrArg List.length (stop_indexed (k := k) (X := X) (ch := ch) c s.1.1 (s.1.2.2, s.2) f) :
      (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).2.1.2.1.1.runs.length = _).le,
      congrArg (·.attemptsSpent) (wire_stop_state k X ch (s := s) c f).2.1⟩
  · have e : relayAt k X ch (.stop c) t s f = ((none, t), s, f) := by
      unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at d ⊢; rw [if_pos d]; rfl
    rw [e]; exact .refl ..
theorem adds_fn (g f) : Adds 0 s (relayAt k X ch (.fn g) t s f).2.1 := by
  have e : relayAt k X ch (.fn g) t s f = ((X.call g, t), s, f) := by
    show (let z := realAt k X ch (.fn g) s f; ((z.1, t), z.2)) = _
    rw [real_fn]
  rw [e]; exact .refl ..

/-- A request leaves the counts, or it opens a phase and adds the attempts that the code's phase counts. -/
theorem adds_sign (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (c request f) (hn : s.1.2.2.2.attemptsSpent + 256 ≤ G.maxAttempts) :
    let s' := (relayAt k X ch (.sign c request) t s f).2.1
    Adds 0 s s' ∨ s'.1.2.2.1.runs = s.1.2.2.1.runs ∧ s'.1.2.2.2.sessions.length = s.1.2.2.2.sessions.length + 1 ∧
      ∀ e, w.sessions[c]? = some e → s'.1.2.2.2.attemptsSpent = s.1.2.2.2.attemptsSpent + led (e, request) := by
  by_cases h : request.length < 2 ^ 60 ∧ ¬ t.2[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255]
  swap
  · rw [sign_held h]; exact .inl (.refl ..)
  rw [sign_sent h]
  by_cases A : ∃ l i a pool, s.1.1.links[c]? = some l ∧ l.runBelow = .inr i ∧ s.1.2.2.2.runs[i]? = some a ∧ a.result = some (some pool) ∧
      ¬ (a.party = l.party ∧ a.transcript.task = l.task ∧ ¬ OnlinePasses { l := l } pool request)
  swap
  · rw [wire_online_refused k X ch (hedged s 3).1.1 ((hedged s 3).1.2.2, (hedged s 3).2) _ fun l e a pool a1 a2 a3 a4 =>
      by_contra fun a5 => A ⟨l, e, a, pool, a1, a2, a3, a4, a5⟩]
    exact .inl (.refl ..)
  obtain ⟨l, i, a, pool, a1, a2, a3, a4, a5⟩ := A
  have lt : c < w.sessions.length := T.links ▸ (List.getElem?_eq_some_iff.1 a1).1
  obtain ⟨e, he⟩ : ∃ e, w.sessions[c]? = some e := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨r, hr⟩ : ∃ r, t.2[c]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ lt)⟩
  obtain ⟨-, -, -, -, S⟩ := T.sessions c e r he hr
  have idle (u : r.dropped = true ∨ Unkept c s) : False :=
    u.elim (fun u => h.2.1 (by simp [hr, u])) fun u => absurd ((u l i a a1 a2 a3).symm.trans a4) nofun
  have un {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {g} (F : Tracks X w s ready c e r g) : False := idle <| by
    cases g
    exacts [let ⟨_, _, _, _, _, U, _⟩ := F; .inr U, let ⟨_, _, _, _, _, U, _⟩ := F; .inr U, F.imp_right (·.2)]
  have wave {σ : Type} {At : Here G → OutputShares → ReadyBatch → σ → Stage G (Last Bool) → Prop} {b st} (S : PhaseTie X w s Ready Signs At c e r b st) :
      False := by
    obtain ⟨-, -, _, -, _, -, ⟨d, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, F, -⟩⟩ := S
    exacts [idle (.inl d), un F]
  obtain ⟨party, task, base, stands, id⟩ := e
  unfold StandTie at S
  rcases stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | ⟨b, st⟩ | _ <;> dsimp only at S
  · obtain ⟨-, _, _, -, -, -, F⟩ := S; exact (un F).elim
  · obtain ⟨-, -, _, _, -, -, -, F⟩ := S; exact (un F).elim
  · obtain ⟨-, -, _, _, -, -, F, -⟩ := S; exact (un F).elim
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact (un F).elim
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact (un F).elim
  rotate_left
  · exact (wave S).elim
  · exact (wave S).elim
  · exact (idle (S.imp_right (·.2))).elim
  obtain ⟨nk, -, ⟨d, -⟩ | ⟨-, H, keep, p, l₀, R, En, -, hl, LT, old, n3, -⟩⟩ := S
  · exact (idle (.inl d)).elim
  cases a1.symm.trans hl
  obtain ⟨l₀, i₀, a₀, h1, hS, hSec, hat, ha, hseat, hkeep, htask, hkept, hok, h2, hmk, hbare, htaken, hround, k0, rid⟩ := En
  cases a1.symm.trans h1; cases a2.symm.trans hat; cases a3.symm.trans ha; cases a4.symm.trans hkept
  obtain ⟨⟨hkp, -⟩, z, hz, key, S, K, kz, ht⟩ := LT.task.ready nk (hS.t ▸ k0)
  have tH : H.l.task = l.task := hS.t.symm
  have sH : H.l.party = party := hS.party.symm.trans LT.party
  obtain ⟨sid, ts, msg, kind, hd, z1, z2, zk, z3, z4, z5, z6⟩ : OnlinePasses { l := l } pool request :=
    by_contra fun q => a5 ⟨hseat.trans hS.party.symm, htask.trans tH, q⟩
  obtain ⟨off, -⟩ : r.online = false ∧ r.root = c := T.extra.placed c _ r he hr
  have l0 : l.attempts = 0 := by by_contra v; exact nomatch off.symm.trans (LT.online.2 v)
  have hW : OnlineOk (hedged s 3) H pool request (ts.tail.map (·.val)) msg kind := ⟨sid, ts, hd, z1.trans hS.rid, z2, rfl, ⟨z3, hS.attempts ▸ l0⟩, z4, z5, by
    have := (mem_Icc.1 z3).2
    show s.1.2.2.2.attemptsSpent + _ ≤ _; split <;> omega⟩
  have En₁ : EndedL (hedged s 3) c H keep (some pool) :=
    ⟨l, i, a, a1, hS, ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, a2, a3, hseat, hkeep, htask, a4, hok, h2, hmk,
      hbare, htaken, hround, k0, rid⟩
  have kd : kind = 1 ∧ H.l.party ∈ H.l.task.signers ∨ kind = 2 := zk.imp_left fun v => ⟨v, by rw [tH, ← hS.party]; exact z6 v⟩
  obtain ⟨l', log, wait, tags, side, -, -, -, -, -, state⟩ := online_opened (k := k) (X := X) (ch := ch) En₁ hW kd
    ⟨S, key, K, tH.trans ht⟩ (by rw [tH, sH]; exact old) (hS.n ▸ n3) (fun τ v => (E.online.low b H keep pool R τ v).2) f a1 a2 a3
  generalize wireAt k X ch (.sign c request) _ _ _ = g at state
  obtain ⟨y, g⟩ := g
  dsimp only at state; subst state
  refine .inr ⟨rfl, rfl, fun e' h' => ?_⟩
  cases he.symm.trans h'
  show s.1.2.2.2.attemptsSpent + (if a.transcript.task.IsSpender a.party then (ts.tail.map (·.val)).length else 0) = _
  simp only [led, Task.IsSpender, htask, tH, hkp, hseat, sH, part, hd, List.length_map, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
end Refine.Helped.Attempts
