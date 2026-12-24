import MoulinHelped.Model.Correct
import MoulinHelped.Witness.OnBytes.RunBytesKey
open MoulinMajority MoulinHelped.ByteMove.Run.OnBytes
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (servedLog logged late_done settle_served logged_runs)
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.OnBytes

structure Sc where
  (g : Oracles) (t : Task Tri) (T : Table Tri) (B : ℕ → Sit → Message Tri) (wd : Sit → Vals) (key : KeyInfo) (v : Sit → Vals) (κ : Sit → PrepResult Tri)
  (own : Sit → OutputShares) (N : ℕ) (A : ℕ → Sit → List Ask) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (fin : Sit → Option ReadyBatch) (r : ℕ → Broadcast Tri) (before : List (SessionId Tri × (Sit → OutputShares))) (len : ℕ) (sto : Option ℕ)
variable (S : Sc)
def Sc.past : ℕ → List (Broadcast Tri) | 0 => [] | n + 1 => S.r n :: past n
def Sc.mine (n : ℕ) (j : Sit) : Private Tri := ⟨fun _ => none, handOf S.t (at' S.t n) (S.B n) j, ∅⟩
def Sc.I : SessionId Tri := (S.t, fun j => if j ∈ S.t.parties ∪ S.t.receivers then some ((S.r 0).nonces j) else none, (S.r 0).sid)
def Sc.start (j : Sit) : OnlineRun Tri := ⟨j, ⟨S.t, S.past (passAt S.t)⟩, (S.before.length, S.own j), [], none, none⟩
def Sc.Recs (s : State Tri) : Prop := (∀ y ∈ s.stored, y.2.1 = S.key ∧ y.2.2 = S.v y.1) ∧ (S.sto = none → ∀ j, (j, S.key, S.v j) ∈ s.stored)
structure Sc.Ok : Prop where
  (plain : Plain S.T) (first : ∀ j, S.p 0 j = S.t.plan.party S.t j) (done : ∀ j, S.p (passAt S.t) j = .done (S.κ j))
  (long : 3 ≤ passAt S.t) (slots : S.t.slots = 0) (pos : 0 < S.N) (new : S.before.lookup S.I = none) (zero : S.sto ≠ some 0)
  (side : ∀ j, S.t.padSet j = S.t.parties) (keeps : ∀ j, (S.fin j).isSome → j ∈ S.t.signers)
  early : ∀ n < passAt S.t, ∀ j, ∃ m k, S.p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has S.t S.T 0 S.B n j o → m.body o = S.B n j) ∧
    (m.lists → (S.r n).list j = (S.B n j).entry j) ∧ k (S.r n) (S.r n).list = S.p (n + 1) j
  enter : ∀ j s f k of, S.q 0 j = .send f k → S.Recs s → (S.before = [] → of = 0) →
    Sup S.g (State.enter (wideAt (S.wd j)) ⟨j, ⟨S.t, S.past (passAt S.t)⟩, S.before.length, of, (S.κ j).revealed, outOf S.t S.T 0 S.B S.κ j⟩ s)
    (.sent (f.body (S.own j)), flown (logged { s with runs := s.runs ++ [S.start j] } (S.start j) (S.A 0 j)) s.runs.length (S.start j) f k)
  flies : ∀ n < S.N, ∀ j, ∃ m k, S.q n j = .send m k ∧ m.body (S.own j) = S.B (passAt S.t + n) j
  late : ∀ n < S.N, ∀ j m k, S.q n j = .send m k →
    let l := if m.spread then (S.mine (passAt S.t + n) j).received false else (S.r (passAt S.t + n)).list
    (m.lists → l j = (S.B (passAt S.t + n) j).entry j) ∧ servedLog S.g (k (S.r (passAt S.t + n)) l) = (S.A (n + 1) j, S.q (n + 1) j)
  ends : ∀ j, S.q S.N j = .done (S.fin j) ∨ S.fin j = none ∧ S.q S.N j = .fail
  stores : ∀ j, ∀ n ≤ S.N, if S.sto = some n then ∃ sh, stores (S.A n j) = [(S.key, sh)] ∧ sh (S.own j) = S.v j else stores (S.A n j) = []
theorem Sc.past_length (n : ℕ) : (S.past n).length = n := by induction n <;> simp_all [Sc.past]
theorem Sc.past_last (n : ℕ) : (S.past (n + 1)).getLast? = some (S.r 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Sc.past, List.getLast?_cons, ih]; rfl
theorem Sc.past_rid (n : ℕ) : (⟨S.t, S.past (n + 1)⟩ : Transcript Tri).sid = some S.I := by simp only [Transcript.sid, S.past_last]; rfl
theorem Sc.past_reply (n i : ℕ) (u : i < n) : (⟨S.t, S.past n⟩ : Transcript Tri).reply (i + 1) = S.r i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Transcript.reply, Sc.past, List.reverse_cons, Nat.add_sub_cancel, List.getD_eq_getElem?_getD] at ih ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 u with v | rfl
    · rw [List.getElem?_append_left (by simpa [S.past_length] using v)]; exact ih v
    · rw [List.getElem?_append_right (by simp [S.past_length])]; simp [S.past_length]
def Sc.Passed (z : GameState Tri) (j : Sit) : Prop := z.1.committed = S.before ++ [(S.I, 0)] ∧
  ∃ a ∈ z.1.runs, a.transcript = ⟨S.t, S.past (passAt S.t)⟩ ∧ a.party = j ∧ a.result = some (S.κ j)
def Sc.RunAt (z : GameState Tri) (j : Sit) (n : ℕ) : ℕ ⊕ ℕ → Prop
  | .inl c => n < passAt S.t ∧ ∃ x ∈ z.1.runs[c]?, x.party = j ∧ x.transcript = ⟨S.t, S.past n⟩ ∧ x.result = none ∧ (1 ≤ n → x.own.1.named = namedOf S.T j) ∧
      (2 ≤ n → x.own.1.received = (S.mine 1 j).received) ∧ x.own.2 = 0 ∧ ∃ m k, S.p n j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, S.B n j)
  | .inr e => passAt S.t ≤ n ∧ S.Passed z j ∧ (∀ i ≤ n - passAt S.t, .report S.key ∈ S.A i j → (j, S.key) ∈ z.2.reports) ∧
      (∀ i ≤ n - passAt S.t, S.sto = some i → (j, S.key, S.v j) ∈ z.2.stored) ∧
      ∃ x ∈ z.2.runs[e]?, x.party = j ∧ x.transcript = ⟨S.t, S.past n⟩ ∧ (n < passAt S.t + S.N → x.own = (S.before.length, S.own j)) ∧
      (∀ m k, S.q (n - passAt S.t) j = .send m k → x.wait = some k ∧ x.log.head? = some (m, S.B n j)) ∧
      (n = passAt S.t + S.N → ∀ p ∈ S.fin j, x.result = some (some p) ∧
        x.own = (S.before.length, update (S.own j) .part (depositShare S.t j p (S.own j))))
def Sc.Logged (w : World Tri) (b : PrepRun Tri) : Prop := Has S.t S.T 0 S.B b.transcript.past.length b.party (w.own b) ∧
  b.log.length = min (b.transcript.past.length + 1) (passAt S.t) ∧ (2 ≤ b.transcript.past.length → b.log.reverse[2]?.map (·.2) = some (S.B 2 b.party))
def Sc.Quiet : Prop := ∀ j n, ((S.B 2 j).toCoordinator n).2 = 0 ∧ S.t.plan.additiveShare S.t j (ownOf S.t S.T 0 S.B j) n = 0
structure Sc.Base (z : GameState Tri) : Prop where
  (tables : z.1.tables = []) (passed : z.1.committed = S.before ∨ z.1.committed = S.before ++ [(S.I, 0)]) (len : z.1.runs.length = S.len)
  (tasks : ∀ a ∈ z.1.runs, a.transcript.task = .keygen 0 ∨ a.transcript.task = S.t) (recs : S.Recs z.2) (met : z.2.attemptsSpent = 0)
  logs : ∀ c, ∀ b ∈ z.1.runs[c]?, b.transcript.task = S.t → S.t ≠ .keygen 0 → c + 3 = S.len + b.party ∧ S.Logged z.1 b
structure Still' (S : Sc) (a : ℕ ⊕ ℕ) (z z' : GameState Tri) : Prop where
  (frame : OnBytes.Frame a z z') (reports : z.2.reports ⊆ z'.2.reports) (kept : ∀ x ∈ z.1.runs, x.result.isSome → x ∈ z'.1.runs)
  passed : z.1.committed = S.before ++ [(S.I, 0)] → z'.1.committed = z.1.committed
variable {S}
theorem Sc.RunAt.frame {z z' j n a b} (u : S.RunAt z j n b) (f : Still' S a z z') (ne : a ≠ b) : S.RunAt z' j n b := by
  cases b with
  | inl c => exact ⟨u.1, by rw [f.frame.1 c ne]; exact u.2⟩
  | inr e =>
    obtain ⟨h, ⟨p1, y, hy, p2⟩, r1, r2, x, hx, r⟩ := u
    exact ⟨h, ⟨(f.passed p1).trans p1, y, f.kept y hy (by rw [p2.2.2]; rfl), p2⟩, fun i a b => f.reports (r1 i a b),
      fun i a b => f.frame.2.2 (r2 i a b), x, by rw [f.frame.2.1 e (List.getElem?_eq_some_iff.1 hx).1 ne]; exact hx, r⟩
theorem logged_more {G : Setup} (s : State G) (a : OnlineRun G) : ∀ l : List Ask, (logged s a l).attemptsSpent = s.attemptsSpent ∧ s.reports ⊆ (logged s a l).reports ∧
    ∀ key, .report key ∈ l → (a.party, key) ∈ (logged s a l).reports
  | [] => ⟨rfl, fun _ => id, fun _ h => nomatch h⟩
  | x :: l => by
    obtain ⟨a1, a2, a3⟩ := logged_more (Witness.afterAsk s a x) a l
    refine ⟨a1.trans (by cases x <;> rfl), fun y m => a2 (by cases x <;> first | exact m | exact List.mem_cons_of_mem _ m), fun key m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [a2 List.mem_cons_self, a3 key m]
theorem own_has (ok : S.Ok) {w : World Tri} (t : w.tables = []) {a : PrepRun Tri} {j n} (s : a.party = j) (h1 : a.own.1.named = namedOf S.T j)
    (h2 : 2 ≤ n → a.own.1.received = (S.mine 1 j).received) (h3 : a.own.2 = 0) : Has S.t S.T 0 S.B n j (w.own a) := by
  have keys : (w.own a).streams = (ownOf S.t S.T 0 S.B j).streams := by
    funext i
    simp only [World.own, ownOf, h1, t, namedOf, s]
    by_cases e : i = j
    · subst e; cases a.transcript.sid <;> simp [ok.plain.1] <;> exact fun _ => rfl
    · simp [e]
  exact ⟨fun _ => keys, fun h => by
    show (⟨(w.own a).streams, a.own.1.received, a.own.2⟩ : PartyState Tri) = _
    rw [keys, h2 h, h3]; rfl⟩
theorem mem_set_ne {α : Type} {l : List α} {c : ℕ} {x y z : α} (hx : l[c]? = some x) (hy : y ∈ l) (ne : y ≠ x) : y ∈ l.set c z := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
  have : c ≠ i := fun e => ne (Option.some.inj (hi.symm.trans (e ▸ hx)))
  exact List.mem_of_getElem? ((List.getElem?_set_ne this).trans hi)
theorem early_step (ok : S.Ok) {z j n c} (b : S.Base z) (u : S.RunAt z j n (.inl c)) : ∃ z', Sup S.g ((StepCall.reply c (S.r n)
      { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none } 0 (if n + 1 = passAt S.t then S.wd j else 0)).answer z)
      (.sent (S.B (n + 1) j), z') ∧ S.Base z' ∧ Still' S (.inl c) z z' ∧ z'.2.stored = z.2.stored ∧
      S.RunAt z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else .inl c) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨hn, x, hx, x1, x2, x0, x3, x4, x5, m, k, pm, xw, xl⟩ := u
  obtain ⟨m', k', pm', sp, -, t2, nx⟩ := ok.early n hn j
  rw [pm] at pm'; cases pm'
  set p : Private Tri := { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none }
  have hk : x.heard (S.r n) p = some (.inr (S.p (n + 1) j)) := by
    rw [heard_ok x _ p xw xl (by rw [sp, x1]; exact t2) rfl, sp, ← nx]; rfl
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have len : x.transcript.past.length = n := by rw [x2]; exact S.past_length n
  set a := took' x (S.r n) p 0 with ha
  have a1 : a.party = j := x1
  have a2 : a.transcript = ⟨S.t, S.past (n + 1)⟩ := by simp only [ha, took', x2]; rfl
  have a3 : a.own.1.named = namedOf S.T j := by
    simp only [ha, took', len, p]; split_ifs with e; exacts [rfl, x3 (by omega)]
  have a4 : 2 ≤ n + 1 → a.own.1.received = (S.mine 1 j).received := fun _ => by
    simp only [ha, took', p, x2, S.past_length, Task.receives, ok.slots, if_true]; split_ifs with e; exacts [e ▸ rfl, x4 (by omega)]
  have a5 : a.own.2 = 0 := by simp only [ha, took', x5, ite_self]
  have base (y : PrepRun Tri) (e : y.transcript.task = S.t) : ∀ a ∈ w.runs.set c y, a.transcript.task = .keygen 0 ∨ a.transcript.task = S.t := fun a m =>
    (List.mem_or_eq_of_mem_set m).elim (b.tasks a) (· ▸ .inr e)
  have keep (y : PrepRun Tri) : ∀ x ∈ w.runs, x.result.isSome → x ∈ w.runs.set c y := fun x' m e =>
    mem_set_ne hx m fun c => by rw [c, x0] at e; cases e
  have al : a.transcript.past.length = n + 1 := by rw [a2]; exact S.past_length _
  have hs : Has S.t S.T 0 S.B a.transcript.past.length a.party (w.own a) := by rw [al, a1]; exact own_has ok b.tables a1 a3 a4 a5
  have logs (y : PrepRun Tri) (e : y.party = j) (u : S.Logged w x → S.Logged w y) :
      ∀ c', ∀ y' ∈ (w.runs.set c y)[c']?, y'.transcript.task = S.t → S.t ≠ .keygen 0 → c' + 3 = S.len + y'.party ∧ S.Logged w y' := fun c' y' m t ne => by
    by_cases h : c = c'
    · subst h; rw [List.getElem?_set_self lt] at m; cases m
      exact (b.logs c x hx (by rw [x2]) ne).imp (fun v => by rw [v, e, x1]) u
    · rw [List.getElem?_set_ne h] at m; exact b.logs c' _ m t ne
  by_cases last : n + 1 = passAt S.t
  · have has := (own_has ok (w := w) b.tables a1 a3 a4 a5).2 (by have := ok.long; omega)
    obtain ⟨f, k₂, e₂, bd⟩ := ok.flies 0 ok.pos j
    have s0 : stores (S.A 0 j) = [] := by have := ok.stores j 0 (Nat.zero_le _); rwa [if_neg ok.zero] at this
    set w₁ : World Tri := { w with runs := w.runs.set c { a with result := some (S.κ j) } }
    have lk : (S.before ++ [(S.I, (0 : Sit → OutputShares))]).lookup S.I = some 0 := by rw [List.lookup_append, ok.new]; simp
    have pa : (passedAt w₁ S.I).committed = S.before ++ [(S.I, 0)] := by
      unfold passedAt; rcases b.passed with e | e <;> simp [w₁, show w.committed = _ from e, ok.new, lk]
    have pw : passedAt w₁ S.I = { w₁ with committed := S.before ++ [(S.I, 0)] } := by rw [← pa]; unfold passedAt; split_ifs <;> rfl
    have idx : ((S.before ++ [(S.I, (0 : Sit → OutputShares))]).map (·.1)).idxOf S.I = S.before.length := by
      have : S.I ∉ S.before.map (·.1) := fun m => by
        obtain ⟨y, my, e⟩ := List.mem_map.1 m
        simpa [e] using List.lookup_eq_none_iff.1 ok.new y my
      rw [List.map_append, List.idxOf_append_of_notMem this]; simp
    set en := (passedAt w₁ S.I).entryAt S.I { a with result := some (S.κ j) } (S.κ j)
    have en' : en = ⟨j, ⟨S.t, S.past (passAt S.t)⟩, S.before.length, en.keyNo, (S.κ j).revealed,
        outOf S.t S.T 0 S.B S.κ j⟩ := by
      have : World.own { w₁ with committed := S.before ++ [(S.I, 0)] } { a with result := some (S.κ j) } = ownOf S.t S.T 0 S.B j := has
      simp only [en, pw, World.entryAt, this, idx, lk]
      simp only [a1, a2, outOf, last]
      simp [Transcript.afterCommit, ok.slots, ok.side]
    have se := ok.enter j s f k₂ en.keyNo e₂ b.recs fun e => by simp only [en, pw, World.entryAt, idx]; simp [e]
    rw [← en'] at se
    have sp := sup_pass (w := w₁) (a := { a with result := some (S.κ j) }) (κ := S.κ j) (by rw [← S.past_rid n, ← a2]) se
    rw [Nat.add_zero, ← last] at bd
    have lm := logged_more { s with runs := s.runs ++ [S.start j] } (S.start j) (S.A 0 j)
    refine ⟨(passedAt w₁ S.I, _), bare_reply hx hk (by rw [last, ok.done j, settle_done, if_pos rfl, ← last, ← bd]; exact sp), ?_, ?_, ?_, ?_⟩
    · rw [pw]; exact ⟨b.tables, .inr rfl, by simpa [w₁] using b.len, base _ (by rw [← show a.transcript.task = S.t by rw [a2]]),
        by simpa [Sc.Recs, flown, logged_recs, s0] using b.recs, lm.1.trans b.met, logs _ a1 fun ⟨_, v₁, v₂⟩ => by
          have := ok.long
          rw [len] at v₁ v₂
          exact ⟨hs, by show x.log.length = min (a.transcript.past.length + 1) _; rw [al, v₁]; omega,
            fun _ => v₂ (by omega)⟩⟩
    · rw [pw]
      refine ⟨⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun e l _ => ?_, by simp [flown, logged_recs, s0]⟩, lm.2.1, keep _,
        fun e => e.symm⟩
      simp [flown, (logged_runs ..).1, List.getElem?_set_ne l.ne', List.getElem?_append_left l]
    · simp [flown, logged_recs, s0]
    · rw [if_pos (by simp [flown, (logged_runs ..).1]), last]
      refine ⟨le_rfl, ⟨pa, { a with result := some (S.κ j) }, by rw [pw]; exact List.mem_of_getElem? (List.getElem?_set_self lt), last ▸ a2, a1, rfl⟩,
        fun i u m => lm.2.2 _ (by rwa [show i = 0 by omega] at m), fun i u e => (ok.zero (by rwa [show i = 0 by omega] at e)).elim,
        _, List.getElem?_set_self (by simp [(logged_runs ..).1]), rfl, rfl, fun _ => rfl, fun m k e => ?_, fun e => by have := ok.pos; omega⟩
      rw [Nat.sub_self, e₂] at e; cases e
      exact ⟨rfl, congrArg (fun y => some (f, y)) (last ▸ bd)⟩
  · obtain ⟨m₂, k₂, e₂, -, bd, -⟩ := ok.early (n + 1) (by omega) j
    have bd := bd _ (own_has ok (w := w) b.tables a1 a3 a4 a5)
    refine ⟨(w.flown c a m₂ k₂, s), bare_reply hx hk (by rw [e₂, settle_fly, bd]; exact sup_pure _),
      ⟨b.tables, b.passed, by simpa [World.flown] using b.len, base _ (by rw [← show a.transcript.task = S.t by rw [a2]]), b.recs, b.met,
        logs _ a1 fun ⟨_, v₁, v₂⟩ => by
          rw [len] at v₁ v₂
          refine ⟨hs, by show x.log.length + 1 = min (a.transcript.past.length + 1) _; rw [al, v₁]; omega, fun v => ?_⟩
          replace v : 2 ≤ n + 1 := al ▸ v
          show ((_ :: x.log).reverse[2]?).map _ = some (S.B 2 x.party)
          rw [List.reverse_cons]
          rcases Nat.eq_or_lt_of_le v with e | e
          · rw [List.getElem?_append_right (by rw [List.length_reverse, v₁]; omega), List.length_reverse, v₁, show 2 - min (n + 1) (passAt S.t) = 0 by omega,
              x1, e, ← bd]; rfl
          · rw [List.getElem?_append_left (by rw [List.length_reverse, v₁]; omega)]; exact v₂ (by omega)⟩,
      ⟨⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun _ _ _ => rfl, fun _ => id⟩, fun _ => id, keep _, fun _ => rfl⟩, rfl, ?_⟩
    rw [if_neg (lt_irrefl _)]
    exact ⟨by omega, _, List.getElem?_set_self lt, a1, a2, x0, fun _ => a3, a4, a5, m₂, k₂, e₂, rfl, congrArg (fun y => some (m₂, y)) bd⟩
theorem bare_done {G : Setup} {o : Oracles} {w : World G} {s : State G} {c r p a k A} {b : Option ReadyBatch} (hc : s.runs[c]? = some a) (hk : a.heard r p = some (.inr k))
    (e : servedLog o k = (A, .done b)) (kp : b.isSome → a.party ∈ a.transcript.task.signers) : let a' : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    let s' := logged { s with runs := s.runs.set c a' } a' A
    Sup o ((StepCall.next c r p).answer (w, s)) (.quiet, w, { s' with runs := s'.runs.modify c (·.ready b) }) := by
  simp only [StepCall.answer, hc, hk]
  refine OnBytes.sup_map (fun r : Response G × State G => (r.1, w, r.2)) (a := (.quiet, _)) ?_
  unfold Sup
  rw [Sum.elim_inr, settle_served o c _ k _ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1), e]
  refine sup_eq (Eq.trans (b := PMF.pure _) rfl (congrArg (fun y => PMF.pure (y, _)) ?_))
  rw [(logged_runs ..).1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1]
  exact if_neg fun h => h.2 (kp h.1)
theorem bare_fail {G : Setup} {o : Oracles} {w : World G} {s : State G} {c r p a k A} (hc : s.runs[c]? = some a) (hk : a.heard r p = some (.inr k))
    (e : servedLog o k = (A, .fail)) : let a' : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    Sup o ((StepCall.next c r p).answer (w, s)) (.quiet, w, logged { s with runs := s.runs.set c a' } a' A) := by
  simp only [StepCall.answer, hc, hk]
  refine OnBytes.sup_map (fun r : Response G × State G => (r.1, w, r.2)) (a := (.quiet, _)) ?_
  unfold Sup
  rw [Sum.elim_inr, settle_served o c _ k _ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1), e]
  exact sup_pure _
theorem late_step (ok : S.Ok) {z j n e} (hn : n < passAt S.t + S.N) (b : S.Base z) (u : S.RunAt z j n (.inr e)) :
    ∃ z', Sup S.g ((StepCall.next e (S.r n) (S.mine n j)).answer z) (if n + 1 = passAt S.t + S.N then .quiet else .sent (S.B (n + 1) j), z') ∧
      S.Base z' ∧ Still' S (.inr e) z z' ∧ z'.2.runs.length = z.2.runs.length ∧
      z'.2.stored = (if S.sto = some (n + 1 - passAt S.t) then [(j, S.key, S.v j)] else []) ++ z.2.stored ∧ S.RunAt z' j (n + 1) (.inr e) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨h23, ps, r1, r2, x, hx, x1, x2, x3, fl, -⟩ := u
  obtain ⟨i, rfl⟩ : ∃ i, n = passAt S.t + i := ⟨n - passAt S.t, by omega⟩
  rw [Nat.add_sub_cancel_left] at fl r1 r2
  replace x3 := x3 hn
  obtain ⟨m, k, qm, -⟩ := ok.flies i (by omega) j
  obtain ⟨xw, xl⟩ := fl m k qm
  obtain ⟨t2, sv⟩ := ok.late i (by omega) j m k qm
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have hd := heard_ok x (S.r (passAt S.t + i)) (S.mine (passAt S.t + i) j) xw xl (by rw [x1]; exact t2) rfl
  have ei : passAt S.t + i + 1 - passAt S.t = i + 1 := by omega
  let a' : OnlineRun Tri := { x with wait := none, transcript := ⟨x.transcript.task, S.r (passAt S.t + i) :: x.transcript.past⟩ }
  let s' := logged { s with runs := s.runs.set e a' } a' (S.A (i + 1) j)
  have lm := logged_more { s with runs := s.runs.set e a' } a' (S.A (i + 1) j)
  have rc : s'.stored = (if S.sto = some (i + 1) then [(j, S.key, S.v j)] else []) ++ s.stored := by
    have := ok.stores j (i + 1) (by omega)
    simp only [s', logged_recs]
    split_ifs at this ⊢ with c
    · obtain ⟨sh, a, b⟩ := this; simp [a, a', x1, x3, b]
    · simp [this]
  have rr : s'.runs = s.runs.set e a' := (logged_runs ..).1
  have all (R : List (OnlineRun Tri)) (tg) (y : OnlineRun Tri) (len : R.length = s.runs.length) (o : ∀ e' ≠ e, R[e']? = s.runs[e']?) (at_ : R[e]? = some y)
      (y1 : y.party = j) (y2 : y.transcript = a'.transcript) (y3 : i + 1 < S.N → y.own = x.own)
      (y4 : ∀ m k, S.q (i + 1) j = .send m k → y.wait = some k ∧ y.log.head? = some (m, S.B (passAt S.t + i + 1) j))
      (y5 : i + 1 = S.N → ∀ p ∈ S.fin j, y.result = some (some p) ∧ y.own = (S.before.length, update (S.own j) .part (depositShare S.t j p (S.own j)))) : let z' : GameState Tri := (w, { s' with runs := R, tags := tg })
      S.Base z' ∧ Still' S (.inr e) (w, s) z' ∧ z'.2.runs.length = s.runs.length ∧
      z'.2.stored = (if S.sto = some (passAt S.t + i + 1 - passAt S.t) then [(j, S.key, S.v j)] else []) ++ s.stored ∧
      S.RunAt z' j (passAt S.t + i + 1) (.inr e) := by
    refine ⟨⟨b.tables, b.passed, b.len, b.tasks, ⟨fun y m => ?_, fun c j => rc ▸ List.mem_append_right _ (b.recs.2 c j)⟩, lm.1.trans b.met, b.logs⟩,
      ⟨⟨fun _ _ => rfl, fun e' _ ne => o e' (by simpa [eq_comm] using ne), fun _ m => rc ▸ List.mem_append_right _ m⟩, lm.2.1, fun _ m _ => m, fun _ => rfl⟩,
      len, ei ▸ rc, by omega, ps, fun n u m => ?_, fun n u c => ?_, y, at_, y1, by rw [y2]; simp only [a', x2]; rfl, fun c => (y3 (by omega)).trans x3, ei ▸ y4,
      fun c => y5 (by omega)⟩
    · rcases List.mem_append.1 (rc ▸ m : y ∈ _ ++ s.stored) with m | m
      · split_ifs at m <;> simp_all
      · exact b.recs.1 y m
    · rcases (show n ≤ i ∨ n = i + 1 by omega) with v | rfl
      exacts [lm.2.1 (r1 n v m), x1 ▸ lm.2.2 _ m]
    · show _ ∈ s'.stored
      rcases (show n ≤ i ∨ n = i + 1 by omega) with v | rfl
      · exact rc ▸ List.mem_append_right _ (r2 n v c)
      · rw [rc, if_pos c]; exact List.mem_cons_self
  by_cases last : i + 1 = S.N
  · rw [if_pos (by omega)]
    rcases (last ▸ ok.ends j : S.q (i + 1) j = _ ∨ _ ∧ S.q (i + 1) j = _) with en | ⟨no, en⟩
    swap
    · exact ⟨_, bare_fail (w := w) hx hd (sv.trans (by rw [en])), all s'.runs s'.tags a' (by rw [rr, List.length_set])
        (fun e' ne => by rw [rr, List.getElem?_set_ne ne.symm]) (by rw [rr, List.getElem?_set_self lt]) x1 rfl (fun _ => rfl)
        (fun m k c => by rw [en] at c; cases c) fun _ p c => by rw [no] at c; cases c⟩
    refine ⟨_, bare_done (w := w) hx hd (sv.trans (by rw [en])) (by rw [x1, x2]; exact ok.keeps j), all (s'.runs.modify e (·.ready (S.fin j))) s'.tags
      (a'.ready (S.fin j)) (by rw [List.length_modify, rr, List.length_set]) (fun e' ne => ?_) ?_ x1 rfl (fun c => by omega)
      (fun m k c => by rw [en] at c; cases c) fun _ p c => by rw [Option.mem_def.1 c]; exact ⟨rfl, by simp only [OnlineRun.ready, a', x1, x2, x3]; rfl⟩⟩
    · rw [List.getElem?_modify_ne _ _ ne.symm, rr, List.getElem?_set_ne ne.symm]
    · rw [List.getElem?_modify_eq, rr, List.getElem?_set_self lt]; rfl
  · obtain ⟨f, k₂, e₂, bd⟩ := ok.flies (i + 1) (by omega) j
    have st := bare_next (w := w) hx hd (sv.trans (by rw [e₂]))
    rw [if_neg (by omega)]
    rw [show f.body x.own.2 = _ from (congrArg (fun o : ℕ × OutputShares => f.body o.2) x3).trans bd] at st
    refine ⟨_, st, all (flown s' e a' f k₂).runs (flown s' e a' f k₂).tags (a'.send f (f.body a'.own.2) k₂ s'.tags).1
      (by simp only [flown, rr, List.length_set]) (fun e' ne => ?_) (List.getElem?_set_self (by rw [rr, List.length_set]; exact lt)) x1 rfl (fun _ => rfl) (fun m k c => ?_)
      fun c => (last c).elim⟩
    · rw [flown, List.getElem?_set_ne ne.symm, rr, List.getElem?_set_ne ne.symm]
    · rw [e₂] at c; cases c
      exact ⟨rfl, congrArg (fun y => some (f, y)) ((congrArg (fun o : ℕ × OutputShares => f.body o.2) x3).trans bd)⟩
theorem Sc.Base.quiet {z} (b : S.Base z) (long : 3 ≤ passAt S.t) (ne : S.t ≠ .keygen 0) (ps : ∀ j, S.Passed z j) (u : S.Quiet) (τ : ℕ) :
    Correct.roundedSum z.1 ⟨S.t, S.past (passAt S.t)⟩ τ = 0 ∧ ∀ k, Correct.mask z.1 ⟨S.t, S.past (passAt S.t)⟩ τ k = 0 := by
  have mate (i) : ∀ x ∈ z.1.peerRun ⟨S.t, S.past (passAt S.t)⟩ i, z.1.own x = ownOf S.t S.T 0 S.B i ∧ x.log.reverse[2]?.map (·.2) = some (S.B 2 i) := fun x m => by
    have fm := List.find?_some m
    obtain ⟨e₁, -, e₂⟩ := of_decide_eq_true fm
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some m)
    obtain ⟨-, a, ma, a₁, a₂, -⟩ := ps i
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 ma
    rw [show passAt S.t = passAt S.t - 1 + 1 by omega, S.past_rid, Transcript.sid, Option.map_eq_some_iff] at e₂
    obtain ⟨_, -, e₂⟩ := e₂
    have p := (b.logs c x hc (congrArg (·.1) e₂) ne).1
    obtain ⟨p', h, -, l⟩ := b.logs c' a hc' (by rw [a₁]) ne
    obtain rfl : c = c' := by rw [e₁] at p; rw [a₂] at p'; omega
    cases hc.symm.trans hc'
    rw [a₁, S.past_length, a₂] at h l
    exact ⟨h.2 (by omega), l (by omega)⟩
  refine ⟨funext fun k => sum_eq_zero fun i _ => ?_, fun k => sum_eq_zero fun i _ => ?_⟩ <;> rcases e : z.1.peerRun _ i with _ | x
  · rfl
  · obtain ⟨y, a, c⟩ := Option.map_eq_some_iff.1 (mate i x e).2
    simp only [Option.elim, a, c, (u i _).1]
  · rfl
  · simp only [Option.elim, (mate i x e).1, (u i _).2]
end MoulinHelped.ByteMove.Run.Sign
