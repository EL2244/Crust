import MoulinHelped.Witness.ResharingOnBytes.BytesCore
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (servedLog logged logged_runs)
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Hand.OnBytes

structure Sc where
  (g : Oracles) (t : Task Tri) (T : Table Tri) (B : ℕ → Sit → Message Tri) (wd : Sit → Vals) (key : KeyInfo) (κ : Sit → PrepResult Tri)
  (own : Sit → OutputShares) (N : Sit → ℕ) (A : ℕ → Sit → List Ask) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (r : ℕ → Broadcast Tri) (before : List (SessionId Tri × (Sit → OutputShares))) (len sto : ℕ) (Recs : List (Sit × KeyInfo × Vals) → Prop) (v : Sit → Vals)
variable (S : Sc)
def Sc.past : ℕ → List (Broadcast Tri) | 0 => [] | n + 1 => S.r n :: past n
def Sc.mine (n : ℕ) (j : Sit) : Private Tri := ⟨fun _ => none, handOf S.t (at' S.t n) (S.B n) j, ∅⟩
def Sc.I : SessionId Tri := (S.t, fun j => if j ∈ S.t.parties ∪ S.t.receivers then some ((S.r 0).nonces j) else none, (S.r 0).sid)
def Sc.start (j : Sit) : OnlineRun Tri := ⟨j, ⟨S.t, S.past (passAt S.t)⟩, (S.before.length, S.own j), [], none, none⟩
structure Sc.Ok : Prop where
  (plain : Plain S.t S.T) (first : ∀ j, S.p 0 j = S.t.plan.party S.t j) (done : ∀ j ∈ act S.t, S.p (passAt S.t) j = .done (S.κ j))
  (long : 3 ≤ passAt S.t) (slots : S.t.slots = 0) (new : S.before.lookup S.I = none) (zero : S.sto ≠ 0)
  pad : ∀ j o, padOver j (S.t.padSet j) (ownOf S.t S.T 0 S.B j).streams .online = o → padOver j S.t.parties (ownOf S.t S.T 0 S.B j).streams .online = o
  early : ∀ n < passAt S.t, ∀ j ∈ act S.t, ∃ m k, S.p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has S.t S.T 0 S.B n j o → m.body o = S.B n j) ∧
    (m.lists → (S.r n).list j = (S.B n j).entry j) ∧ k (S.r n) (S.r n).list = S.p (n + 1) j
  enter : ∀ j ∈ act S.t, ∀ (s : State Tri) f k of, S.q 0 j = .send f k → S.Recs s.stored → (S.before = [] → of = 0) →
    Sup S.g (State.enter (wideAt (S.wd j)) ⟨j, ⟨S.t, S.past (passAt S.t)⟩, S.before.length, of, (S.κ j).revealed, outOf S.t S.T 0 S.B S.κ j⟩ s)
    (.sent (f.body (S.own j)), flown (logged { s with runs := s.runs ++ [S.start j] } (S.start j) (S.A 0 j)) s.runs.length (S.start j) f k)
  flies : ∀ j ∈ act S.t, ∀ n ≤ S.N j, ∃ m k, S.q n j = .send m k ∧ m.body (S.own j) = S.B (passAt S.t + n) j
  late : ∀ j ∈ act S.t, ∀ n < S.N j, ∀ m k, S.q n j = .send m k →
    let l := if m.spread then (S.mine (passAt S.t + n) j).received false else (S.r (passAt S.t + n)).list
    (m.lists → l j = (S.B (passAt S.t + n) j).entry j) ∧ servedLog S.g (k (S.r (passAt S.t + n)) l) = (S.A (n + 1) j, S.q (n + 1) j)
  stores : ∀ j ∈ act S.t, ∀ n ≤ S.N j, if n = S.sto then ∃ sh, stores (S.A n j) = [(S.key, sh)] ∧ sh (S.own j) = S.v j else stores (S.A n j) = []
  recs : ∀ j ∈ act S.t, S.sto ≤ S.N j → ∀ l, S.Recs l → S.Recs ((j, S.key, S.v j) :: l)
theorem Sc.past_length (n : ℕ) : (S.past n).length = n := by induction n <;> simp_all [Sc.past]
theorem Sc.past_last (n : ℕ) : (S.past (n + 1)).getLast? = some (S.r 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Sc.past, List.getLast?_cons, ih]; rfl
theorem Sc.past_rid (n : ℕ) : (⟨S.t, S.past (n + 1)⟩ : Transcript Tri).sid = some S.I := by simp only [Transcript.sid, S.past_last]; rfl
theorem Sc.past_first (n : ℕ) : (⟨S.t, S.past (n + 1)⟩ : Transcript Tri).reply 1 = S.r 0 := by
  have := S.past_last n
  rw [← List.head?_reverse, List.head?_eq_getElem?] at this
  simp only [Transcript.reply, Nat.sub_self, List.getD_eq_getElem?_getD, this, Option.getD_some]
def Sc.RunAt (z : GameState Tri) (j : Sit) (n : ℕ) : ℕ ⊕ ℕ → Prop
  | .inl c => n < passAt S.t ∧ ∃ x ∈ z.1.runs[c]?, x.party = j ∧ x.transcript = ⟨S.t, S.past n⟩ ∧ (1 ≤ n → x.own.1.named = namedOf S.t S.T j) ∧
      (2 ≤ n → x.own.1.received = (S.mine 1 j).received) ∧ x.own.2 = 0 ∧ ∃ m k, S.p n j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, S.B n j)
  | .inr e => passAt S.t ≤ n ∧ z.1.committed = S.before ++ [(S.I, 0)] ∧ (passAt S.t + S.sto ≤ n → (j, S.key, S.v j) ∈ z.2.stored) ∧
      ∃ x ∈ z.2.runs[e]?, x.party = j ∧ x.transcript = ⟨S.t, S.past n⟩ ∧ x.own = (S.before.length, S.own j) ∧
      ∃ m k, S.q (n - passAt S.t) j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, S.B n j)
structure Sc.Base (z : GameState Tri) : Prop where
  (tables : z.1.tables = []) (passed : z.1.committed = S.before ∨ z.1.committed = S.before ++ [(S.I, 0)]) (len : z.1.runs.length = S.len)
  (tasks : ∀ a ∈ z.1.runs, a.transcript.task = tK ∨ a.transcript.task = S.t) (recs : S.Recs z.2.stored)
structure Frame (S : Sc) (a : ℕ ⊕ ℕ) (z z' : GameState Tri) : Prop where
  (early : ∀ c, a ≠ .inl c → z'.1.runs[c]? = z.1.runs[c]?) (late : ∀ e < z.2.runs.length, a ≠ .inr e → z'.2.runs[e]? = z.2.runs[e]?)
  (recs : z.2.stored ⊆ z'.2.stored) (passed : z.1.committed = S.before ++ [(S.I, 0)] → z'.1.committed = z.1.committed)
variable {S}
theorem Sc.RunAt.frame {z z' j n a b} (u : S.RunAt z j n b) (f : Frame S a z z') (ne : a ≠ b) : S.RunAt z' j n b := by
  cases b with
  | inl c => exact ⟨u.1, by rw [f.early c ne]; exact u.2⟩
  | inr e =>
    obtain ⟨h, p1, r2, x, hx, r⟩ := u
    exact ⟨h, (f.passed p1).trans p1, fun a => f.recs (r2 a), x, by rw [f.late e (List.getElem?_eq_some_iff.1 hx).1 ne]; exact hx, r⟩
theorem own_has (ok : S.Ok) {w : World Tri} (t : w.tables = []) {a : PrepRun Tri} {j n} (s : a.party = j) (h1 : a.own.1.named = namedOf S.t S.T j)
    (h2 : 2 ≤ n → a.own.1.received = (S.mine 1 j).received) (h3 : a.own.2 = 0) : Has S.t S.T 0 S.B n j (w.own a) := by
  have keys : (w.own a).streams = (ownOf S.t S.T 0 S.B j).streams := by
    funext i
    simp only [World.own, ownOf, h1, t, namedOf, s]
    by_cases e : i ∈ act S.t ∧ i ≠ j
    · simp [e]
    · have a1 := ok.plain.1 j i (by tauto); have a2 := ok.plain.1 i j (by tauto)
      rw [if_neg e, a1, a2]; cases a.transcript.sid <;> simp <;> exact fun _ => rfl
  exact ⟨fun _ => keys, fun h => by
    show (⟨(w.own a).streams, a.own.1.received, a.own.2⟩ : PartyState Tri) = _
    rw [keys, h2 h, h3]; rfl⟩
theorem early_step (ok : S.Ok) {z j n c} (hj : j ∈ act S.t) (b : S.Base z) (u : S.RunAt z j n (.inl c)) : ∃ z', Sup S.g ((StepCall.reply c (S.r n)
      { S.mine n j with named := if n = 0 then namedOf S.t S.T j else fun _ => none } 0 (if n + 1 = passAt S.t then S.wd j else 0)).answer z)
      (.sent (S.B (n + 1) j), z') ∧ S.Base z' ∧ Frame S (.inl c) z z' ∧ z'.2.stored = z.2.stored ∧
      S.RunAt z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else .inl c) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨hn, x, hx, x1, x2, x3, x4, x5, m, k, pm, xw, xl⟩ := u
  obtain ⟨m', k', pm', sp, -, t2, nx⟩ := ok.early n hn j hj
  rw [pm] at pm'; cases pm'
  set p : Private Tri := { S.mine n j with named := if n = 0 then namedOf S.t S.T j else fun _ => none }
  have hk : x.heard (S.r n) p = some (.inr (S.p (n + 1) j)) := by
    rw [heard_ok x _ p xw xl (by rw [sp, x1]; exact t2) rfl, sp, ← nx]; rfl
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have len : x.transcript.past.length = n := by rw [x2]; exact S.past_length n
  set a := took' x (S.r n) p 0 with ha
  have a1 : a.party = j := x1
  have a2 : a.transcript = ⟨S.t, S.past (n + 1)⟩ := by simp only [ha, took', x2]; rfl
  have a3 : a.own.1.named = namedOf S.t S.T j := by
    simp only [ha, took', len, p]; split_ifs with e; exacts [rfl, x3 (by omega)]
  have a4 : 2 ≤ n + 1 → a.own.1.received = (S.mine 1 j).received := fun _ => by
    simp only [ha, took', p, x2, S.past_length, Task.receives, ok.slots, if_true]; split_ifs with e; exacts [e ▸ rfl, x4 (by omega)]
  have a5 : a.own.2 = 0 := by simp only [ha, took', x5, ite_self]
  have base (y : PrepRun Tri) (e : y.transcript.task = S.t) : ∀ a ∈ w.runs.set c y, a.transcript.task = tK ∨ a.transcript.task = S.t := fun a m =>
    (List.mem_or_eq_of_mem_set m).elim (b.tasks a) (· ▸ .inr e)
  by_cases last : n + 1 = passAt S.t
  · have has := (own_has ok (w := w) b.tables a1 a3 a4 a5).2 (by have := ok.long; omega)
    obtain ⟨f, k₂, e₂, bd⟩ := ok.flies j hj 0 (Nat.zero_le _)
    have s0 : stores (S.A 0 j) = [] := by have := ok.stores j hj 0 (Nat.zero_le _); rwa [if_neg ok.zero.symm] at this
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
      simp [Transcript.afterCommit, ok.slots, ok.pad j _ rfl]
    have se := ok.enter j hj s f k₂ en.keyNo e₂ b.recs fun e => by simp only [en, pw, World.entryAt, idx]; simp [e]
    rw [← en'] at se
    have sp := sup_pass (w := w₁) (a := { a with result := some (S.κ j) }) (κ := S.κ j) (by rw [← S.past_rid n, ← a2]) se
    rw [Nat.add_zero, ← last] at bd
    refine ⟨(passedAt w₁ S.I, _), bare_reply hx hk (by rw [last, ok.done j hj, settle_done, if_pos rfl, ← last, ← bd]; exact sp), ?_, ?_, ?_, ?_⟩
    · rw [pw]; exact ⟨b.tables, .inr rfl, by simpa [w₁] using b.len, base _ (by rw [← show a.transcript.task = S.t by rw [a2]]),
        by simpa [flown, logged_recs, s0] using b.recs⟩
    · rw [pw]
      refine ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun e l _ => ?_, by simp [flown, logged_recs, s0], fun e => e.symm⟩
      simp [flown, (logged_runs ..).1, List.getElem?_set_ne l.ne', List.getElem?_append_left l]
    · simp [flown, logged_recs, s0]
    · rw [if_pos (by simp [flown, (logged_runs ..).1]), last]
      exact ⟨le_rfl, pa, fun e => by have := ok.zero; omega, _, List.getElem?_set_self (by simp [(logged_runs ..).1]), rfl, rfl, rfl, f, k₂,
        by rw [Nat.sub_self, e₂], rfl, congrArg (fun y => some (f, y)) (last ▸ bd)⟩
  · obtain ⟨m₂, k₂, e₂, -, bd, -⟩ := ok.early (n + 1) (by omega) j hj
    have bd := bd _ (own_has ok (w := w) b.tables a1 a3 a4 a5)
    refine ⟨(w.flown c a m₂ k₂, s), bare_reply hx hk (by rw [e₂, settle_fly, bd]; exact sup_pure _),
      ⟨b.tables, b.passed, by simpa [World.flown] using b.len, base _ (by rw [← show a.transcript.task = S.t by rw [a2]]), b.recs⟩,
      ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun _ _ _ => rfl, fun _ => id, fun _ => rfl⟩, rfl, ?_⟩
    rw [if_neg (lt_irrefl _)]
    exact ⟨by omega, _, List.getElem?_set_self lt, a1, a2, fun _ => a3, a4, a5, m₂, k₂, e₂, rfl, congrArg (fun y => some (m₂, y)) bd⟩
theorem late_step (ok : S.Ok) {z j n e} (hj : j ∈ act S.t) (hn : n < passAt S.t + S.N j) (b : S.Base z) (u : S.RunAt z j n (.inr e)) :
    ∃ z', Sup S.g ((StepCall.next e (S.r n) (S.mine n j)).answer z) (.sent (S.B (n + 1) j), z') ∧
      S.Base z' ∧ Frame S (.inr e) z z' ∧ z'.2.runs.length = z.2.runs.length ∧
      z'.2.stored = (if n + 1 = passAt S.t + S.sto then [(j, S.key, S.v j)] else []) ++ z.2.stored ∧ S.RunAt z' j (n + 1) (.inr e) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨h23, ps, r2, x, hx, x1, x2, x3, m, k, qm, xw, xl⟩ := u
  obtain ⟨i, rfl⟩ : ∃ i, n = passAt S.t + i := ⟨n - passAt S.t, by omega⟩
  rw [Nat.add_sub_cancel_left] at qm
  obtain ⟨t2, sv⟩ := ok.late j hj i (by omega) m k qm
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have hd := heard_ok x (S.r (passAt S.t + i)) (S.mine (passAt S.t + i) j) xw xl (by rw [x1]; exact t2) rfl
  let a' : OnlineRun Tri := { x with wait := none, transcript := ⟨x.transcript.task, S.r (passAt S.t + i) :: x.transcript.past⟩ }
  let s' := logged { s with runs := s.runs.set e a' } a' (S.A (i + 1) j)
  have rc : s'.stored = (if passAt S.t + i + 1 = passAt S.t + S.sto then [(j, S.key, S.v j)] else []) ++ s.stored := by
    have := ok.stores j hj (i + 1) (by omega)
    simp only [s', logged_recs]
    by_cases c : i + 1 = S.sto
    · rw [if_pos c] at this; obtain ⟨sh, a, b⟩ := this; rw [if_pos (by omega)]; simp [a, a', x1, x3, b]
    · rw [if_neg c] at this; rw [if_neg (by omega)]; simp [this]
  have rr : s'.runs = s.runs.set e a' := (logged_runs ..).1
  obtain ⟨f, k₂, e₂, bd⟩ := ok.flies j hj (i + 1) (by omega)
  have st := bare_next (w := w) hx hd (sv.trans (by rw [e₂]))
  have bd' : f.body x.own.2 = S.B (passAt S.t + i + 1) j := (congrArg (fun o : ℕ × OutputShares => f.body o.2) x3).trans bd
  rw [bd'] at st
  refine ⟨(w, flown s' e a' f k₂), st, ⟨b.tables, b.passed, b.len, b.tasks, ?_⟩, ⟨fun _ _ => rfl, fun e' _ ne => ?_,
    fun _ m => rc ▸ List.mem_append_right _ m, fun _ => rfl⟩, by simp only [flown, rr, List.length_set], rc, by omega, ps, fun c => ?_, _,
    List.getElem?_set_self (by rw [rr, List.length_set]; exact lt), x1, by simp only [Run.send, a', x2]; rfl, x3, f, k₂,
    by rw [← e₂]; congr 1; omega, rfl, congrArg (fun y => some (f, y)) bd'⟩
  · show S.Recs s'.stored
    rw [rc]; split_ifs with c
    exacts [ok.recs j hj (by omega) _ b.recs, b.recs]
  · have : e ≠ e' := by simpa using ne
    rw [flown, List.getElem?_set_ne this, rr, List.getElem?_set_ne this]
  · show _ ∈ s'.stored
    rw [rc]; split_ifs with c'
    exacts [List.mem_cons_self, r2 (by omega)]
end MoulinHelped.ByteMove.Hand
