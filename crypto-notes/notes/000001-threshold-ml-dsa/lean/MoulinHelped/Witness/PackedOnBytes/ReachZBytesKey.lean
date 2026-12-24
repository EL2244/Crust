import MoulinHelped.Witness.PackedOnBytes.ReachZBytesCore
import MoulinHelped.Witness.PackedOnBytes.ReachZMachine
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (servedLog logged)
open MoulinHelped.Approvals (pubs)

abbrev tK : Task Tri := .keygen 0
structure Script where
  (g : Oracles) (T : Table Tri) (B : ℕ → Sit → Message Tri) (rid : Dig) (wd : Sit → Vals) (key : KeyInfo) (v : Sit → Vals) (κ : Sit → PrepResult Tri)
  (A : ℕ → Sit → List Ask) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri)) (ν : Sit → Bytes)
variable (S : Script)
def Script.own (j : Sit) : OutputShares := outOf tK S.T 0 S.B S.κ j + Pi.single .wideMask (S.wd j)
def Script.got (n : ℕ) : Broadcast Tri := heard tK (at' tK n) (S.B n) S.ν (List.ofFn S.rid) (if n = 0 then some Fin.val else none)
def Script.past : ℕ → List (Broadcast Tri) | 0 => [] | n + 1 => S.got n :: past n
def Script.mine (n : ℕ) (j : Sit) : Private Tri := ⟨fun _ => none, handOf tK (at' tK n) (S.B n) j, ∅⟩
structure Script.Ok : Prop where
  (plain : Plain S.T) (first : ∀ j, S.p 0 j = tK.plan.party tK j) (done : ∀ j, S.p 23 j = .done (S.κ j))
  early : ∀ n < 23, ∀ j, ∃ m k, S.p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has tK S.T 0 S.B n j o → m.body o = S.B n j) ∧
    (m.lists → listOf tK (at' tK n) (S.B n) j = (S.B n j).entry j) ∧ k (S.got n) (S.got n).list = S.p (n + 1) j
  enter : ∀ j, servedLog S.g ((fun _ => none) <$> keygenFinish tK j S.rid 0 0) = (S.A 0 j, S.q 0 j)
  flies : ∀ n ≤ 8, ∀ j, ∃ m k, S.q n j = .send m k ∧ m.body (S.own j) = S.B (23 + n) j
  late : ∀ n < 8, ∀ j m k, S.q n j = .send m k → let l := if m.spread then (S.mine (23 + n) j).received false else (S.got (23 + n)).list
    (m.lists → l j = (S.B (23 + n) j).entry j) ∧ servedLog S.g (k (S.got (23 + n)) l) = (S.A (n + 1) j, S.q (n + 1) j)
  stores : ∀ j, (∀ n < 8, stores (S.A n j) = []) ∧ ∃ sh, stores (S.A 8 j) = [(S.key, sh)] ∧ sh (S.own j) = S.v j
theorem script_of {g T B rid wd key v} (u : KeyRun g T B rid wd key v) (ν) :
    ∃ κ A q p, Script.Ok ⟨g, T, B, rid, wd, key, v, κ, A, q, p, ν⟩ := by
  obtain ⟨κ, A, q, ⟨pl, -, p, e, p0, pd, pe⟩, -, -, ⟨l0, e', ll⟩, st⟩ := u
  refine ⟨κ, A, q, p, pl, p0, pd, fun n hn j => ?_, l0, fun n hn j => ?_, fun n hn j m k a => ?_, fun j => ⟨(st j).1, (st j).2.1⟩⟩
  · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j
    exact ⟨m, k, a, b, c, d.2.1, f _ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rcases hn.lt_or_eq with hn | rfl
    · obtain ⟨m, k, a, b, -⟩ := ll n hn j; exact ⟨m, k, a, b⟩
    · exact (st j).2.2
  · obtain ⟨m', k', a', -, c, d⟩ := ll n hn j
    cases a.symm.trans a'
    exact ⟨c.2.1, d _ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
def Script.I : SessionId Tri := (tK, fun j => if j ∈ tK.parties ∪ tK.receivers then some ((S.got 0).nonces j) else none, (S.got 0).sid)
theorem past_length (n : ℕ) : (S.past n).length = n := by induction n <;> simp_all [Script.past]
theorem past_last (n : ℕ) : (S.past (n + 1)).getLast? = some (S.got 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Script.past, List.getLast?_cons, ih]; rfl
theorem past_rid (n : ℕ) : (⟨tK, S.past (n + 1)⟩ : Transcript Tri).sid = some S.I := by simp only [Transcript.sid, past_last]; rfl
theorem past_reply (n : ℕ) : ((⟨tK, S.past (n + 1)⟩ : Transcript Tri).reply 1).sid = S.rid := by
  have := past_last S n
  rw [← List.head?_reverse, List.head?_eq_getElem?] at this
  simp only [Transcript.reply, Nat.sub_self, List.getD_eq_getElem?_getD, this, Option.getD_some]
  funext i
  show (List.ofFn S.rid).getD i 0 = _
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
def RunAt (z : GameState Tri) (j : Sit) (n : ℕ) : ℕ ⊕ ℕ → Prop
  | .inl c => n < 23 ∧ ∃ x ∈ z.1.runs[c]?, x.party = j ∧ x.transcript = ⟨tK, S.past n⟩ ∧ (1 ≤ n → x.own.1.named = namedOf S.T j) ∧
      (2 ≤ n → x.own.1.received = (S.mine 1 j).received) ∧ x.own.2 = 0 ∧ ∃ m k, S.p n j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, S.B n j)
  | .inr e => 23 ≤ n ∧ ∃ x ∈ z.2.runs[e]?, x.party = j ∧ x.transcript = ⟨tK, S.past n⟩ ∧ x.own.2 = S.own j ∧
      ∃ m k, S.q (n - 23) j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, S.B n j)
def Base (z : GameState Tri) : Prop := z.1.tables = [] ∧ (z.1.committed = [] ∨ z.1.committed = [(S.I, 0)]) ∧ z.1.runs.length = 5 ∧
  (∀ a ∈ z.1.runs, a.transcript.task = tK) ∧ ∀ y ∈ z.2.stored, y.2.1 = S.key
def Frame (a : ℕ ⊕ ℕ) (z z' : GameState Tri) : Prop := (∀ c, a ≠ .inl c → z'.1.runs[c]? = z.1.runs[c]?) ∧
  (∀ e < z.2.runs.length, a ≠ .inr e → z'.2.runs[e]? = z.2.runs[e]?) ∧ z.2.stored ⊆ z'.2.stored
variable {S}
theorem RunAt.frame {z z' j n a b} (u : RunAt S z j n b) (f : Frame a z z') (ne : a ≠ b) : RunAt S z' j n b := by
  cases b with
  | inl c => exact ⟨u.1, by rw [f.1 c ne]; exact u.2⟩
  | inr e => obtain ⟨h, x, hx, r⟩ := u; exact ⟨h, x, by rw [f.2.1 e (List.getElem?_eq_some_iff.1 hx).1 ne]; exact hx, r⟩
theorem own_has (ok : S.Ok) {w : World Tri} (t : w.tables = []) {a : PrepRun Tri} {j n} (s : a.party = j) (h1 : a.own.1.named = namedOf S.T j)
    (h2 : 2 ≤ n → a.own.1.received = (S.mine 1 j).received) (h3 : a.own.2 = 0) : Has tK S.T 0 S.B n j (w.own a) := by
  have keys : (w.own a).streams = (ownOf tK S.T 0 S.B j).streams := by
    funext i
    simp only [World.own, ownOf, h1, t, namedOf, s]
    by_cases e : i = j
    · subst e; cases a.transcript.sid <;> simp [ok.plain.1] <;> exact fun _ => rfl
    · simp [e]
  exact ⟨fun _ => keys, fun h => by
    show (⟨(w.own a).streams, a.own.1.received, a.own.2⟩ : PartyState Tri) = _
    rw [keys, h2 h, h3]; rfl⟩
theorem early_step (ok : S.Ok) {z j n c} (b : Base S z) (u : RunAt S z j n (.inl c)) : ∃ z', Sup S.g ((StepCall.reply c (S.got n)
      { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none } 0 (if n = 22 then S.wd j else 0)).answer z) (.sent (S.B (n + 1) j), z') ∧
    Base S z' ∧ Frame (.inl c) z z' ∧ z'.2.stored = z.2.stored ∧
      RunAt S z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else .inl c) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨hn, x, hx, x1, x2, x3, x4, x5, m, k, pm, xw, xl⟩ := u
  obtain ⟨m', k', pm', sp, -, t2, nx⟩ := ok.early n hn j
  rw [pm] at pm'; cases pm'
  set p : Private Tri := { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none }
  have hk : x.heard (S.got n) p = some (.inr (S.p (n + 1) j)) := by
    rw [heard_ok x _ p xw xl (by rw [sp, x1]; exact t2) rfl, sp, ← nx]; rfl
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have len : x.transcript.past.length = n := by rw [x2]; exact past_length S n
  set a := took' x (S.got n) p 0 with ha
  have a1 : a.party = j := x1
  have a2 : a.transcript = ⟨tK, S.past (n + 1)⟩ := by simp only [ha, took', x2]; rfl
  have a3 : a.own.1.named = namedOf S.T j := by
    simp only [ha, took', len, p]; split_ifs with e; exacts [rfl, x3 (by omega)]
  have a4 : 2 ≤ n + 1 → a.own.1.received = (S.mine 1 j).received := fun _ => by
    simp only [ha, took', p, x2, past_length, Task.receives, show tK.slots = 0 from rfl, if_true]; split_ifs with e; exacts [e ▸ rfl, x4 (by omega)]
  have a5 : a.own.2 = 0 := by simp only [ha, took', x5, ite_self]
  have base (y : PrepRun Tri) (e : y.transcript.task = tK) : ∀ a ∈ w.runs.set c y, a.transcript.task = tK := fun a m =>
    (List.mem_or_eq_of_mem_set m).elim (b.2.2.2.1 a) (· ▸ e)
  by_cases last : n = 22
  · subst last
    have has := (own_has ok (w := w) b.1 a1 a3 a4 a5).2 (by omega)
    obtain ⟨f, k₂, e₂, bd⟩ := ok.flies 0 (by omega) j
    set w₁ : World Tri := { w with runs := w.runs.set c { a with result := some (S.κ j) } }
    have pa : (passedAt w₁ S.I).committed = [(S.I, 0)] := by
      unfold passedAt; rcases b.2.1 with e | e <;> simp [w₁, show w.committed = _ from e]
    have pw : passedAt w₁ S.I = { w₁ with committed := [(S.I, 0)] } := by rw [← pa]; unfold passedAt; split_ifs <;> rfl
    set en := (passedAt w₁ S.I).entryAt S.I { a with result := some (S.κ j) } (S.κ j)
    have en' : en = ⟨j, ⟨tK, S.past 23⟩, 0, 0, (S.κ j).revealed, outOf tK S.T 0 S.B S.κ j⟩ := by
      have : World.own { w₁ with committed := [(S.I, 0)] } { a with result := some (S.κ j) } = ownOf tK S.T 0 S.B j := has
      simp only [en, pw, World.entryAt, this]
      simp only [a1, a2, outOf]
      simp [Transcript.afterCommit, show tK.slots = 0 from rfl, Task.padSet, Task.holders, Task.receivers]
    have se := sup_enter (o := S.g) (s := s) (e := en) (ρ := 0) (v := S.wd j) (A := S.A 0 j) (f := f) (k := k₂) (by rw [en'])
      (by rw [en']; simp only [past_reply S 22]; rw [ok.enter j, e₂])
    have sp := sup_pass (w := w₁) (a := { a with result := some (S.κ j) }) (κ := S.κ j) (by rw [← past_rid S 22, ← a2]) se
    simp only [en'] at sp
    refine ⟨(passedAt w₁ S.I, _), bare_reply hx hk (by rw [ok.done j, settle_done, if_pos rfl, ← bd]; exact sp), ?_, ?_, ?_, ?_⟩
    · rw [pw]; exact ⟨b.1, .inr rfl, by simpa [w₁] using b.2.2.1, base _ (by rw [← show a.transcript.task = tK by rw [a2]]),
        by simpa [flown, logged_recs, (ok.stores j).1 0] using b.2.2.2.2⟩
    · rw [pw]
      refine ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun e l _ => ?_, by simp [flown, logged_recs, (ok.stores j).1 0]⟩
      simp [flown, (logged_runs ..).1, List.getElem?_append_left l]
    · simp [flown, logged_recs, (ok.stores j).1 0]
    · rw [if_pos (by simp [flown, (logged_runs ..).1])]
      refine ⟨le_rfl, _, List.getElem?_set_self (by simp [(logged_runs ..).1]), rfl, rfl, rfl, f, k₂, e₂, rfl, ?_⟩
      exact congrArg (fun y => some (f, y)) bd
  · obtain ⟨m₂, k₂, e₂, -, bd, -⟩ := ok.early (n + 1) (by omega) j
    have bd := bd _ (own_has ok (w := w) b.1 a1 a3 a4 a5)
    refine ⟨(w.flown c a m₂ k₂, s), bare_reply hx hk (by rw [e₂, settle_fly, bd]; exact sup_pure _),
      ⟨b.1, b.2.1, by simpa [World.flown] using b.2.2.1, base _ (by rw [← show a.transcript.task = tK by rw [a2]]), b.2.2.2.2⟩,
      ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun _ _ _ => rfl, fun _ => id⟩, rfl, ?_⟩
    rw [if_neg (lt_irrefl _)]
    exact ⟨by omega, _, List.getElem?_set_self lt, a1, a2, fun _ => a3, a4, a5, m₂, k₂, e₂, rfl, congrArg (fun y => some (m₂, y)) bd⟩
theorem late_step (ok : S.Ok) {z j n e} (hn : n < 31) (b : Base S z) (u : RunAt S z j n (.inr e)) :
    ∃ z', Sup S.g ((StepCall.next e (S.got n) (S.mine n j)).answer z) (.sent (S.B (n + 1) j), z') ∧ Base S z' ∧ Frame (.inr e) z z' ∧
      z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = (if n = 30 then [(j, S.key, S.v j)] else []) ++ z.2.stored ∧ RunAt S z' j (n + 1) (.inr e) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨h23, x, hx, x1, x2, x3, m, k, qm, xw, xl⟩ := u
  obtain ⟨i, rfl⟩ : ∃ i, n = 23 + i := ⟨n - 23, by omega⟩
  rw [Nat.add_sub_cancel_left] at qm
  obtain ⟨t2, sv⟩ := ok.late i (by omega) j m k qm
  obtain ⟨f, k₂, e₂, bd⟩ := ok.flies (i + 1) (by omega) j
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have st := bare_next (w := w) hx (heard_ok x _ (S.mine (23 + i) j) xw xl (x1 ▸ t2) rfl) (sv.trans (by rw [e₂]))
  have rc : ((stores (S.A (i + 1) j)).reverse.map fun y => (x.party, y.1, y.2 x.own.2)) = if 23 + i = 30 then [(j, S.key, S.v j)] else [] := by
    split_ifs with c
    · obtain ⟨sh, a, b⟩ := (ok.stores j).2
      obtain rfl : i = 7 := by omega
      simp [a, x1, x3, b]
    · simp [(ok.stores j).1 (i + 1) (by omega)]
  rw [x3, bd] at st
  refine ⟨(w, _), st, ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, fun y m => ?_⟩, ⟨fun _ _ => rfl, fun e' _ ne => ?_, ?_⟩, ?_, ?_, by omega, _,
    List.getElem?_set_self (by simpa [(logged_runs ..).1] using lt), x1, by simp only [Run.send, x2]; rfl, x3, f, k₂,
    by rw [← e₂]; congr 1; omega, rfl, congrArg (fun y => some (f, y)) (x3 ▸ bd)⟩
  · simp only [flown, logged_recs, rc, List.mem_append] at m
    rcases m with m | m
    · split_ifs at m <;> simp_all
    · exact b.2.2.2.2 y m
  · have : e ≠ e' := by simpa using ne
    simp [flown, (logged_runs ..).1, List.getElem?_set_ne this]
  · simp [flown, logged_recs]
  · simp [flown, (logged_runs ..).1]
  · simp only [flown, logged_recs, rc]
end MoulinHelped.ByteMove.PkWit.R5.OnBytes
