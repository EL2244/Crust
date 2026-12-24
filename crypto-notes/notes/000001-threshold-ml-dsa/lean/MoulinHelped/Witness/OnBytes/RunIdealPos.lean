import MoulinHelped.Witness.OnBytes.RunIdealMove
import MoulinHelped.Witness.OnBytes.RunRound
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Approvals (Does pubs)
open MoulinHelped.Linking (passAt)
open MoulinHelped.Witness (servedLog logged take_ok')

structure Script (o : Oracles) where
  (t : Task Tri) (T : Table Tri) (δ : Sit → ℕ → Pair) (B : ℕ → Sit → Message Tri) (κ : Sit → PrepResult Tri) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (e e' : ℕ → Finset Sit) (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) (N : ℕ) (A : ℕ → Sit → List Ask)
  (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (key : KeyInfo) (v : Sit → MoulinMajority.Vals) (r : ℕ → Broadcast Tri) (f : Sit → ℕ) (len : ℕ)
  dith : ∀ j, if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ j ∈ (nth <$> each 64 fun _ => dither t.roundingRow).support else δ j = 0
  done : ∀ j, p (passAt t) j = .done (κ j)
  early : ∀ n < passAt t, ∀ j, ∃ m k, p n j = .send m k ∧ m.spread = false ∧ (∀ x, Has t T δ B n j x → m.body x = B n j) ∧
    Tested B m (e n) n j (listOf t (at' t n) (B n)) ∧ ∀ r, Fits t (at' t n) (B n) r → k r r.list = p (n + 1) j
  first : ∀ j, servedLog o (q₀ j) = (A 0 j, q 0 j)
  late : ∀ n < N, ∀ j, ∃ m k, q n j = .send m k ∧ m.body (own j) = B (passAt t + n) j ∧
    let got := if m.spread then handOf t (at' t (passAt t + n)) (B (passAt t + n)) j false else listOf t (at' t (passAt t + n)) (B (passAt t + n))
    Tested B m (e' n) (passAt t + n) j got ∧ ∀ r, Fits t (at' t (passAt t + n)) (B (passAt t + n)) r → servedLog o (k r got) = (A (n + 1) j, q (n + 1) j)
  pos : 0 < N
  last : ∀ j, if t.attempts = 0 then ∃ m k, q N j = .send m k ∧ m.body (own j) = B (passAt t + N) j else ∃ b, q N j = .done (some b)
  stores : ∀ n ≤ N, ∀ j, if t.attempts = 0 ∧ n = N then ∃ sh, stores (A n j) = [(key, sh)] ∧ sh (own j) = v j else stores (A n j) = []
  fits : ∀ n, Fits t (at' t n) (B n) (r n)
  nonces : (r 0).nonces = fun j => .inl (f j)
  enter : ∀ (x : Entry Tri) s y, x.transcript.task = t → x.transcript.reply 1 = r 0 → x.transcript.reply 4 = r 3 → x.revealed = (κ x.party).revealed → x.out = outOf t T δ B κ x.party →
    (t.attempts = 0 → x.runNo = 0 ∧ x.keyNo = 0) → (∀ y ∈ s.stored, y.2.1 = key ∧ y.2.2 = v y.1) → (t.attempts ≠ 0 → (x.party, key, v x.party) ∈ s.stored) →
    Sup o (State.settle realHooks s.runs.length (q₀ x.party) { s with runs := s.runs ++ [⟨x.party, x.transcript, (x.runNo, own x.party), [], none, none⟩] }) y →
    Sup o (State.enter realHooks x s) y
  long : 4 ≤ passAt t
  plain : t.slots = 0
  keeps : t.attempts ≠ 0 → t.signers = univ
  side : ∀ j, t.padSet j = t.parties
variable {o : Oracles} (S : Script o)
def Script.dg : ℕ → Transcript Tri | 0 => ⟨S.t, []⟩ | n + 1 => ⟨S.t, S.r n :: (dg n).past⟩
def Script.rid : SessionId Tri := (S.t, fun j => if j ∈ S.t.parties ∪ S.t.receivers then some ((S.r 0).nonces j) else none, (S.r 0).sid)
def Script.At (w : World Tri) (s : State Tri) (j : Sit) (m : ℕ) : ℕ ⊕ ℕ → Prop
  | .inl c => m < passAt S.t ∧ c = S.f j ∧ ∃ a, w.runs[c]? = some a ∧ a.party = j ∧ a.transcript = S.dg m ∧
      (if 2 ≤ m then a.own.1.received = (ownOf S.t S.T S.δ S.B j).received ∧ a.own.2 = S.δ j else a.own.2 = 0) ∧
      ∀ x k, S.p m j = .send x k → a.wait = some k ∧ a.log.head? = some (x, S.B m j)
  | .inr c => passAt S.t ≤ m ∧ ∃ a, s.runs[c]? = some a ∧ a.party = j ∧ a.transcript = S.dg m ∧
      (∀ x k, S.q (m - passAt S.t) j = .send x k → a.own.2 = S.own j ∧ a.wait = some k ∧ a.log.head? = some (x, x.body (S.own j))) ∧
      ∀ b, S.q (m - passAt S.t) j = .done (some b) → a.result = some (some b)
structure Script.Pos (n : ℕ) (D : Finset Sit) (A : Sit → ℕ ⊕ ℕ) (z : GameState Tri) : Prop where
  runs : ∀ j, S.At z.1 z.2 j (lvl n D j) (A j)
  inj : Injective A
  named : ∀ a ∈ z.1.runs, (a.own.1.named = fun _ => none) ∧ (a.transcript.task = S.t ∨ a.transcript.task = .keygen 0)
  table : z.1.tables.lookup S.rid = if 1 ≤ n ∨ D.Nonempty then some S.T else none
  tables : ∀ x ∈ z.1.tables, x.1.1 = S.t ∨ x.1.1 = .keygen 0
  count : z.1.runs.length = S.len ∧ ∀ j, S.f j < S.len
  tagE : ∀ i m, m ≤ lvl n D i → m < passAt S.t → i ∈ S.e m → (i, S.dg m, (S.B m i).entry) ∈ z.1.tags
  tagL : ∀ i m, passAt S.t + m ≤ lvl n D i → m < S.N → i ∈ S.e' m → (i, S.dg (passAt S.t + m), (S.B (passAt S.t + m) i).entry) ∈ z.2.tags
  passed : ∀ y ∈ z.1.committed, y.2 = 0 ∧ (S.t.attempts = 0 → y.1 = S.rid)
  recs : ∀ y ∈ z.2.stored, y.2.1 = S.key ∧ y.2.2 = S.v y.1
  holds : ∀ j, S.t.attempts ≠ 0 ∨ lvl n D j = passAt S.t + S.N → (j, S.key, S.v j) ∈ z.2.stored
  met : z.2.attemptsSpent = 0
theorem dg_t (n) : (S.dg n).task = S.t := by cases n <;> rfl
theorem dg_length (n) : (S.dg n).past.length = n := by induction n <;> simp_all [Script.dg]
theorem dg_reply {n m} (u : m < n) : (S.dg n).reply (m + 1) = S.r m := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Transcript.reply, Script.dg, List.reverse_cons, Nat.add_sub_cancel, List.getD_eq_getElem?_getD] at ih ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 u with v | rfl
    · rw [List.getElem?_append_left (by simpa [dg_length] using v)]; exact ih v
    · rw [List.getElem?_append_right (by simp [dg_length])]; simp [dg_length]
theorem dg_rid (n) : (S.dg (n + 1)).sid = some S.rid := by
  have : (S.dg (n + 1)).past.getLast? = some (S.r 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Script.dg, Script.dg, List.getLast?_cons_cons]; exact ih
  rw [Transcript.sid, this, dg_t]; rfl
variable {S} {n : ℕ} {D : Finset Sit} {A : Sit → ℕ ⊕ ℕ} {w w' : World Tri} {s s' : State Tri} {j : Sit}
theorem Script.Pos.next {z} (P : S.Pos n univ A z) : S.Pos (n + 1) ∅ A z :=
  ⟨fun j => lvl_next n j ▸ P.runs j, P.inj, P.named, P.table.trans ((if_pos (.inr ⟨⟨0, by decide⟩, mem_univ _⟩)).trans (if_pos (.inl (by omega))).symm), P.tables, P.count, fun i => lvl_next n i ▸ P.tagE i,
    fun i => lvl_next n i ▸ P.tagL i, P.passed, P.recs, fun j => lvl_next n j ▸ P.holds j, P.met⟩
theorem lvl_ge (i : Sit) : n ≤ lvl n D i := by unfold lvl; split_ifs <;> omega
theorem Script.Pos.move (P : S.Pos n D A (w, s)) (hj : j ∉ D) {a} (here : S.At w' s' j (n + 1) a) (new : a = A j ∨ ∀ i, A i ≠ a)
    (early : ∀ c, A j ≠ .inl c → w'.runs[c]? = w.runs[c]?) (late : ∀ c < s.runs.length, A j ≠ .inr c → s'.runs[c]? = s.runs[c]?)
    (named : ∀ a ∈ w'.runs, (a.own.1.named = fun _ => none) ∧ (a.transcript.task = S.t ∨ a.transcript.task = .keygen 0)) (table : w'.tables.lookup S.rid = some S.T)
    (tables : ∀ x ∈ w'.tables, x.1.1 = S.t ∨ x.1.1 = .keygen 0) (len : w'.runs.length = w.runs.length) (tE : w.tags ⊆ w'.tags) (tL : s.tags ⊆ s'.tags)
    (tagE : n + 1 < passAt S.t → j ∈ S.e (n + 1) → (j, S.dg (n + 1), (S.B (n + 1) j).entry) ∈ w'.tags)
    (tagL : ∀ m < S.N, passAt S.t + m = n + 1 → j ∈ S.e' m → (j, S.dg (n + 1), (S.B (n + 1) j).entry) ∈ s'.tags)
    (passed : ∀ y ∈ w'.committed, y.2 = 0 ∧ (S.t.attempts = 0 → y.1 = S.rid))
    (recs : s'.stored = (if S.t.attempts = 0 ∧ n + 1 = passAt S.t + S.N then [(j, S.key, S.v j)] else []) ++ s.stored) (met : s'.attemptsSpent = s.attemptsSpent) :
    S.Pos n (insert j D) (update A j a) (w', s') := by
  have other {i} (e : i ≠ j) : A j ≠ A i := P.inj.ne e.symm
  refine ⟨fun i => ?_, fun i i' e => ?_, named, by simpa using table, tables, ⟨len.trans P.count.1, P.count.2⟩, fun i m a b c => ?_,
    fun i m a b c => ?_, passed, fun y m => ?_, fun i u => ?_, met.trans P.met⟩
  · by_cases e : i = j
    · subst e; rwa [lvl_self, update_self]
    · have := P.runs i; have ne := other e
      rw [lvl_other e, update_of_ne e]
      revert this ne; rcases A i with c | c <;> intro this ne
      · obtain ⟨a, b, x, c', d⟩ := this; exact ⟨a, b, x, (early c ne).trans c', d⟩
      · obtain ⟨a, x, c', d⟩ := this; exact ⟨a, x, (late c (List.getElem?_eq_some_iff.1 c').1 ne).trans c', d⟩
  · by_cases a : i = j <;> by_cases b : i' = j <;> simp only [a, b, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
    · exact (new.elim (fun v => other b (v ▸ e)) fun v => v _ e.symm).elim
    · exact (new.elim (fun v => other a (v ▸ e.symm)) fun v => v _ e).elim
    · exact P.inj e
  · by_cases e : i = j ∧ m = n + 1
    · obtain ⟨rfl, rfl⟩ := e; exact tagE b c
    · refine tE (P.tagE i m ?_ b c); by_cases e' : i = j
      · subst e'; rw [lvl_self] at a; rw [lvl_out hj]; simp at e; omega
      · rwa [lvl_other e'] at a
  · by_cases e : i = j ∧ passAt S.t + m = n + 1
    · obtain ⟨rfl, e⟩ := e; exact e ▸ tagL m b e c
    · refine tL (P.tagL i m ?_ b c); by_cases e' : i = j
      · subst e'; rw [lvl_self] at a; rw [lvl_out hj]; simp at e; omega
      · rwa [lvl_other e'] at a
  · rw [recs] at m; rcases List.mem_append.1 m with m | m
    · split_ifs at m <;> simp at m; subst m; exact ⟨rfl, rfl⟩
    · exact P.recs y m
  · rw [recs]; by_cases e : i = j ∧ S.t.attempts = 0
    · obtain ⟨rfl, e⟩ := e; rw [lvl_self] at u; simp [e, u.resolve_left (· e)]
    · refine List.mem_append_right _ (P.holds i (u.elim .inl fun u => ?_)); by_cases e' : i = j
      exacts [.inl fun t => e ⟨e', t⟩, .inr (lvl_other e' ▸ u)]
end MoulinHelped.ByteMove.Run.Ideal
