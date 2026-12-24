import MoulinHelped.Witness.OnBytes.RunIdealPos
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Approvals (Does pubs)
open MoulinHelped.Linking (passAt)
open MoulinHelped.Witness (servedLog logged take_ok' logged_runs)
variable {o : Oracles} {S : Script o} {n : ℕ} {D : Finset Sit} {A : Sit → ℕ ⊕ ℕ} {w w' : World Tri} {s : State Tri} {j : Sit}

def Script.After (S : Script o) (n : ℕ) (D : Finset Sit) (j : Sit) (A : Sit → ℕ ⊕ ℕ) (z : GameState Tri) (y : Response Tri) (z' : GameState Tri) : Prop :=
  y = (if n + 1 = passAt S.t + S.N ∧ S.t.attempts ≠ 0 then .quiet else .sent (S.B (n + 1) j)) ∧
  S.Pos n (insert j D) (update A j (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else A j)) z' ∧
  if S.t.attempts = 0 ∧ n + 1 = passAt S.t + S.N then z.2.stored.length < z'.2.stored.length ∧ (pubs z').take 1 = [(j, S.key)]
  else z'.2.stored.length = z.2.stored.length
theorem q_form {m} (u : m ≤ S.N) (j) : (∃ f k, S.q m j = .send f k ∧ f.body (S.own j) = S.B (passAt S.t + m) j ∧ ¬ (m = S.N ∧ S.t.attempts ≠ 0) ∧
    (m < S.N → f.echo = S.e' m)) ∨ ∃ b, S.q m j = .done (some b) ∧ m = S.N ∧ S.t.attempts ≠ 0 := by
  rcases u.lt_or_eq with v | rfl
  · obtain ⟨f, k, a, b, c, -⟩ := S.late m v j; exact .inl ⟨f, k, a, b, by omega, fun _ => c.1⟩
  · have := S.last j; split_ifs at this with t
    · obtain ⟨f, k, a, b⟩ := this; exact .inl ⟨f, k, a, b, fun u => u.2 t, by omega⟩
    · obtain ⟨b, a⟩ := this; exact .inr ⟨b, a, rfl, t⟩
theorem settled (P : S.Pos n D A (w, s)) (hj : j ∉ D) {m c} {a : OnlineRun Tri} {s₁ : State Tri} (hm : passAt S.t + m = n + 1) (u : m ≤ S.N)
    (hc : s₁.runs[c]? = some a) (e1 : a.party = j) (e2 : a.transcript = S.dg (n + 1)) (e3 : a.own.2 = S.own j) (e4 : s₁.tags = s.tags) (e5 : s₁.stored = s.stored)
    (e6 : s₁.attemptsSpent = s.attemptsSpent) (at' : c = s.runs.length ∧ s₁.runs.length = c + 1 ∧ (∀ i, A i ≠ .inr c) ∨ A j = .inr c ∧ s₁.runs.length = s.runs.length)
    (late : ∀ c' < s.runs.length, c' ≠ c → s₁.runs[c']? = s.runs[c']?) (early : ∀ c, A j ≠ .inl c → w'.runs[c]? = w.runs[c]?)
    (named : ∀ a ∈ w'.runs, (a.own.1.named = fun _ => none) ∧ (a.transcript.task = S.t ∨ a.transcript.task = .keygen 0)) (table : w'.tables.lookup S.rid = some S.T)
    (tables : ∀ x ∈ w'.tables, x.1.1 = S.t ∨ x.1.1 = .keygen 0) (len : w'.runs.length = w.runs.length) (tE : w.tags ⊆ w'.tags)
    (passed : ∀ y ∈ w'.committed, y.2 = 0 ∧ (S.t.attempts = 0 → y.1 = S.rid)) :
    let y := ended (logged s₁ a (S.A m j)) c a (S.q m j); S.After n D j A (w, s) y.1 (w', y.2) := by
  intro y
  obtain ⟨r1, r2⟩ := logged_runs s₁ a (S.A m j); obtain ⟨-, r3, r4⟩ := logged_rest s₁ a (S.A m j)
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have rc : (logged s₁ a (S.A m j)).stored = (if S.t.attempts = 0 ∧ n + 1 = passAt S.t + S.N then [(j, S.key, S.v j)] else []) ++ s.stored := by
    have := S.stores m u j
    rw [r4, e5]; congr 1
    by_cases t : S.t.attempts = 0 ∧ m = S.N
    · rw [if_pos t] at this; obtain ⟨sh, b, b'⟩ := this
      rw [if_pos ⟨t.1, by omega⟩, b]; simp [e1, e3, b']
    · rw [if_neg t] at this; rw [if_neg fun v => t ⟨v.1, by omega⟩, this]; rfl
  have fin (s' : State Tri) (l : s'.runs.length = s₁.runs.length) (rc' : s'.stored = (logged s₁ a (S.A m j)).stored) (met : s'.attemptsSpent = s.attemptsSpent)
      (tL : s.tags ⊆ s'.tags) (rest : ∀ c' ≠ c, s'.runs[c']? = s₁.runs[c']?) (here : S.At w' s' j (n + 1) (.inr c))
      (tag : m < S.N → j ∈ S.e' m → (j, S.dg (n + 1), (S.B (n + 1) j).entry) ∈ s'.tags) :
      S.Pos n (insert j D) (update A j (if s.runs.length < s'.runs.length then .inr s.runs.length else A j)) (w', s') ∧
      if S.t.attempts = 0 ∧ n + 1 = passAt S.t + S.N then s.stored.length < s'.stored.length ∧ (pubs (w', s')).take 1 = [(j, S.key)]
      else s'.stored.length = s.stored.length := by
    have e : (if s.runs.length < s'.runs.length then .inr s.runs.length else A j) = .inr c := by
      rcases at' with ⟨a, b, -⟩ | ⟨a, b⟩
      exacts [by rw [if_pos (by omega), a], by rw [if_neg (by omega), a]]
    refine ⟨e ▸ P.move hj here (at'.elim (.inr ·.2.2) (.inl ·.1.symm)) early (fun c' l' ne => ?_) named table tables len tE tL (by omega)
      (fun m' a b => by obtain rfl : m' = m := by omega
                        exact tag a) passed (rc'.trans rc) met, ?_⟩
    · have : c' ≠ c := at'.elim (fun v => by omega) fun v e => ne (e ▸ v.1)
      rw [rest c' this, late c' l' this]
    · simp only [pubs, rc', rc]; split_ifs <;> simp
  have sub : n + 1 - passAt S.t = m := by omega
  rcases q_form u j with ⟨f, k, hq, b, nq, ec⟩ | ⟨b, hq, rfl, t⟩ <;> simp only [y, hq, Script.After]
  · refine ⟨by rw [if_neg fun v => nq ⟨by omega, v.2⟩, ← hm, ← b, ← e3]; rfl,
      fin (ended (logged s₁ a (S.A m j)) c a (.send f k)).2 (by simp [ended, r1]) rfl (r3.trans e6) ?_
      (fun c' ne => (List.getElem?_set_ne ne.symm).trans (by rw [r1])) ⟨by omega, _, List.getElem?_set_self (r1 ▸ lt), e1, e2, fun x k' v => ?_,
        fun b v => (by rw [sub, hq] at v; cases v)⟩ fun a b' => ?_⟩
    · simp only [ended, Run.send, r2, e4]; split_ifs
      exacts [List.subset_cons_self .., fun _ => id]
    · rw [sub, hq] at v; cases v; exact ⟨e3, rfl, by rw [← e3]; rfl⟩
    · simp only [ended, Run.send, e1, ec a, b', if_true, e2, e3, b, hm]; exact List.mem_cons_self
  · have kp : a.party ∈ a.transcript.task.signers := by rw [e2, dg_t, S.keeps t]; exact mem_univ _
    refine ⟨by rw [if_pos ⟨hm.symm, t⟩]; simp [ended, r1, hc, OnlineRun.deposit, kp], fin (ended (logged s₁ a (S.A S.N j)) c a (.done (some b))).2 (by simp [ended, r1]) rfl (r3.trans e6)
      (by simp [ended, r2, e4]) (fun c' ne => by simp only [ended]; rw [List.getElem?_modify_ne _ _ ne.symm, r1])
      ⟨by omega, a.ready (some b), by simp only [ended]; rw [List.getElem?_modify_eq, r1, hc]; rfl, e1, e2,
        fun x k' v => (by rw [sub, hq] at v; cases v), fun b v => (by rw [sub, hq] at v; cases v; rfl)⟩ (by omega)⟩
theorem step_late (P : S.Pos n D A (w, s)) (hj : j ∉ D) (u : n < passAt S.t + S.N) {c} (e : A j = .inr c) :
    ∃ y z', Does o (.online (.next c (S.r n) ⟨fun _ => none, handOf S.t (at' S.t n) (S.B n) j, ∅⟩)) (w, s) y z' ∧ S.After n D j A (w, s) y z' := by
  have := P.runs j
  rw [e, lvl_out hj] at this
  obtain ⟨le, a, hc, e1, e2, wt, -⟩ := this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨f, k, hq, b, ⟨t1, t2, t3⟩, nx⟩ := S.late m (by omega) j
  rw [Nat.add_sub_cancel_left] at wt
  obtain ⟨e3, w1, w2⟩ := wt f k hq
  have lst := (S.fits (passAt S.t + m)).2.1
  have tk := take_ok' a s.tags (fun _ => False) (S.r _) ⟨fun _ => none, handOf S.t (at' S.t _) (S.B _) j, ∅⟩ w1 w2
    (by rw [e1, lst, b]; exact t2) rfl fun i hi _ => ⟨id, _, P.tagL i m (lvl_ge i) (by omega) (t1 ▸ mem_of_mem_erase hi), rfl, e2.symm,
      by rw [e1, lst]; exact t3 i (t1 ▸ mem_of_mem_erase hi)⟩
  rw [lst] at tk
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have tb : w.tables.lookup S.rid = some S.T := P.table.trans (if_pos (.inl (by have := S.long; omega)))
  refine ⟨_, _, does_next hc tk (nx _ (S.fits _)) ((q_form (S := S) (m := m + 1) (by omega) j).imp (fun ⟨f, k, a, _⟩ => ⟨f, k, a⟩) fun ⟨b, a, _⟩ => ⟨_, a⟩),
    settled P hj (m := m + 1) rfl (by omega) (List.getElem?_set_self lt) e1 (by rw [e2, dg_t]; rfl) e3 rfl rfl rfl (.inr ⟨e, by simp⟩)
      (fun c' _ ne => List.getElem?_set_ne ne.symm) (fun _ _ => rfl) P.named tb P.tables rfl (fun _ => id) P.passed⟩
theorem own_has {a : PrepRun Tri} {m} (tb : w.tables.lookup S.rid = some S.T) (e1 : a.party = j) (e2 : a.transcript = S.dg (m + 1))
    (nm : a.own.1.named = fun _ => none) (u : 2 ≤ m + 1 → a.own.1.received = (ownOf S.t S.T S.δ S.B j).received ∧ a.own.2 = S.δ j) :
    Has S.t S.T S.δ S.B (m + 1) j (w.own a) := by
  have k : (w.own a).streams = (ownOf S.t S.T S.δ S.B j).streams := by
    funext i; simp [World.own, nm, e2, dg_rid, tb, e1, ownOf, show Tri.corrupt = ∅ from rfl]
  exact ⟨fun _ => k, fun v => by
    show (⟨(w.own a).streams, a.own.1.received, a.own.2⟩ : PartyState Tri) = _
    rw [k, (u v).1, (u v).2]; rfl⟩
theorem step_early (P : S.Pos n D A (w, s)) (hj : j ∉ D) {c} (e : A j = .inl c) :
    ∃ y z', Does o (.reply c (S.r n) ⟨fun _ => none, handOf S.t (at' S.t n) (S.B n) j, ∅⟩) (w, s) y z' ∧ S.After n D j A (w, s) y z' := by
  have := P.runs j
  rw [e, lvl_out hj] at this
  obtain ⟨u, rfl, a, hc, e1, e2, e3, wt⟩ := this
  obtain ⟨f, k, hp, sp, -, ⟨t1, t2, t3⟩, nx⟩ := S.early n u j
  obtain ⟨w1, w2⟩ := wt f k hp
  have lst := (S.fits n).2.1; have ln : a.transcript.past.length = n := by rw [e2, dg_length]
  have lt := (List.getElem?_eq_some_iff.1 hc).1; have ta : a.transcript.task = S.t := by rw [e2, dg_t]
  let p : Private Tri := ⟨fun _ => none, handOf S.t (at' S.t n) (S.B n) j, ∅⟩
  have tk := take_ok' a w.tags (fun i => a.transcript.past.length = 2 ∧ w.KeysDiffer a i) (S.r n) p w1 w2 (by rw [e1, sp, if_neg (by simp), lst]; exact t2) rfl
    fun i hi _ => ⟨fun ⟨_, v⟩ => v.elim (fun v => v (by rw [(P.named a (List.mem_of_getElem? hc)).1])) fun ⟨b, m, v⟩ =>
      v (by rw [(P.named b (List.mem_of_find?_eq_some m)).1]), _, P.tagE i n (lvl_ge i) u (t1 ▸ mem_of_mem_erase hi), rfl, e2.symm,
      by rw [e1, sp, if_neg (by simp), lst]; exact t3 i (t1 ▸ mem_of_mem_erase hi)⟩
  rw [sp, if_neg (by simp), nx _ (S.fits n)] at tk
  have hk : w.hears (S.f j) (S.r n) p = some (.inr (S.p (n + 1) j)) := by
    simp only [World.hears, hc, tk, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine congrArg some (if_neg fun ⟨n0, v⟩ => v ?_)
    obtain rfl : n = 0 := ln ▸ n0
    rw [S.nonces, e1]; exact ⟨rfl, fun i _ v => by cases v; exact P.count.1 ▸ P.count.2 i⟩
  let v := if Draws a then S.δ j else a.own.2
  have hv : if Draws a then v ∈ (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow).support else v = a.own.2 := by
    have := S.dith j
    by_cases d : Draws a
    · rw [if_pos (ta ▸ e1 ▸ d.2)] at this; simp only [v, if_pos d, ta]; exact this
    · simp only [v, if_neg d]
  let b := MoulinHelped.heard a (S.r n) p v
  have b2 : b.transcript = S.dg (n + 1) := by simp only [b, MoulinHelped.heard, e2, dg_t]; rfl
  have bn : b.own.1.named = fun _ => none := by
    simp only [b, MoulinHelped.heard, p, ite_self]; split_ifs
    exacts [rfl, (P.named a (List.mem_of_getElem? hc)).1]
  have bo : if 2 ≤ n + 1 then b.own.1.received = (ownOf S.t S.T S.δ S.B j).received ∧ b.own.2 = S.δ j else b.own.2 = 0 := by
    have := S.dith j
    simp only [b, MoulinHelped.heard, ln, v, Draws, ta, e1, Task.receives, S.plain, if_true]
    rcases n with _ | _ | n
    · simpa using e3
    · refine ⟨rfl, ?_⟩; by_cases d : j ∈ S.t.rounders ∧ S.t.attempts ≠ 0
      · simp [d]
      · rw [if_neg d] at this; rw [if_neg fun x => d x.2, this]; simpa using e3
    · simpa using e3
  let w₁ := w.noted ⟨a.transcript.task, S.r n :: a.transcript.past⟩ S.T
  have d1 : (⟨a.transcript.task, S.r n :: a.transcript.past⟩ : Transcript Tri) = S.dg (n + 1) := b2
  have n1 : w₁.runs = w.runs ∧ w₁.tags = w.tags ∧ w₁.committed = w.committed ∧ w₁.tables.lookup S.rid = some S.T ∧
      ∀ x ∈ w₁.tables, x.1.1 = S.t ∨ x.1.1 = .keygen 0 := by
    have tb := P.table
    simp only [w₁, World.noted, d1, dg_rid]
    split_ifs with v
    · refine ⟨rfl, rfl, rfl, ?_, P.tables⟩
      split_ifs at tb; exacts [tb, by simp [show w.tables.lookup S.rid = none from tb] at v]
    · exact ⟨rfl, rfl, rfl, by simp, fun x m => (List.mem_cons.1 m).elim (fun e => e ▸ .inl rfl) (P.tables x)⟩
  have hs (x : World Tri) (e : x.tables = w₁.tables) := own_has (w := x) (a := b) (e ▸ n1.2.2.2.1) e1 b2 bn fun v => by simpa only [if_pos v] using bo
  have nm (b' : PrepRun Tri) (x : b'.own = b.own) (y : b'.transcript = b.transcript) : ∀ a ∈ w₁.runs.set (S.f j) b', (a.own.1.named = fun _ => none) ∧
      (a.transcript.task = S.t ∨ a.transcript.task = .keygen 0) := fun a m => (List.mem_or_eq_of_mem_set m).elim (fun m => P.named a (n1.1 ▸ m)) fun e => by
    rw [e, x, y, b2, dg_t]; exact ⟨bn, .inl rfl⟩
  have rest (b') (c) (ne : A j ≠ .inl c) : (w₁.runs.set (S.f j) b')[c]? = w.runs[c]? := by
    rw [List.getElem?_set_ne fun v : S.f j = c => ne (v ▸ e), n1.1]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt u) with lt' | ps
  · obtain ⟨f', k', hp', -, bd, ⟨t1', -⟩, -⟩ := S.early (n + 1) lt' j
    have bd := bd _ (hs w₁ rfl); have := S.pos
    refine ⟨_, (w₁.flown (S.f j) b f' k', s), does_reply S.T v hc hk hv (by rw [hp', settle_fly]; exact sup_pure _),
      by rw [if_neg (by omega), ← bd], ?_, by rw [if_neg (by omega)]⟩
    rw [if_neg (lt_irrefl _)]
    refine P.move hj (e ▸ ⟨lt', rfl, _, List.getElem?_set_self (n1.1 ▸ lt), e1, b2, bo, fun x k v => ?_⟩) (.inl rfl) (rest _) (fun _ _ _ => rfl)
      (nm _ rfl rfl) n1.2.2.2.1 n1.2.2.2.2 (by simp [World.flown, n1.1]) ?_ (fun _ => id) (fun _ m => ?_) (by omega) (n1.2.2.1 ▸ P.passed)
      (by rw [if_neg (by omega)]; rfl) rfl
    · rw [hp'] at v; cases v; exact ⟨rfl, by rw [← bd]; rfl⟩
    · simp only [World.flown, n1.2.1]; split_ifs
      exacts [List.subset_cons_self .., fun _ => id]
    · simp only [World.flown, show b.party = j from e1, t1', m, if_true, b2, bd]; exact List.mem_cons_self
  · let b' : PrepRun Tri := { b with result := some (S.κ j) }
    let w₂ := passedAt { w₁ with runs := w₁.runs.set (S.f j) b' } S.rid
    have n2 : w₂.runs = w₁.runs.set (S.f j) b' ∧ w₂.tags = w₁.tags ∧ w₂.tables = w₁.tables ∧ (w₂.committed.lookup S.rid).isSome ∧
        ∀ y ∈ w₂.committed, y.2 = 0 ∧ (S.t.attempts = 0 → y.1 = S.rid) := by
      simp only [w₂, passedAt]; split_ifs with v
      · exact ⟨rfl, rfl, rfl, v, n1.2.2.1 ▸ P.passed⟩
      · refine ⟨rfl, rfl, rfl, by simp [List.lookup_append], fun y m => (List.mem_append.1 m).elim (P.passed y ∘ (n1.2.2.1 ▸ ·)) fun m => ?_⟩
        rw [List.mem_singleton.1 m]; exact ⟨rfl, fun _ => rfl⟩
    let x := w₂.entryAt S.rid b' (S.κ j)
    have x1 : x.party = j := e1
    have x2 : x.transcript = S.dg (n + 1) := by
      show b.transcript.afterCommit = _
      rw [b2, Transcript.afterCommit, if_pos (by rw [dg_t]; exact S.plain)]
    have l4 := S.long
    have xo : x.out = outOf S.t S.T S.δ S.B S.κ x.party := by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 n2.2.2.2.1
      have y0 : y = 0 := (n2.2.2.2.2 (S.rid, y) (by
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hy; rw [e]; simp)).1
      have ow : w₂.own b' = ownOf S.t S.T S.δ S.B j := (hs w₂ n2.2.2.1).2 (by omega)
      simp only [x, World.entryAt, ow, hy, y0, outOf, show b'.party = j from e1, show b'.transcript = _ from b2, dg_t, Option.getD_some, Pi.zero_apply, add_zero, S.side]
    have xn (t : S.t.attempts = 0) : x.runNo = 0 ∧ x.keyNo = 0 := by
      have : (w₂.committed.map (·.1)).idxOf S.rid = 0 := by
        rcases hw : w₂.committed with _ | ⟨y, l⟩
        · rfl
        · simp [(n2.2.2.2.2 y (by simp [hw])).2 t]
      simp only [x, World.entryAt, this]; exact ⟨trivial, rfl⟩
    let a₂ : OnlineRun Tri := ⟨x.party, x.transcript, (x.runNo, S.own x.party), [], none, none⟩
    have hc₂ : (s.runs ++ [a₂])[s.runs.length]? = some a₂ := by simp
    have f0 : servedLog o (S.q₀ x.party) = (S.A 0 j, S.q 0 j) := by rw [x1]; exact S.first j
    let y := ended (logged { s with runs := s.runs ++ [a₂] } a₂ (S.A 0 j)) s.runs.length a₂ (S.q 0 j)
    refine ⟨y.1, (w₂, y.2), does_reply S.T v hc hk hv ?_,
      settled (a := a₂) (s₁ := { s with runs := s.runs ++ [a₂] }) P hj (m := 0) ps.symm (Nat.zero_le _) hc₂ x1 x2 (congrArg S.own x1) rfl rfl rfl
        (.inl ⟨rfl, by simp, fun i v => ?_⟩) (fun c' l _ => List.getElem?_append_left l) (n2.1 ▸ rest _) (n2.1 ▸ nm _ rfl rfl)
        (n2.2.2.1 ▸ n1.2.2.2.1) (n2.2.2.1 ▸ n1.2.2.2.2) (by simp [n2.1, n1.1]) (by rewrite [n2.2.1, n1.2.1]; exact fun _ => id) n2.2.2.2.2⟩
    · rw [show S.p (n + 1) j = _ from ps ▸ S.done j, settle_done]
      exact sup_pass (b2 ▸ dg_rid S n) (S.enter x s _ (by rw [x2, dg_t]) (x2 ▸ dg_reply S (by omega)) (x2 ▸ dg_reply S (by omega)) (by rw [x1]; rfl) xo xn P.recs
        (fun t => x1 ▸ P.holds j (.inl t)) (sup_settle hc₂ f0 ((q_form (S := S) (Nat.zero_le _) j).imp (fun ⟨f, k, a, _⟩ => ⟨f, k, a⟩)
          fun ⟨b, a, _⟩ => ⟨_, a⟩)))
    have := P.runs i; rw [v] at this
    obtain ⟨-, _, m, -⟩ := this; simp at m
end MoulinHelped.ByteMove.Run.Ideal
