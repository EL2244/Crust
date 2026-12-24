import MoulinHelped.Witness.OnBytes.RunBytesKey
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (servedLog logged)
open MoulinHelped.Approvals (pubs)
variable {S : Script}

theorem wl_logged_reports (s : State Tri) (a : OnlineRun Tri) (l : List Ask) (h : ∀ key, Ask.report key ∉ l) :
    (logged s a l).reports = s.reports := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have h' : ∀ key, Ask.report key ∉ l := fun key m => h key (List.mem_cons_of_mem _ m)
    rw [logged, ih _ h']
    cases x with
    | report key => exact absurd List.mem_cons_self (h key)
    | _ => rfl
theorem wl_early (ok : S.Ok) (nr : ∀ n ≤ 8, ∀ (j : Sit) key, Ask.report key ∉ S.A n j) {z j n c} (b : Base S z)
    (u : RunAt S z j n (.inl c)) : ∃ z', Sup S.g ((StepCall.reply c (S.got n)
      { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none } 0 (if n = 22 then S.wd j else 0)).answer z) (.sent (S.B (n + 1) j), z') ∧
    Base S z' ∧ Frame (.inl c) z z' ∧ z'.2.stored = z.2.stored ∧
      RunAt S z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else .inl c) ∧
      (z.2.reports = [] → z'.2.reports = []) ∧ ((∀ a ∈ z.2.runs, a.transcript.task = tK) → ∀ a ∈ z'.2.runs, a.transcript.task = tK) := by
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
    refine ⟨(passedAt w₁ S.I, _), bare_reply hx hk (by rw [ok.done j, settle_done, if_pos rfl, ← bd]; exact sp), ?_, ?_, ?_, ?_, ?_⟩
    · rw [pw]; exact ⟨b.1, .inr rfl, by simpa [w₁] using b.2.2.1, base _ (by rw [← show a.transcript.task = tK by rw [a2]]),
        by simpa [flown, logged_recs, (ok.stores j).1 0] using b.2.2.2.2⟩
    · rw [pw]
      refine ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun e l _ => ?_, by simp [flown, logged_recs, (ok.stores j).1 0]⟩
      simp [flown, (logged_runs ..).1, List.getElem?_append_left l]
    · simp [flown, logged_recs, (ok.stores j).1 0]
    · rw [if_pos (by simp [flown, (logged_runs ..).1])]
      refine ⟨le_rfl, _, List.getElem?_set_self (by simp [(logged_runs ..).1]), rfl, rfl, rfl, f, k₂, e₂, rfl, ?_⟩
      exact congrArg (fun y => some (f, y)) bd
    · refine ⟨fun hr => ?_, fun hq => ?_⟩
      · simp only [flown, wl_logged_reports _ _ _ (nr 0 (by omega) _)]; exact hr
      · intro a' ma
        simp only [flown, (logged_runs ..).1] at ma
        rcases List.mem_or_eq_of_mem_set ma with ma | ma
        · rcases List.mem_append.1 ma with ma | ma
          · exact hq a' ma
          · rw [List.mem_singleton.1 ma]
        · rw [ma]; rfl
  · obtain ⟨m₂, k₂, e₂, -, bd, -⟩ := ok.early (n + 1) (by omega) j
    have bd := bd _ (own_has ok (w := w) b.1 a1 a3 a4 a5)
    refine ⟨(w.flown c a m₂ k₂, s), bare_reply hx hk (by rw [e₂, settle_fly, bd]; exact sup_pure _),
      ⟨b.1, b.2.1, by simpa [World.flown] using b.2.2.1, base _ (by rw [← show a.transcript.task = tK by rw [a2]]), b.2.2.2.2⟩,
      ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun _ _ _ => rfl, fun _ => id⟩, rfl, ?_⟩
    rw [if_neg (lt_irrefl _)]
    exact ⟨⟨by omega, _, List.getElem?_set_self lt, a1, a2, fun _ => a3, a4, a5, m₂, k₂, e₂, rfl, congrArg (fun y => some (m₂, y)) bd⟩, id, id⟩

theorem wl_late (ok : S.Ok) (nr : ∀ n ≤ 8, ∀ (j : Sit) key, Ask.report key ∉ S.A n j) {z j n e} (hn : n < 31) (b : Base S z)
    (u : RunAt S z j n (.inr e)) :
    ∃ z', Sup S.g ((StepCall.next e (S.got n) (S.mine n j)).answer z) (.sent (S.B (n + 1) j), z') ∧ Base S z' ∧ Frame (.inr e) z z' ∧
      z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = (if n = 30 then [(j, S.key, S.v j)] else []) ++ z.2.stored ∧ RunAt S z' j (n + 1) (.inr e) ∧
      (z.2.reports = [] → z'.2.reports = []) ∧ ((∀ a ∈ z.2.runs, a.transcript.task = tK) → ∀ a ∈ z'.2.runs, a.transcript.task = tK) := by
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
  refine ⟨(w, _), st, ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, fun y m => ?_⟩, ⟨fun _ _ => rfl, fun e' _ ne => ?_, ?_⟩, ?_, ?_, ⟨by omega, _,
    List.getElem?_set_self (by simpa [(logged_runs ..).1] using lt), x1, by simp only [Run.send, x2]; rfl, x3, f, k₂,
    by rw [← e₂]; congr 1; omega, rfl, congrArg (fun y => some (f, y)) (x3 ▸ bd)⟩, ?_, ?_⟩
  · simp only [flown, logged_recs, rc, List.mem_append] at m
    rcases m with m | m
    · split_ifs at m <;> simp_all
    · exact b.2.2.2.2 y m
  · have : e ≠ e' := by simpa using ne
    simp [flown, (logged_runs ..).1, List.getElem?_set_ne this]
  · simp [flown, logged_recs]
  · simp [flown, (logged_runs ..).1]
  · simp only [flown, logged_recs, rc]
  · intro hr
    dsimp only
    simp only [flown, wl_logged_reports _ _ _ (nr (i + 1) (by omega) _)]; exact hr
  · intro hq a' ma
    dsimp only at ma
    simp only [flown, (logged_runs ..).1] at ma
    rcases List.mem_or_eq_of_mem_set ma with ma | ma
    · rcases List.mem_or_eq_of_mem_set ma with ma | ma
      · exact hq a' ma
      · rw [ma]; simp only [x2]
    · rw [ma]; simp only [Run.send, x2]
end MoulinHelped.ByteMove.Run.OnBytes
