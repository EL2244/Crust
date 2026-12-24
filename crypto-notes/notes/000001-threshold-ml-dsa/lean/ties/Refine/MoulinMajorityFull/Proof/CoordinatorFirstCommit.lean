import Refine.MoulinMajorityFull.Proof.BatchRels
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateLoad
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyEnds
import Refine.MoulinMajorityFull.Proof.CoordinatorFirstKeep
open Common Refine.MoulinMajorityFull.Online MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum}
variable {d : coordinator.Relay} {D E : RunState G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
open Moulin.Engine (nth)

theorem narrowed_facts (D : RunState G) : let E := narrowed D
    E.l.task = D.l.task.afterCommit ∧ E.l.party = D.l.party ∧ E.zs = D.zs ∧ E.key = D.key ∧ E.due = D.due ∧ E.l.start = D.l.start ∧ E.l.attempts = D.l.attempts ∧
      E.l.live = D.l.live ∧ E.l.taken = D.l.taken := by
  unfold narrowed; split_ifs with k
  exacts [⟨(after_plain k).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
theorem LoadAt.zsOf (h : LoadAt tt (narrowed D) 0 d (narrowed D)) (κ : PrepResult G) :
    LoadAt tt (narrowed (Early.zsOf κ D)) 0 d (narrowed (Early.zsOf κ D)) := by
  have e : narrowed (Early.zsOf κ D) = { narrowed D with zs := (Early.zsOf κ D).zs } := by
    unfold narrowed; by_cases k : D.l.task.slots = 0
    · rw [if_pos k, if_pos (show (Early.zsOf κ D).l.task.slots = 0 from k)]; rfl
    · rw [if_neg k, if_neg (show ¬ (Early.zsOf κ D).l.task.slots = 0 from k)]; rfl
  rw [e]
  exact ⟨⟨⟨h.is.group, h.is.sid, h.is.digest, h.is.logged, h.is.kept, h.is.staged, h.is.clear⟩, h.is.under, h.is.late⟩, rfl, h.start, h.n, h.attempts, h.due,
    h.small, rfl, rfl, rfl, h.plain⟩
variable [X : MoulinMajority.Rust.Ext]
theorem commit_load (e : RunStateIn t d D) (et : D.l.task = t) (n : D.l.n = if t.slots = 0 then 16 else 17) (z : D.l.attempts = 0) (st : D.l.start = 0)
    (small : D.l.live ≤ 32 ∧ D.l.taken ≤ 32) (kp : Keeps E D) (due : E.due = none) (ec) :
    Meets X.toTables (runStateLine t) endKind d.commit ((earlyP role (exchange { echo := ec, step := .commit })).run D) (runStateLine t d) fun r d' v =>
      r = .Ok () ∧ (∃ y, v.1 = .done y) ∧ v.2.l.task = t ∧ Keeps E v.2 ∧ LoadAt t (narrowed v.2) 0 d' (narrowed v.2) := by
  subst et
  rw [exchange, earlyP]
  simp only [runState_send, runState_after, StateT.run_bind, StateT.run_get, pure_bind]
  rw [show d.commit = d.commit >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
  refine meets_bind (commit_meets e n z st small) ?_ fun r d' h q => ⟨r, rfl, q⟩
  rintro _ d' _ ⟨rfl, e₁, fs, b, y, _, fl, ft⟩
  have last : b.last = false := by
    by_contra u
    obtain ⟨c, _, la, -, p, cp⟩ := fl
    unfold RunState.landing Cargo.got at cp
    simp only [StateT.run_bind, StateT.run_get, pure_bind, unstow_stow] at cp
    rw [if_neg (not_not.2 (show b.Brings (D.lively .commit).l.task ⟨c.common, c.held⟩ from la.brings)), if_pos (by simpa using u)] at cp
    split at cp
    · have q := congrArg Prod.snd (computes_eq cp (computes_pure _))
      dsimp only at q
      rw [q] at p; simpa [RunState.lively] using congrArg List.length p
    · cases cp (taped [])
  obtain ⟨c, la, -, rfl⟩ := fl.landed last ft
  obtain ⟨f1, -, -, -, f5, f6, f7, f8, f9⟩ := narrowed_facts (landed X.toTables (D.lively .commit) false c).2
  have kp' := kp.landed (X := X.toTables) (by split_ifs at n <;> omega) .commit false c
  refine meets_computes (v := landed X.toTables (D.lively .commit) false c) ?_ ⟨rfl, ⟨_, rfl⟩, rfl, kp',
    e₁, rfl, f6.trans st, ?_, f7.trans z, f5.trans (kp'.due.trans due), by rw [f8, f9]; exact small, rfl, rfl, rfl, by rw [f1]; exact Task.after_k _⟩
  swap
  · unfold narrowed; by_cases k : D.l.task.slots = 0
    · erw [if_pos k]; rw [if_pos k] at n; show D.l.n + 1 = _; omega
    · erw [if_neg k]
  have : (RunState.after false false).run (landed X.toTables (D.lively .commit) false c).2 = pure ((), (landed X.toTables (D.lively .commit) false c).2) := by
    unfold RunState.after
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [if_pos ⟨z, show D.l.n + 1 ≤ if D.l.task.slots = 0 then 17 else 18 by split_ifs at n ⊢ <;> omega⟩,
      if_neg (show ¬ (landed X.toTables (D.lively .commit) false c).2.l.n = 4 by show ¬ D.l.n + 1 = 4; split_ifs at n <;> omega)]; rfl
  show Computes _ ((RunState.after false false >>= _).run (landed X.toTables (D.lively .commit) false c).2) _
  rw [StateT.run_bind, this]; exact computes_pure _
theorem ready_of {κ : PrepResult G} {ts pool} {dz : ℕ → ℕ → Fq} (h : LoadAt tt (narrowed (Early.zsOf κ D)) 2 d E)
    (least : D.l.task.afterCommit.partyList.head? = some D.l.party)
    (ti : AttemptsIs ts pool (G.params D.l.task.committee) none fun τ k => dz τ k + nth (rounded D.l.task (if D.l.task.slots = 0 then (κ.revealed τ).getD 0 else D.nx τ) 0).1 k)
    (few : ts.attempts.val.length ≤ 32) (told : ∀ τ, (pool.image τ).isSome → (κ.revealed τ).isSome)
    (hz : ∀ τ, (κ.revealed τ).isSome → ∀ k < 1280, dz τ k = D.dy (2816 * candidateOf D.l.task D.drawn τ + k)) :
    ReadyIs (coordinatorRels X.toTables) ⟨d.rid, d.digest, ts⟩ (E, pool) ∧ E.l.task = D.l.task.afterCommit ∧ leftOf d = {} := by
  have n := h.n
  obtain ⟨f1, f2, f3, -⟩ := narrowed_facts (Early.zsOf κ D)
  have et : E.l.task = D.l.task.afterCommit := h.t.trans f1
  have eh : E.l.task.committee = D.l.task.committee := by rw [et, Task.after_home]
  refine ⟨⟨h.is.sid (by omega), h.is.digest (by omega), ⟨eh ▸ ti.entered, ti.held, fun τ tr img a u => ?_⟩, few, by show 17 ≤ E.l.n; omega, h.due,
    by show E.l.task.partyList.head? = some E.l.party; rw [et, h.party, f2]; exact least, et ▸ Task.after_k _, h.small⟩, et, leftOf_clear h.is.clear.1 h.is.clear.2.1⟩
  obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (told τ (by rw [u]; rfl))
  have := ti.attempts τ tr img a u
  refine ⟨this.image, this.z.congr fun k hk => ?_, this.points⟩
  show _ = nth (E.zs τ) k
  rw [h.zs, f3, hz τ (by rw [ex]; rfl) k hk]
  simp only [Early.zsOf, ex, Option.getD_some, Option.elim_some, nth, dif_pos (show k < 5 * 256 from hk)]
end Refine.MoulinMajorityFull.Coordinator
