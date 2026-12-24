import MoulinMajority.Sealed.Adaptive.Witness.Turns
import MoulinMajority.Sealed.Adaptive.Witness.Aside
/-! # All turns, across falls and beside copies -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sealed.Seen (whole)
open MoulinMajority.Sealed.Seen.Any (request)
open Shared.Games Moulin.Proof
variable {G : Setup} {D : Form G Unit} {F : MoulinMajority.Sealed.Form (Old G) Unit} {o : Tables G} {K : Party G × Party G → Dig}
  {st : Party G → MoulinMajority.Sealed.Store (Old G)} {dec : Bytes → MoulinMajority.Sealed.Inner (Old G)} {key : MoulinMajority.KeyInfo} {v : ℕ → Vals} {T : MoulinMajority.Table (Old G)}
  {r : ℕ → MoulinMajority.Broadcast (Old G)} {N n : ℕ} {κ : MoulinMajority.PrepResult (Old G)} {p : Party G → MoulinMajority.ReadyBatch} {cw cz : ℕ → Vals} {P : Pick}
  {l : List MoulinMajority.KeyInfo} {x : Held G} {z : Both D} {j₀ : Party G} {w₀ : Config (layered D)} {s : Times G}

/-- The copy b of machine i: its original has stepped from the same state, and the copy rests or has taken End. -/
structure Twin (s : Times G) (n : ℕ) (z : Both D) (i : Party G) (b : Proc G) : Prop where
  can : Stoppable b
  from' : ∃ a ∈ (z.held i).2.procs 0, Stays b a
  stepped : ∃ run x y, .step i run (.inr (.give 0 x)) (y, some (b.t, b.rid, b.age)) [] ∈ z.w.log.events
  rests : (∀ m ∈ s.stop i, m < 2 ∨ n ≤ m) → (z.held i).2.procs 1 = some b
  stopped : ∀ m ∈ s.stop i, 2 ≤ m → m < n → ∃ y, .step i 0 (.inr (.give 1 .stop)) (.sealed y, some (b.t, b.rid, b.age)) [] ∈ z.w.log.events
variable (F o K st dec key v T r N κ p l w₀ s) in
/-- The state before turn n. -/
structure Stage (n : ℕ) (x : Held G) (z : Both D) : Prop where
  facts : ∃ c, Facts (F := F) o K st dec key v T r N κ p l n c x ∧ Rel z c
  kept : Kept (whole (Old G) key 4).up s.copied (upRequest (request F key l)) w₀ z
  taken : ∀ i, (z.d i).isSome ↔ ∃ k ∈ s.fall i, k < n
  shown : ∀ i, ∀ k ∈ s.fall i, 2 ≤ k → k < n → ∃ a ∈ (z.w.state i).2.procs 0, Inside N k a
  rid : 2 ≤ n → ∀ i, ∃ a ∈ (z.held i).2.procs 0, a.depth ≠ 0 ∧ a.rid = x.rid
  approved : N + 3 < n → ∀ i, ¬ (z.d i).isSome → z.w.log.Started i 1 (.sign (upRequest (request F key l)))
  single : n ≤ 2 → ∀ i, (z.held i).2.procs 1 = none
  twin : 2 < n → ∀ i ∈ s.copied, s.fall i = none → ∃ b, Twin s n z i b
theorem Stage.next (hm : Matches F D) (S : MoulinMajority.Sealed.Seen.Any.Scene F (down o) K st dec key v T r N κ p cw cz P l) (hn : n < N + 10)
    (h : Stage F o K st dec key v T r N κ p l w₀ s n x z) : ∃ x' z', runs o (before D s n >>= fun _ => turn D (course F dec key N l j₀) x n) z = (x', z') ∧
      Stage F o K st dec key v T r N κ p l w₀ s (n + 1) x' z' := by
  have long := S.plays.long
  obtain ⟨c, f, rel⟩ := h.facts
  obtain ⟨_, z₁, e₁, k₁, l₁, loc⟩ := before_runs (o := o) (n := n) h.kept fun i u v => by
    obtain ⟨k, m, lt⟩ := (h.taken i).1 v
    cases u.symm.trans m; exact lt.false
  have rel₁ : Rel z₁ c := fun i => ⟨(loc i).same.1.trans (rel i).1, (loc i).same.2.1.trans (rel i).2.1, (loc i).same.2.2.trans (rel i).2.2⟩
  obtain ⟨x', z', c', e, f', k', rel', mv, rid, app⟩ := turn_step (j₀ := j₀) hm S hn f k₁ rel₁
  have tk (i) : (z'.d i).isSome ↔ ∃ k ∈ s.fall i, k < n + 1 := by
    rw [mv.taken, (loc i).taken, h.taken]
    exact ⟨fun u => u.elim (fun ⟨k, m, lt⟩ => ⟨k, m, by omega⟩) fun m => ⟨n, m, by omega⟩,
      fun ⟨k, m, lt⟩ => (Nat.lt_succ_iff_lt_or_eq.1 lt).imp (fun u => ⟨k, m, u⟩) fun u : k = n => u ▸ m⟩
  have up {z : Both D} {c : Config (MoulinMajority.Sealed.layered F)} (rel : Rel z c) {i a} (m : a ∈ (c.state i).2.procs 0) : a.up ∈ (z.held i).2.procs 0 := by
    rw [(rel i).2.2, Option.mem_def.1 m]; rfl
  refine ⟨x', z', (runs_then o e₁).trans e, ⟨c', f', rel'⟩, k', tk, fun i k m two lt => ?_, fun two i => ?_, fun u i v => ?_, fun u i => ?_, fun u i m nf => ?_⟩
  · have t₁ : (z₁.d i).isSome := mv.taken i ▸ (tk i).2 ⟨k, m, lt⟩
    rw [(mv.later.frozen i t₁).1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · rw [(l₁.frozen i ((h.taken i).2 ⟨k, m, lt⟩)).1]; exact h.shown i k m two lt
    · obtain ⟨a, ma, ins, -⟩ := f.inside two i
      rw [(loc i).shown m fun v => by obtain ⟨k', m', lt⟩ := (h.taken i).1 v; cases m.symm.trans m'; exact lt.false]
      exact ⟨_, up rel ma, ins⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 two with two | rfl
    · obtain ⟨a, ma, d, e⟩ := h.rid two i
      obtain ⟨a', ma', st, -⟩ := mv.stays i a ((loc i).same.2.2.trans ma)
      exact ⟨a', ma', (st.deep d).1, (st.deep d).2.1.trans (e.trans (rid two).symm)⟩
    · obtain ⟨a, ma, e, -⟩ := f'.two rfl i
      obtain ⟨a', ma', -, d⟩ := f'.inside le_rfl i
      cases ma.symm.trans ma'
      exact ⟨_, up rel' ma, by rwa [up_depth], e⟩
  · rw [mv.taken] at v
    rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | u
    · obtain ⟨y, n, m⟩ := h.approved u i fun x => v ((loc i).taken.2 (.inl x))
      exact ⟨y, n, (l₁.trans mv.later).events.subset m⟩
    · exact app u.symm i v
  · rw [mv.others i 1 one_ne_zero]; exact (loc i).early (by omega) (h.single (by omega) i)
  · have nt : ¬ (z.d i).isSome := fun v => by obtain ⟨k, m, -⟩ := (h.taken i).1 v; rw [nf] at m; cases m
    have nt₁ : ¬ (z₁.d i).isSome := fun v => ((loc i).taken.1 v).elim nt (by rw [nf]; nofun)
    have ev := (l₁.trans mv.later).events
    rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | rfl
    · obtain ⟨b, can, ⟨a, ma, st⟩, ⟨run, y, y', step⟩, rests, stopped⟩ := h.twin u i m nf
      obtain ⟨a', ma', st', -⟩ := mv.stays i a ((loc i).same.2.2.trans ma)
      have tw := fun u' => (loc i).twin nf nt b can ((if_neg (by omega)).mpr u')
      refine ⟨b, can, ⟨a', ma', st.trans st'⟩, ⟨run, y, y', ev.subset step⟩, fun q => ?_, fun k mk two lt => ?_⟩
      · have := tw (rests fun k mk => (q k mk).imp_right (by omega))
        rw [if_neg fun e => by have := q n e; omega] at this
        rwa [mv.others i 1 one_ne_zero]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
        · exact (stopped k mk two lt).imp fun _ e => ev.subset e
        · have := tw (rests fun k' mk' => by cases mk.symm.trans mk'; exact .inr le_rfl)
          rw [if_pos (Option.mem_def.1 mk)] at this
          exact this.imp fun _ e => mv.later.events.subset e
    · obtain ⟨a, ma, -, cm⟩ := f.two rfl i
      obtain ⟨a', ma', ⟨lv, wt, -⟩, d⟩ := f.inside le_rfl i
      cases ma.symm.trans ma'
      have can : Stoppable a.up := ⟨lv, (wt (by omega)).1, by rwa [show a.up.memory = upMemory a.memory from rfl, up_commits, upMemory, Option.isSome_map], by rwa [up_depth]⟩
      have tw := (loc i).twin nf nt a.up can ((if_pos ⟨rfl, m⟩).mpr ⟨h.single le_rfl i, up rel ma⟩)
      obtain ⟨a', ma', st', step⟩ := mv.stays i a.up ((loc i).same.2.2.trans (up rel ma))
      obtain ⟨a₃, m₃, ⟨-, w₃, -⟩, -⟩ := f'.inside (by omega) i
      cases ma'.symm.trans (up rel' m₃)
      have d₁ := (wt (by omega)).2; have d₃ := (w₃ (by omega)).2
      obtain ⟨run, y, y', step⟩ := step (by omega) (by omega) nt₁
      rw [st'.t, (st'.deep can.2.2.2).2.1] at step
      refine ⟨a.up, can, ⟨_, ma', st'⟩, ⟨run, y, y', step⟩, fun q => ?_, fun k mk two lt => ?_⟩
      · rw [if_neg fun e => by have := q 2 e; omega] at tw
        rwa [mv.others i 1 one_ne_zero]
      · obtain rfl : k = 2 := by omega
        rw [if_pos (Option.mem_def.1 mk)] at tw
        exact tw.imp fun _ e => mv.later.events.subset e
theorem turns_run (hm : Matches F D) (S : MoulinMajority.Sealed.Seen.Any.Scene F (down o) K st dec key v T r N κ p cw cz P l) (h₀ : w₀.log.events = [])
    (hs : ∀ i, w₀.state i = (upStore (st i), {})) : ∀ n ≤ N + 10, ∃ x z, runs o (turns D (course F dec key N l j₀) s n) ⟨fun _ => none, w₀⟩ = (x, z) ∧
      Stage F o K st dec key v T r N κ p l w₀ s n x z
  | 0, _ => by
    have no {e} : e ∉ w₀.log.events := by rw [h₀]; exact List.not_mem_nil
    have held (i) : (⟨fun _ => none, w₀⟩ : Both D).held i = (upStore (st i), {}) := hs i
    refine ⟨{}, ⟨fun _ => none, w₀⟩, rfl, ⟨_, ⟨fun _ => rfl, nofun, nofun, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, [], rfl, fun _ => rfl⟩,
      fun i => by rw [held]; exact ⟨rfl, rfl, rfl⟩⟩, ⟨fun i => ⟨fun u => (no u).elim, nofun⟩, rfl, fun _ => ⟨rfl, rfl⟩, fun i p a m => ?_, fun _ _ _ _ _ _ _ _ m => (no m).elim,
      fun _ _ _ ⟨_, _, m⟩ => (no m).elim, fun i _ _ _ => by rw [held], fun g _ _ rid => ?_⟩, fun i => by simp, by omega, by omega, by omega, fun _ i => by rw [held], by omega⟩
    · rw [held] at m; cases m
    · rw [ages, h₀]; exact ⟨List.nodup_nil, nofun⟩
  | n + 1, hn => by
    obtain ⟨x, z, e, h⟩ := turns_run hm S h₀ hs n (by omega)
    obtain ⟨x', z', e', h'⟩ := h.next (j₀ := j₀) hm S (by omega)
    exact ⟨x', z', (runs_then o e).trans e', h'⟩
end MoulinMajority.Adaptive.Sealed.Witness
