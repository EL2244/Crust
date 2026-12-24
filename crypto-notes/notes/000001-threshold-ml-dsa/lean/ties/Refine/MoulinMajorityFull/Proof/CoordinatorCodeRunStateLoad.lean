import Refine.MoulinMajorityFull.Proof.BatchLoad
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateOnline
open MoulinMajority
open moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {d : Relay} {D : RunState G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'

structure LoadAt (tt : MoulinMajority.Task G) (D₀ : RunState G) (k : ℕ) (d : Relay) (D : RunState G) : Prop where
  (is : RunStateIn tt d D) (t : D.l.task = D₀.l.task) (start : D.l.start = 0) (n : D.l.n = 17 + k) (attempts : D.l.attempts = 0) (due : D.due = none)
  (small : D.l.live ≤ 32 ∧ D.l.taken ≤ 32) (key : D.key = D₀.key) (zs : D.zs = D₀.zs) (party : D.l.party = D₀.l.party)
  (plain : D.l.task.slots = 0)
theorem AtRunState'.load_fields (hb : ByteBlame.Road.Batch t) (k0 : t.slots = 0) : t.rounds.getD 17 [] = [.batched "load" (false, 2816)] ∧
    t.rounds.getD 18 [] = [.echo "loaded" t.partyList t.partyList [(false, t.groups 2816)] []] := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, rfl⟩ := hb.form; exacts [⟨rfl, rfl⟩, nomatch k0]
theorem LoadAt.one {D₀} (h : LoadAt tt D₀ 0 d D) : Stage D .other (.batched "load" (false, 2816)) := by
  have := h.n; have := h.start; have := h.attempts; have := h.small
  refine ⟨?_, by omega, by omega, by omega, by omega, ⟨by omega, h.small⟩, h.plain⟩
  show (if D.l.attempts = 0 then D.l.task.rounds.getD D.l.n [] else _) = _
  rw [if_pos h.attempts, h.n, (load_fields h.is.group.batch h.plain).1]
theorem LoadAt.two {D₀ P} (h : LoadAt tt D₀ 0 d D) (a : Follows D P D.l.live) :
    Stage P .other (.echo "loaded" D.l.task.partyList D.l.task.partyList [(false, D.l.task.groups 2816)] []) := by
  have := h.n; have := h.start; have := h.attempts; have := h.small
  have := a.n; have := a.start; have := a.attempts; have := a.taken
  refine ⟨?_, by omega, by omega, by omega, by omega, ⟨by omega, a.live'.le.trans h.small.1, by omega⟩, a.t ▸ h.plain⟩
  show (if P.l.attempts = 0 then P.l.task.rounds.getD P.l.n [] else _) = _
  rw [if_pos (by omega), a.t, show P.l.n = 18 by omega, (load_fields h.is.group.batch h.plain).2]
theorem LoadAt.fin {D₀ d' P E} (h : LoadAt tt D₀ 0 d D) (a : Follows D P D.l.live) (b : Follows P E P.l.live) (e : RunStateIn tt d' E) (due : E.due = none) :
    LoadAt tt D₀ 2 d' E := by
  have := h.n; have := h.start; have := h.attempts; have := h.small
  have := a.n; have := b.n; have := a.start; have := b.start; have := a.attempts; have := b.attempts; have := a.live'; have := b.live'; have := b.taken
  exact ⟨e, b.t.trans (a.t.trans h.t), by omega, by omega, by omega, due, ⟨by omega, by omega⟩, b.key.trans (a.key.trans h.key),
    b.zs.trans (a.zs.trans h.zs), b.party.trans (a.party.trans h.party), by rw [b.t, a.t]; exact h.plain⟩
variable [X : MoulinMajority.Rust.Ext]
theorem LoadAt.meets {D₀} (h : LoadAt tt D₀ 0 d D) (hi : i ∈ D.l.task.parties) (keep xv) (points : alloc.vec.Vec field.Fp) (pt : points.val = []) (count : Usize)
    {k} (ec : count.val = k) (ek : k = 2816) (names : Array wire.Name 2#usize) (en : names.val = [.Load, .Loaded]) :
    Meets X.toTables (runStateLine tt) endKind (open.spread_and_list field.Fp.Insts.Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener d names points count)
      ((lateP role keep serve (openBatched D.l.task i (k, 0) xv 0 .other)).run D) (runStateLine tt d) fun r x' v => LoadAt tt D₀ 2 x' v.2 ∧
        ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ Goods fpLaws vals.val ∧ vals.val.map fpLaws.val = halfRow halfP y.1 k := by
  subst ec
  refine meets_weaken (runState_spread_and_list_meets sided_p h.is (step := .other) count rfl (by rw [ek]; exact h.one)
    (fun c f => by rw [ek]; exact h.two (follows _ D .other true c f)) h.due (by omega) (by omega) hi names en points pt keep serve xv) (fun _ _ a => a) ?_
  rintro r d' _ ⟨e', vals, y, c, f, c', g, rfl, rfl, a⟩
  exact ⟨h.fin (follows _ D .other true c f) (follows _ _ .other false c' g) e' rfl, vals, y, rfl, rfl, a⟩
theorem runState_load_laws (tt : MoulinMajority.Task G) (D₀ : RunState G) (hi : i ∈ D₀.l.task.parties) (keep) :
    Batch.LoadLaws Moulin_majority_fullOpenOpener (runStateLine tt) role (RunStateAt tt D₀.l.task) (LoadAt tt D₀) D₀.l.task i keep serve false where
  rel _ _ _ h := ⟨h.is, h.t, by have := h.n; omega, by have := h.start; omega⟩
  spreadList d D xv points h pt := by
    rw [← h.t] at hi ⊢
    exact h.meets hi keep xv points pt _ (by simp [dist.COORDINATES]) rfl _ rfl
  matrix D rho := (computes_ora _).bind (computes_pure _)
end Refine.MoulinMajorityFull.Coordinator
