import Graupel.Turns.Whole.Proof.MirBatchBase
/-! Graupel with tokens: steps P1, P2 and End keep the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
namespace Ground
variable (G : Ground F Z C) {s : State E} {r : ℕ}
theorem bare_secrets {i} (h : s.secrets = G.secrets i) : (s.bare G.offset).secrets = { G.secrets i with share := 0 } := by rw [← h]; rfl
theorem batch_start (h : s.run r = .idle) (t : Task) : G.Keeps s r (.start t) := by
  intro i g l w sound hi all m cap
  unfold step thin
  rw [show (s.bare G.offset).run r = .idle from congrArg Run.bare h, h]
  dsimp only
  rw [G.bare_secrets m.secrets, m.secrets]
  dsimp only
  split_ifs with c
  swap; · exact .pure (.refuse all m)
  have cap' : w.mem.next + t.extra + 1 ≤ 2 ^ 64 := cap
  obtain ⟨hd, hh⟩ := handle_some none (r := w.mem.next) (by omega)
  simp only [old_bind, old_sample, old_pure]
  refine .draw fun st => .hash fun ap => .right (own_hash _) fun X Y d e => ?_
  have ok : i ∈ (G.task t).hon G.low.R ∧ (G.low.R.at (G.task t).target).Takes (G.task t).set ∧
      w.mem.next + (G.task t).nb < caps.blocks ∧ ∀ r, ∀ U' ∈ (w.mem.run r).task,
        G.low.N.hash (.task U') = G.low.N.hash (.task (G.task t)) → U' = G.task t := by
    refine ⟨mem_sdiff.2 ⟨c.1, hi⟩, ⟨c.2.2.2, c.2.1⟩, cap', fun n U u eq => ?_⟩
    obtain ⟨t', rfl, y⟩ := all.tasks n U u
    have := ap _ (List.mem_cons_of_mem _ y) _ (List.mem_cons_self ..) eq
    cases this; rfl
  refine (val_drawn (p := G.secrets i) hi ..).trans_le (le_trans ?_ ((val_map ..).trans ((val_wide ..).trans
    (Low.val_b1 (G := G.low) (U := G.task t) all.e ok (sound i (c.2.2.2 i c.1) hi) hh (all.lots hd (handle_snd hh).2.ge) _))).ge)
  refine Hop.avg_le_avg fun seed _ => (gives_old (gives_oracle _) _ _ _).trans_le ?_
  refine (val_pure ..).trans_le (e _ _ _ _ ?_)
  generalize hw : ({ w with
    mem := { w.mem with
      next := w.mem.next + (G.task t).nb + 1
      run := update w.mem.run w.mem.next (.sealed i (G.task t) (G.low.lot (.coin (G.low.N.hash (.task (G.task t))) i) seed).1)
      toward := update w.mem.toward w.mem.next (toward F C { G.secrets i with share := 0 } t.signers) }
    lots := setAt w.lots hd (.sealed seed) } : Under E Z C) = w'
  have nb : ((G.task t).nb : ℕ) = t.extra := rfl
  have next : w'.mem.next = w.mem.next + t.extra + 1 := by rw [← hw]; rfl
  have run (n) (ne : n ≠ w.mem.next) : w'.mem.run n = w.mem.run n := by rw [← hw]; exact update_of_ne ne ..
  have new : w'.mem.run w.mem.next = .sealed i (G.task t) (G.low.lot (.coin (G.low.N.hash (.task (G.task t))) i) seed).1 := by
    rw [← hw]; simp only [update_self]
  have lots (k : Proof.Commit.Handle (seals caps engine)) (ne : k ≠ hd) : w'.lots k = w.lots k := by rw [← hw]; exact setAt_ne _ ne _
  have old {n} (u : (w.mem.run n).task.isSome) : n < w.mem.next := by
    obtain ⟨U, u⟩ := Option.isSome_iff_exists.1 u; have := (all.spaced n U u).1; omega
  have agree (n) (u : (w.mem.run n).task.isSome) : Agree w w' n := by
    have ne := (old u).ne
    refine ⟨run n ne, by rw [← hw]; exact update_of_ne ne .., by rw [← hw], fun _ _ => by rw [← hw], fun U u k lo hi => lots k ?_⟩
    rintro rfl; have := (all.spaced n U u).1; have := (handle_snd hh).2; omega
  have sub : l ⊆ .inl (HashInput.task G.name t) :: l := List.subset_cons_self ..
  have m' := m.frame sub fun n u => agree n (task_of_seat u)
  have fr := all.fresh _ le_rfl
  refine ⟨rfl, (bare_put s r (.coinCommitted t st _ seed _)).symm, ⟨by rw [← hw]; exact all.e, next ▸ cap', fun n b => ?_, fun k b => ?_, fun n U u => ?_, fun n U u => ?_,
    fun x b => (all.inputs x (by rwa [← hw] at b)).mono sub⟩, ?_, fun n j u _ => agree n (task_of_seat u), next.le, .same (by rw [← hw])⟩
  · have f := all.fresh n (by omega)
    exact ⟨(run n (by omega)).trans f.1, by rw [← hw]; exact f.2.1, by rw [← hw]; exact f.2.2⟩
  · exact (lots k (by rintro rfl; have := (handle_snd hh).2; omega)).trans (all.lots k (by omega))
  · by_cases a : n = w.mem.next
    · subst a; rw [new] at u; cases u
      refine ⟨by omega, fun n' lt u => ?_⟩
      rw [run n' lt.ne'] at u; have := old u; omega
    · rw [run n a] at u
      have := all.spaced n U u
      refine ⟨by omega, fun n' lt u' => ?_⟩
      by_cases b : n' = w.mem.next
      exacts [b ▸ this.1, this.2 n' lt (run n' b ▸ u')]
  · by_cases a : n = w.mem.next
    · subst a; rw [new] at u; cases u; exact ⟨t, rfl, List.mem_cons_self ..⟩
    · rw [run n a] at u; obtain ⟨t', x, y⟩ := all.tasks n U u; exact ⟨t', x, sub y⟩
  · refine m'.put (g' := ⟨update g.run r w.mem.next, g.batch⟩) (x := .coinCommitted t st _ seed _) (fun r' _ => m'.runs r') m'.batches rfl (fun r' ne => update_of_ne ne ..) ?_ (fun r' _ u eq => ?_) fun _ _ => id
    · simp only [TieRun, update_self]
      refine ⟨⟨by rw [← hw]; simp only [update_self]; rfl, c.1, c.2, List.mem_cons_self ..⟩, rfl, new,
        ⟨by rw [← hw]; exact fr.2.1, by rw [← hw]; exact fr.2.2, fun a _ k u => ?_⟩, hd, hh, by rw [← hw]; exact setAt_same ..⟩
      refine (lots k ?_).trans (all.lots k (by rw [(handle_snd u).2]; omega))
      rintro rfl; cases (handle_snd u).1.symm.trans (handle_snd hh).1
    · simp only [update_self] at eq
      exact (old (task_of_seat (m.seat_early u))).ne eq
theorem batch_commitments {t st tid o c} (h : s.run r = .coinCommitted t st tid o c) (L) : G.Keeps s r (.coinCommitments L) := by
  intro i g l w sound hi all m cap
  have early : (s.run r).Early := by rw [h]; trivial
  have tie := m.runs r
  unfold step thin
  rw [show (s.bare G.offset).run r = .coinCommitted t 0 tid 0 c from congrArg Run.bare h, h]
  dsimp only
  rw [G.bare_secrets m.secrets, m.secrets]
  dsimp only
  split_ifs with b
  swap; · exact .pure (.stop all m early (.refl ..) (List.Subset.refl _) rfl rfl)
  rw [h] at tie
  obtain ⟨h1, h2, h3, h4, hd, hh, lot⟩ := tie
  intro X Y d e
  refine (val_pure ..).trans_le (le_trans (e _ _ _ _ ?_) ((val_map ..).trans ((val_wide ..).trans
    (Low.val_b2 (G := G.low) h3 b.2 hh lot _))).ge)
  have a : Touch w { w.running (g.run r) (.listed i (G.task t) L) with lots := setAt w.lots hd .opened } (g.run r) :=
    have x := touch_running (w := w) (n := g.run r) (x := .listed i (G.task t) L) (by rw [h3]; rfl)
    ⟨rfl, rfl, x.other, x.task, fun U _ k far => setAt_ne _ (by rintro rfl; have := (handle_snd hh).2; omega) _⟩
  have o := m.offRun all early a (List.Subset.refl _)
  refine ⟨rfl, (bare_put s r (.coinOpened t st tid _ L)).symm, all.touch a (by rw [h3]; rfl) (List.Subset.refl _) fun _ => .inl,
    m.put o.1 o.2 rfl (fun _ _ => rfl) ?_ (fun r' ne u eq => ne (m.early _ _ u early eq)) fun _ _ => id,
    all.frame a (m.seat_early early), Nat.le_add_right .., .same rfl⟩
  refine ⟨h1, h2, by simp only [Floor.running, update_self], ⟨h4.1, h4.2.1, fun k has x u => (setAt_ne _ ?_ _).trans (h4.2.2 k has x u)⟩, b.1⟩
  rintro rfl; cases (handle_snd u).1.symm.trans (handle_snd hh).1
theorem batch_bodies {rid} (h : s.run r = .bound rid) (x) : G.Keeps s r (.bodies x) := by
  intro i g l w sound hi all m cap
  unfold step thin
  rw [show (s.bare G.offset).run r = .bound rid from congrArg Run.bare h, h]
  dsimp only
  rw [G.bare_secrets m.secrets, m.secrets, show (s.bare G.offset).batch rid = (s.batch rid).map Batch.bare from rfl]
  rcases hb : s.batch rid with _ | ⟨t, kept⟩ | _ | _
  · exact .pure (.refuse all m)
  rotate_left
  · exact .pure (.refuse all m)
  · exact .pure (.refuse all m)
  rw [show (some (Batch.committed t kept)).map Batch.bare = some (.committed t fun a => (kept a).map fun v => (v.1.bare, v.2)) from rfl]
  have live : s.Live rid := ⟨_, hb, nofun⟩
  obtain ⟨h1, B, h2, h3, h4, h5⟩ := m.batches rid _ hb
  dsimp only
  have same : (∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ lowBits (drop #t.signers) (x a).1 = (x a).1 ∧
      ((kept a).map fun v => (v.1.bare, v.2)).elim ((x a).1 = 0)
      fun v => (x a).2 (G.secrets i).id = some v.2) ↔ ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧
      lowBits (drop #t.signers) (x a).1 = (x a).1 ∧ (kept a).elim ((x a).1 = 0)
      fun v => (x a).2 (G.secrets i).id = some v.2 := forall_congr' fun a => by cases kept a <;> rfl
  by_cases c : ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧
      lowBits (drop #t.signers) (x a).1 = (x a).1 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 (G.secrets i).id = some v.2
  swap
  · rw [if_neg c, if_neg (mt same.1 c)]; exact .pure (.drop all m live (.refl ..) (List.Subset.refl _) rfl rfl)
  rw [if_pos c, if_pos (same.2 c)]
  refine Sim.hash (k := fun v => Pure.pure _) fun ap => ?_
  have ok : ∀ a ∈ B.asked, ∃ y z, w.mem.tries (g.batch rid) a = .fixed y z ∧ (x a).2 i = some z := fun a u => by
    obtain ⟨⟨L, coin, rfl⟩, -⟩ := h3
    obtain ⟨v, y⟩ := Option.isSome_iff_exists.1 ((h4 a).2 (mem_filter.1 u).2)
    have z := (c a).2.2; rw [y] at z
    exact ⟨_, _, (h5 a v y).1, z⟩
  refine .ask (Low.val_ready (G := G.low) h2 ok) (.right (own_hash _) (.pure ?_))
  have a : Touch w (w.running (g.batch rid) (.ready i B x)) (g.batch rid) := touch_running (by rw [h2]; rfl)
  have sub : l ⊆ .inl (HashInput.bodies rid x) :: l := List.subset_cons_self ..
  have o := m.offBatch all live a sub
  have free := m.free (rid := rid) (by rw [hb]; nofun) (by rintro ⟨_, _, _, _, u⟩; rw [hb] at u; cases u)
  refine ⟨rfl, ?_, all.touch a (by rw [h2]; rfl) sub fun _ => .inl,
    m.store free (fun r' _ => o.1 r' (free r')) o.2 rfl (fun _ _ => rfl) (.inl rfl) ?_,
    all.frame a (m.seat_live live), Nat.le_add_right .., .same rfl⟩
  · rw [bare_store, bare_put]
    refine congrArg (fun k => State.store _ rid (.ready t _ x k)) (funext fun a => ?_)
    simp only [Option.map_map]; rfl
  · refine ⟨h1.keep sub rfl, B, by simp only [Floor.running, update_self], h3.mono sub, fun a => (c a).1, rfl, List.mem_cons_self ..,
      fun a k u => ?_⟩
    obtain ⟨v, y, rfl⟩ := Option.map_eq_some_iff.1 u
    exact ⟨v.2, h5 a v y⟩
end Ground
end Graupel.Turns.Whole.Mirror
