import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallAmong
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStopCore
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallGame
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (corrupt_at ok_bears)
variable {w : Both W} {m : ℕ} {j : Party G}
namespace Both
theorem Falls.stands (h : w.Falls m j) {i} : (w.S.log.add (.corrupt j)).Corrupt i ↔ i ∈ w.F ++ [j] := by
  let _ := OnBytes.Core.at' w.F
  rw [List.mem_append, List.mem_singleton, ← corrupt_at, ← h.inv.static.bad, ← h.inv.static.log, or_comm]
  exact List.mem_cons.trans (or_congr_left ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩)
/-- No open hash lies at the commit round or after it in a batch that fails at the fall. -/
theorem Falls.before (h : w.Falls m j) {k o v H root} (a : @At (OnBytes.Core.at' w.F) G W w k o v H) (b : isBatch o.t) (op : @Open (OnBytes.Core.at' w.F) G W w k o v H)
    (r : w.B.roots.lookup o.x.rid = some (o.t, root)) (wh : @Books.Whole G W w.B (OnBytes.Core.at' (w.F ++ [j])) .failed o.x.rid o.t.parties) :
    H.length + 1 < OnBytes.Core.lockAt o.t := by
  let _ := OnBytes.Core.at' w.F
  by_cases ne : H = []
  · subst ne; unfold OnBytes.Core.lockAt; split <;> simp
  obtain ⟨i, run, x, y, n, notes, e, e'⟩ := (h.inv.runs.roots _ _ _ r).2.2.1
  obtain ⟨g, mg, c, ln⟩ := h.budget.2 o.t o.x.rid ⟨i, run, x, y, n, notes, .tail _ e, e'⟩
  replace mg : g ∈ o.t.signers := by obtain ⟨_, _, _, e⟩ := batch_iff.1 b; rw [e] at mg ⊢; exact mg
  have st := mt h.stands.2 c
  obtain ⟨f, ef, -⟩ := wh g (mem_sdiff.2 ⟨signers_sub mg, mt corrupt_at.1 st⟩)
  exact h.inv.early h.apart.seen (mem_sdiff.2 ⟨mg, fun c => st (List.mem_append_left _ (corrupt_at.1 c))⟩) ln a ne op (by rw [Books.Gave, ef]; rfl)
/-- The run of a standing party in a batch that fails at the fall waits before the commit round. -/
theorem Falls.waiting (h : w.Falls m j) {rid k f} (my : ((Label.failed, rid, k), f) ∈ w.ripe j) : ∃ o v H p root, @At (OnBytes.Core.at' w.F) G W w k o v H ∧
    o.x.rid = rid ∧ isBatch o.t ∧ k ∉ w.F ++ [j] ∧ w.B.base.lookup (rid, k) = some p ∧
    @Mirror (OnBytes.Core.at' (w.F ++ [j])) G (gone w.F w.z j) (firstOf root o.x.rid) (fun _ => False) p (w.A o H).2 ∧ w.Sent o H ∧
    H.length + 1 < OnBytes.Core.lockAt o.t := by
  let _ := OnBytes.Core.at' w.F
  have A := h.apart.seen
  obtain ⟨sh, st, wh⟩ := mem_ripe.1 my
  obtain ⟨e, nw⟩ := h.mem_shut.1 sh
  have hk : k ∉ G.corrupt := fun c => st (List.mem_append_left _ (corrupt_at.1 c))
  obtain ⟨o, v, H, a, bt, rfl, kn, -, -, -, fo, -⟩ := h.inv.records.fail rid k f hk e
  replace wh : @Books.Whole G W w.B (OnBytes.Core.at' (w.F ++ [j])) .failed o.x.rid o.t.parties := fo.1 ▸ wh
  replace nw : ¬ w.B.Whole .failed o.x.rid o.t.parties := fo.1 ▸ nw
  obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 ((h.inv.runs.dealt (o.x.rid, k)).1 (a.1 ▸ kn.1 (everyone_batch bt ▸ a.mem)))
  obtain ⟨o', root, v', H', r, -, a', er, -, -, u⟩ := h.inv.runs.base _ _ _ hk ep
  have et : o'.t = o.t := (a'.rid A a er).1
  have bt' : isBatch o'.t := et ▸ bt
  obtain ⟨op, sn, -, -, u⟩ := u (Option.eq_none_iff_forall_ne_some.2 fun κ c => by
    obtain ⟨⟨t₀, n, q, -, -, -, wh'⟩, -⟩ := h.inv.records.failed _ _ _ c
    obtain ⟨n', -, -, q', -⟩ := a.named
    cases (Hashed.rid.inj (A.eq q q')).1
    exact nw wh')
  have lt := h.before a' bt' op (er ▸ r) (er ▸ et ▸ wh)
  have ad := admits bt' a'.2.2.1 a'.mem
  have ne : o'.x.i ≠ j := fun c => st (List.mem_append_right _ (List.mem_singleton.2 (a'.1.symm.trans c)))
  refine ⟨o', v', H', p, root, a', er, bt', st, ep, ?_, sn, lt⟩
  rw [if_neg (not_not.2 bt')] at u
  split_ifs at u
  · obtain ⟨r, -, th, -, rd, -⟩ := u
    rw [Both.A, run_batch bt'] at rd
    have := (OnBytes.Core.ready_stage ad ((sent_batch bt').1 sn) rd).1
    rw [flat_length] at this; omega
  obtain ⟨b, eb, seat, -, -, ph⟩ := ((sent_batch bt').1 sn).fine ad
  rw [← run_batch bt'] at eb ph
  exact er ▸ OnBytes.Core.Mirror.gone u.2 ⟨fun c mc => by cases eb.symm.trans mc; exact seat ▸ ne, fun c mc => (ph c mc).1 ▸ ne⟩
theorem Falls.closing (h : w.Falls m j) (u : Shelf G) : ∃ fd V, w.Ended j fd V ∧ ∀ b : Books W, b.base = w.B.base → b.failed = w.B.failed →
    @acts (OnBytes.Core.at' (w.F ++ [j])) G _ W w.g (closing w.F (w.stocked j)) b (w.d, gone w.F w.z j, u, w.used) =
      .pure ((⟨⟩, { b with failed := fd }), w.d, (V, (gone w.F w.z j).2), u, w.used) := by
  have st := @Inv.static (OnBytes.Core.at' w.F) G W w m h.inv
  have rn := @Inv.runs (OnBytes.Core.at' w.F) G W w m h.inv
  let L := (w.ripe j).filter (·.1.1 matches .failed)
  have mem {y} : y ∈ L ↔ y ∈ w.ripe j ∧ y.1.1 = .failed := by
    rw [List.mem_filter]; exact and_congr_right' (by cases y.1.1 <;> simp)
  have wait {y} (my : y ∈ L) := h.waiting (rid := y.1.2.1) (k := y.1.2.2) (f := y.2) (by obtain ⟨a, e⟩ := mem.1 my; rw [← e]; exact a)
  have same {k o o' v v' H H'} (a : @At (OnBytes.Core.at' w.F) G W w k o v H) (a' : @At (OnBytes.Core.at' w.F) G W w k o' v' H') (e : o'.x.rid = o.x.rid)
      (b : isBatch o.t) : o'.t = o.t ∧ streams w.g w.K o' = streams w.g w.K o := by
    let _ := OnBytes.Core.at' w.F
    obtain ⟨et, r⟩ := a'.rid h.apart.seen a e
    exact ⟨et, by rw [streams_batch b, streams_batch (et ▸ b), a.1, a'.1, e, ((r rfl).2.2.2 (et ▸ b)).1]⟩
  have facts {k o v H} (a : @At (OnBytes.Core.at' w.F) G W w k o v H) : o.x.i = k ∧ o.t.Ok ∧ o.x.i ∈ everyone o.t := ⟨a.1, a.2.2.1, a.1 ▸ a.2.2.2.1⟩
  let _ := OnBytes.Core.at' (w.F ++ [j])
  obtain ⟨V, fd, r, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := acts_endings (W := W) (g := w.g) (K := w.K) (d := w.d) (z := gone w.F w.z j) (u := u) (used := w.used)
    (ok_bears h.fit h.bears) L (·.1.2) (fun y => (w.B.base.lookup y.1.2).elim 0 (·.no))
    (fun y κ => ∀ o v H, @At (OnBytes.Core.at' w.F) G W w y.1.2.2 o v H → o.x.rid = y.1.2.1 → ∀ i ∈ o.t.parties, κ i = streams w.g w.K o i)
    (List.Nodup.map_on (fun a ma c mc e => List.inj_on_of_nodup_map h.ripe_nodup (mem.1 ma).1 (mem.1 mc).1 (Prod.ext ((mem.1 ma).2.trans (mem.1 mc).2.symm) e))
      ((List.Nodup.of_map _ h.ripe_nodup).filter _))
    (fun a ma c mc e => by
      obtain ⟨-, -, -, p, -, -, -, -, -, e₁, -⟩ := wait ma; obtain ⟨-, -, -, p', -, -, -, -, -, e₂, -⟩ := wait mc
      obtain ⟨t, root, r₁, n₁⟩ := @Runs.based (OnBytes.Core.at' w.F) G W w rn _ _ _ e₁
      obtain ⟨t', root', r₂, n₂⟩ := @Runs.based (OnBytes.Core.at' w.F) G W w rn _ _ _ e₂
      simp only [show w.B.base.lookup a.1.2 = some p from e₁, show w.B.base.lookup c.1.2 = some p' from e₂, Option.elim_some] at e
      have := @Runs.once (OnBytes.Core.at' w.F) G W w rn _ _ _ _ _ _ _ _ _ r₁ r₂ n₁ (e ▸ n₂)
      exact Prod.ext this.1 this.2)
    (Tidy.gone (@Static.tidy (OnBytes.Core.at' w.F) G W w m st) j) w.B.base w.B.failed fun a ma => by
      obtain ⟨o, v, H, p, root, a', e₁, bt, hi, e₂, mi, sn, lt⟩ := wait ma
      obtain ⟨f₁, f₂, f₃⟩ := facts a'
      refine ⟨o, H, p, root, by rw [e₁, f₁], ⟨f₂, f₃, f₁ ▸ mt corrupt_at.1 hi⟩, bt, e₂, by rw [show w.B.base.lookup a.1.2 = some p from e₂]; rfl, mi, sn, lt,
        fun κ tr o' v' H' a'' e i mi => ?_⟩
      obtain ⟨et, es⟩ := same a' a'' (e.trans e₁.symm) bt
      rw [es]; exact tr i (et ▸ mi)
  refine ⟨fd, V, ⟨q₁, q₂.trans OnBytes.Core.gone_length, fun k => (q₃ k).trans (gone_leaders k).le, q₄, q₅,
    fun c n => q₇ c fun a ma e => n a.2 ?_, fun rid k f my => q₈ _ (mem.2 ⟨my, rfl⟩), fun e => (q₆ e).imp_right fun c => ?_⟩, fun b e₁ e₂ => ?_⟩
  · obtain ⟨u, v⟩ := mem.1 ma; rw [← e, ← v]; exact u
  · obtain ⟨a, ma, n⟩ := c
    obtain ⟨-, -, -, p, -, -, -, -, -, e₁, -⟩ := wait ma
    obtain ⟨u, v⟩ := mem.1 ma
    exact ⟨a.1.2, p, a.2, by rw [← v]; exact u, e₁, by rwa [show w.B.base.lookup a.1.2 = some p from e₁] at n⟩
  · exact (acts_then _ (r b e₁ e₂)).trans (acts_pure ..)
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
