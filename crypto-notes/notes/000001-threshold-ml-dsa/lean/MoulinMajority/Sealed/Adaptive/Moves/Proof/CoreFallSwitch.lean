import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallSwitchNames
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallAmong
/-! # A fall: the relation at the new set of fallen parties -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows lookup_of_mem)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (corrupt_at mem_at_snoc ok_bears)
variable {G : Setup} {W : Gear G} {w : Both W} {m : ℕ} {j : Party G}
theorem mirror_beside [Bad] {z : GameState G} {V : World G} {r₁ sp p mem} (v : OnBytes.Core.Mirror z r₁ sp p mem) (e : V.runs[p.no]? = z.1.runs[p.no]?)
    (tables : V.tables = z.1.tables) : OnBytes.Core.Mirror (V, z.2) r₁ sp p mem := by
  unfold OnBytes.Core.Mirror at v ⊢; split
  all_goals simp only [*] at v ⊢
  · simpa only [World.own, tables, e] using v
  · exact v
namespace Both
/-- The budget after the fall names a good party for each session. -/
theorem Falls.ahead (h : w.Falls m j) : @Beyond (OnBytes.Core.at' w.F) G W w (w.past j) := by
  have ok := ok_bears h.fit h.bears
  let _ := OnBytes.Core.at' w.F
  refine ⟨fun i mi => mem_at_snoc.2 (.inl mi), fun rid t root e => ?_, fun _ => @honest_old (w.next j) G ok _, fun _ => @honest_storer (w.next j) G ok _⟩
  obtain ⟨-, -, ⟨i, run, x, y, n, notes, q, q'⟩, -⟩ := h.inv.runs.roots rid t root e
  obtain ⟨g, mg, c, nd⟩ := h.budget.2 t rid ⟨i, run, x, y, n, notes, .tail _ q, q'⟩
  refine ⟨g, mem_sdiff.2 ⟨by rwa [guards, isBatch_iff], fun u => c ?_⟩, nd⟩
  rcases mem_at_snoc.1 u with u | rfl
  exacts [.tail _ (h.inv.static.log ▸ (h.inv.static.bad g).2 u), .head _]
theorem Falls.switch (h : w.Falls m j) {fd V} (e : w.Ended j fd V) {u : Shelf G} (sown : u.sown = w.u.sown) (listed : u.listed = w.u.listed)
    (st : Stocked (narrow w.g) w.s.names (w.F ++ [j]) u) : @Wide (OnBytes.Core.at' (w.F ++ [j])) G W (w.fell j fd V u) m (fun _ _ => False) (w.Ripe j) := by
  let _ := OnBytes.Core.at' w.F
  have ripe {l v k f} : ((l, v, k), f) ∈ w.ripe j ↔ w.B.formed.lookup (l, v, k) = some f ∧ k ∉ w.past j ∧ ¬ w.B.Free ((l, v, k), f) ∧
      @Books.Free G W w.B (w.next j) ((l, v, k), f) := by
    rw [mem_ripe, h.mem_shut, corrupt_at]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  have other {k} (n : k ∉ w.past j) : k ≠ j := fun c => n (mem_at_snoc.2 (.inr c))
  have same {rid t root k c} (r : w.B.roots.lookup rid = some (t, root)) (q : root k = .inl c)
      (n : w.B.base.lookup (rid, k) = none ∨ fd.lookup (rid, k) = none) : V.runs[c]? = (gone w.F w.z j).1.runs[c]? := by
    refine (e.runs c).resolve_right fun ⟨⟨rid', k'⟩, p, f, e₀, e₁, e₂⟩ => ?_
    obtain ⟨t', root', r', e'⟩ := h.inv.runs.based rid' k' p e₁
    obtain ⟨rfl, rfl⟩ := h.inv.runs.once _ _ _ _ _ _ _ _ _ r r' q (e₂ ▸ e')
    rcases n with n | n
    · cases n.symm.trans e₁
    · obtain ⟨κ, y, -⟩ := e.new _ _ _ e₀
      cases n.symm.trans y
  refine Across.wide (R := fun rid k => ∃ f, ((Label.failed, rid, k), f) ∈ w.ripe j)
    ⟨h.ahead, fun _ => mem_at_snoc, h.apart, h.calm, h.clean, h.fits, sown, listed, st, fun v k => exists_congr fun _ => ripe, fun v k => exists_congr fun _ => ripe,
      fun rid k n => e.old (rid, k) fun f c => n ⟨f, c⟩, fun rid k ⟨f, c⟩ => e.new _ _ _ c, e.tidy, e.tags, e.tables, e.len, e.led,
      fun rid k p r₁ sp mem n b nf own tw => ?_, fun rid t root k c r q n d fr => ?_⟩ h.inv
  · obtain ⟨t, root, r, q⟩ := h.inv.runs.based rid k p b
    exact @mirror_beside G (w.next j) _ V _ _ _ _ (tw.gone ⟨fun a ma => own.1 a ma ▸ other n, fun a ma => own.2.1 0 a ma ▸ other n⟩) (same r q (.inr nf)) e.tables
  · refine (same r q (.inl (Option.not_isSome_iff_eq_none.1 fun c => ?_))).trans (OnBytes.Core.gone_fresh fr (other n))
    have := (h.inv.runs.dealt _).2 c
    rw [d] at this; cases this
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
