import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallGame
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallSwitchRel
/-! # A fall: the relation at the new set of fallen parties -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
set_option linter.unusedSectionVars false
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
theorem Twin.beside [Bad] {z : GameState G} {W : World G} {r₁ sp p mem} (v : Twin z r₁ sp p mem) (e : W.runs[p.no]? = z.1.runs[p.no]?)
    (tables : W.tables = z.1.tables) : Twin (W, z.2) r₁ sp p mem := by
  refine ⟨?_, fun s => (v.2 s).kept e fun _ _ u => tables ▸ u⟩
  replace v := v.1
  unfold Mirror at v ⊢; split
  all_goals simp only [*] at v ⊢
  · simpa only [World.own, tables, e] using v
  · exact v
namespace Both
/-- The budget after the fall names a good signer for each session. -/
theorem Falls.ahead (h : w.Falls m j) : @Beyond (at' w.s.vault.fallen) G V D w (w.past j) := by
  let _ := at' w.s.vault.fallen
  refine ⟨fun i mi => mem_at_snoc.2 (.inl mi), fun rid t root e => ?_⟩
  obtain ⟨i, run, x, y, n, notes, q⟩ := h.inv.runs.marked rid t root e
  obtain ⟨g, mg, c, nd⟩ := h.budget.2 i run x y t rid n notes (.tail _ q)
  refine ⟨g, mem_sdiff.2 ⟨mg, fun u => c ?_⟩, nd⟩
  rcases mem_at_snoc.1 u with u | rfl
  exacts [.tail _ (h.inv.static.log ▸ (h.inv.static.bad g).2 u), .head _]
theorem Falls.switch (h : w.Falls m j) {fd W} (e : w.Ended j fd W) {u : Shelf G} (sown : u.sown = w.u.sown) (listed : u.listed = w.u.listed)
    (st : Stocked w.g (w.s.vault.fallen ++ [j]) u) :
    @Wide (at' (w.s.vault.fallen ++ [j])) G V D (w.fell j fd W u) m (fun _ _ => False) (w.Ripe j) := by
  let _ := at' w.s.vault.fallen
  have ripe {l v k f} : ((l, v, k), f) ∈ ripeIn w.B j ↔ w.B.formed.lookup (l, v, k) = some f ∧ k ∉ w.past j ∧ ¬ w.B.Whole l v (among f l) ∧
      w.Full (w.past j) l v (among f l) := by
    rw [h.mem_ripe, h.mem_shut, mem_at]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  have other {k} (n : k ∉ w.past j) : k ≠ j := fun c => n (mem_at_snoc.2 (.inr c))
  have same {rid t root k c} (r : w.B.roots.lookup rid = some (t, root)) (q : root k = .inl c)
      (n : w.B.base.lookup (rid, k) = none ∨ fd.lookup (rid, k) = none) : W.runs[c]? = (gone w.s.vault.fallen w.z j).1.runs[c]? := by
    refine (e.runs c).resolve_right fun ⟨⟨rid', k'⟩, p, f, e₀, e₁, e₂⟩ => ?_
    obtain ⟨t', root', r', e'⟩ := h.inv.runs.based rid' k' p e₁
    obtain ⟨rfl, rfl⟩ := h.inv.runs.once _ _ _ _ _ _ _ _ _ r r' q (e₂ ▸ e')
    rcases n with n | n
    · cases n.symm.trans e₁
    · obtain ⟨κ, y, -⟩ := e.new _ _ _ e₀
      cases n.symm.trans y
  refine Across.wide (R := fun rid k => ∃ f, ((Label.failed, rid, k), f) ∈ ripeIn w.B j)
    ⟨h.ahead, fun _ => mem_at_snoc, sown, listed, st, fun v k => exists_congr fun _ => ripe, fun v k => exists_congr fun _ => ripe,
      fun rid k n => e.old (rid, k) fun f c => n ⟨f, c⟩, fun rid k f ⟨f', c⟩ q => ?_, e.good, rfl, rfl, e.tags, e.tables, e.len, gone_length', e.led,
      gone_spent.le, fun rid k p r₁ sp mem n b nf own tw => ?_, fun n a q out => gone_run' q (other out), fun rid t root k c r q n d fr => ?_⟩ h.inv h.apart
  · cases (ripe.1 c).1.symm.trans q
    exact e.new _ _ _ c
  · obtain ⟨t, root, r, q⟩ := h.inv.runs.based rid k p b
    exact @Twin.beside G (w.next j) _ W _ _ _ _ (tw.gone ⟨fun a ma => own.1 a ma ▸ other n, fun a ma => own.2.1 0 a ma ▸ other n⟩) (same r q (.inr nf)) e.tables
  · refine (same r q (.inl (Option.not_isSome_iff_eq_none.1 fun c => ?_))).trans (gone_fresh fr (other n))
    have := (h.inv.runs.dealt _).2 c
    rw [d] at this; cases this
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
