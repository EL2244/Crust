import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallGood
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreStopRun
/-! # A fall: the sessions that fail now -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
namespace Both
/-- The run of a standing party in a session that fails at the fall waits before the commit round. -/
theorem Falls.waiting (h : w.Falls m j) {rid k f} (my : ((Label.failed, rid, k), f) ∈ ripeIn w.B j) : ∃ x H p root, (x.rid, x.i) = (rid, k) ∧
    Admits x.i (mine w.S.recs x.i) f.1.t ∧ x.i ∉ w.s.vault.fallen ++ [j] ∧ w.B.base.lookup (rid, k) = some p ∧
    @Mirror (at' (w.s.vault.fallen ++ [j])) G (gone w.s.vault.fallen w.z j) (firstReply root x.rid) (fun _ => False) p (w.A f.1.t x H).2 ∧ w.Sent f.1.t x H ∧
    H.length + 1 < lockAt f.1.t := by
  let _ := at' w.s.vault.fallen
  obtain ⟨sh, st, wh⟩ := h.mem_ripe.1 my
  obtain ⟨e, nw⟩ := h.mem_shut.1 sh
  have hk : k ∉ G.corrupt := fun c => st (List.mem_append_left _ (mem_at.1 c))
  obtain ⟨t, x, v, H, a, rfl, kn, -, -, -, rfl, -⟩ := h.inv.records.fail rid k f hk e
  obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 ((h.inv.runs.dealt (x.rid, k)).1 (a.1 ▸ kn.1))
  obtain ⟨t', root, x', v', H', r, -, a', er, -, u⟩ := h.inv.runs.base _ _ _ hk ep
  obtain rfl : t' = f.1.t := (a'.2.2.2.rid h.apart a.2.2.2 er).1
  obtain ⟨op, sn, -, u⟩ := u (Option.eq_none_iff_forall_ne_some.2 fun κ c => by
    obtain ⟨t₀, n, q, -, -, -, wh', -⟩ := h.inv.records.failed _ _ _ c
    obtain ⟨n', -, q', -⟩ := a.2.2.2.named
    cases (Hashed.rid.inj (h.apart.eq q q')).1
    exact nw wh')
  have ad : Admits x'.i (mine w.S.recs x'.i) f.1.t := by rw [a'.1]; exact a'.2.2.1
  have lt := h.early a' op (er ▸ r) (er ▸ wh)
  have ne : x'.i ≠ j := fun c => st (List.mem_append_right _ (List.mem_singleton.2 (a'.1.symm.trans c)))
  refine ⟨x', H', p, root, by rw [er, a'.1], ad, a'.1 ▸ st, ep, ?_, sn, lt⟩
  split_ifs at u
  · obtain ⟨r, -, -, -, rd, -⟩ := u
    have := (ready_stage ad sn rd).1; omega
  obtain ⟨b, eb, seat, -, -, ph⟩ := sn.fine ad
  exact er ▸ u.2.1.gone ⟨fun c mc => by cases eb.symm.trans mc; exact seat ▸ ne, fun c mc => (ph c mc).1 ▸ ne⟩
theorem Falls.closing (h : w.Falls m j) (u : Shelf G) : ∃ fd W, w.Ended j fd W ∧ ∀ b : Books D, b.base = w.B.base → b.failed = w.B.failed →
    @acts (at' (w.s.vault.fallen ++ [j])) G V Unit D w.g (closing w.B j) b (gone w.s.vault.fallen w.z j, u) =
      .pure ((⟨⟩, { b with failed := fd }), (W, (gone w.s.vault.fallen w.z j).2), u) := by
  have st := @Inv.static (at' w.s.vault.fallen) G V D w m h.inv
  have rn := @Inv.runs (at' w.s.vault.fallen) G V D w m h.inv
  let L := (ripeIn w.B j).filter (·.1.1 matches .failed)
  have mem {y} : y ∈ L ↔ y ∈ ripeIn w.B j ∧ y.1.1 = .failed := by
    rw [List.mem_filter]; exact and_congr_right' (by cases y.1.1 <;> simp)
  have wait {y} (my : y ∈ L) := h.waiting (rid := y.1.2.1) (k := y.1.2.2) (f := y.2) (by obtain ⟨a, e⟩ := mem.1 my; rw [← e]; exact a)
  let _ := at' (w.s.vault.fallen ++ [j])
  obtain ⟨W, fd, r, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := acts_endings (D := D) (g := w.g) (K := w.K) (recs := w.S.recs) (z := gone w.s.vault.fallen w.z j) (u := u)
    h.ok h.sound L (·.1.2) (·.2.1.t) (fun y => (w.B.base.lookup y.1.2).elim 0 (·.no))
    (List.Nodup.map_on (fun a ma c mc e => List.inj_on_of_nodup_map h.ripe_nodup (mem.1 ma).1 (mem.1 mc).1 (Prod.ext ((mem.1 ma).2.trans (mem.1 mc).2.symm) e))
      ((List.Nodup.of_map _ h.ripe_nodup).filter _))
    (fun a ma c mc e => by
      obtain ⟨-, -, p, -, -, -, -, e₁, -⟩ := wait ma; obtain ⟨-, -, p', -, -, -, -, e₂, -⟩ := wait mc
      obtain ⟨t, root, r₁, n₁⟩ := @Runs.based (at' w.s.vault.fallen) G V D w rn _ _ _ e₁
      obtain ⟨t', root', r₂, n₂⟩ := @Runs.based (at' w.s.vault.fallen) G V D w rn _ _ _ e₂
      simp only [show w.B.base.lookup a.1.2 = some p from e₁, show w.B.base.lookup c.1.2 = some p' from e₂, Option.elim_some] at e
      have := @Runs.once (at' w.s.vault.fallen) G V D w rn _ _ _ _ _ _ _ _ _ r₁ r₂ n₁ (e ▸ n₂)
      exact Prod.ext this.1 this.2)
    (gone_good (@Static.good (at' w.s.vault.fallen) G V D w m st) j) (@Static.keep (at' w.s.vault.fallen) G V D w m st) w.B.base w.B.failed fun a ma => by
      obtain ⟨x, H, p, root, e₁, ad, hi, e₂, mi, sn, lt⟩ := wait ma
      exact ⟨x, H, p, root, e₁, ad, mt mem_at.1 hi, e₂, by rw [show w.B.base.lookup a.1.2 = some p from e₂]; rfl, mi, sn, lt⟩
  refine ⟨fd, W, ⟨q₁, q₂.trans gone_length, q₃.trans gone_leads.le, q₄, q₅, fun c n => q₇ c fun a ma e => n a.2 ?_, fun rid k f my => q₈ _ (mem.2 ⟨my, rfl⟩),
    fun e => (q₆ e).imp_right fun c => ?_⟩, fun b e₁ e₂ => ?_⟩
  · obtain ⟨u, v⟩ := mem.1 ma; rw [← e, ← v]; exact u
  · obtain ⟨a, ma, n⟩ := c
    obtain ⟨-, -, p, -, -, -, -, e₁, -⟩ := wait ma
    obtain ⟨u, v⟩ := mem.1 ma
    exact ⟨a.1.2, p, a.2, by rw [← v]; exact u, e₁, by rwa [show w.B.base.lookup a.1.2 = some p from e₁] at n⟩
  · unfold Core.closing
    rw [h.vault]
    exact (acts_then _ (r b e₁ e₂)).trans (acts_pure ..)
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
