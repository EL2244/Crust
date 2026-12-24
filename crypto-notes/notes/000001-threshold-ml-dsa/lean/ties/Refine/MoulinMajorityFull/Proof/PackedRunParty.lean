import Refine.MoulinMajorityFull.Proof.PackedCheckTop
import Refine.MoulinMajorityFull.Proof.PackedRunPartyCheck
import Refine.MoulinMajorityFull.Proof.PackedRunPartyDeal
open Refine.MoulinMajorityFull.PackedRun.Party MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem party_ok (laws : ring.HeldLaws X) {x₀ : link.Link} {H₀ : Here G} (h : Start x₀ H₀) {cls : params.Params}
    (hc : ClassReads cls (G.params H₀.l.task.committee)) : (partySetting x₀ H₀ cls).Ok := by
  have one {x L : link.Link} (e : link.Link.Insts.Moulin_majority_fullPrepRunning.link x = ok (some L)) : x = L := by
    simpa [link.Link.Insts.Moulin_majority_fullPrepRunning.link] using e
  refine ⟨⟨fun x s a => ⟨x.quorum, rfl, show QuorumIs _ H₀.l.task from a.frame.t ▸ a.link.group⟩, fun x s a => ⟨x.rid, rfl, a.link.sid (by have := a.count; omega)⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, h.packed, h.party, hc, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨⟨fun _ => rfl, fun _ => rfl⟩, nofun⟩, h.wide⟩
  · rintro x s (⟨n, a⟩ | ⟨_, a⟩) <;> exact ⟨some x, rfl, rfl, fun L e => by cases e; exact At.place h a⟩
  · intro x s a
    obtain ⟨v, e, -⟩ := spec_imp_exists (hashes_law h a)
    exact ⟨some x, v, rfl, e⟩
  · intro x s v _ e
    obtain rfl : alloc.vec.Vec.new U8 = v := by simpa [partySetting, batch.fresh_of] using e
    rfl
  · intro x s γ tries more data o v v' a ht hm thin hd eo ev _
    obtain rfl : some x = o := by
      have : link.Link.Insts.Moulin_majority_fullPrepRunning.link x = ok o := eo
      simpa [link.Link.Insts.Moulin_majority_fullPrepRunning.link] using this
    exact meets_weaken (deal_law h a γ ht hm thin hd ev) (fun _ _ a => a)
      fun _ _ _ ⟨a, b, pts, ld, y, c, d, e, f, g⟩ => ⟨a, b, pts, ld, y, c, d, e, f, g, nofun⟩
  · intro x s L on cx mq a e ho hk
    obtain rfl := one e
    exact rounded_law h a le_rfl hc ho cx mq hk
  · intro x s L d pts a e _ hd h1 h2
    obtain rfl := one e
    exact entries_law h a le_rfl hc pts hd h1 h2
  · intro x s q m a hq hf hl hw
    refine spec_mono (shown_law h a (by omega) hq (hf rfl) hl hw) fun v e => e.trans ?_
    simp only [partySetting, true_and]; rfl
  · intro n x s γ g shows fs dt a h3 h11 _ _ _ hf hd
    refine meets_weaken (carry_law h a h3 h11 γ hf hd _) (fun _ _ a => a) fun _ _ _ ⟨ld, y, a, b, c, d⟩ => ⟨ld, y, a, b, ?_, d⟩
    split
    · next e => subst e; exact c
    · exact c
  · intro x s ld on d dy a _ _ _
    exact fun _ => ⟨_, x, rfl, rfl, rfl, a, ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  · intro x s γ c a h3 hr
    have l := lists (shaped h.packed γ h3)
    exact meets_weaken (Packed.check_packed_meets h.packed laws (check_laws h s) (x := x) (s := s)
      ⟨a, by omega, ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩ (fun _ => rfl)
      (by rw [decide_eq_true h.party]; exact hr) (fun _ _ _ => rfl) ⟨l.1, l.2⟩) (fun _ _ a => a)
      fun _ _ _ ⟨a, b, c⟩ => ⟨a, b, c.1, c.2.2⟩
end Refine.MoulinMajorityFull.PackedRun
