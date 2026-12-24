import Refine.SeedEngineFirm.Proof.Builder.Next
/-! # The calls in turn -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec snoc need wire head snoc_val need_refused)
open Full (Firm Fine Held Formed room lanesOf dotCost)
variable {c d : Program} {n m z : ℕ}

theorem adds_le (c : Program) (x : Call) : x.adds c ≤ x.cost c := by
  cases x
  case old x =>
    cases x
    case first x =>
      cases x <;> simp only [Call.adds, Call.cost, Full.Call.adds, Full.Call.cost, Build.Call.cost, Nat.add_mul] <;> omega
    all_goals simp only [Call.adds, Call.cost, Full.Call.adds, Full.Call.cost]; omega
  all_goals simp only [Call.adds, Call.cost]; omega
theorem Made.after {e : Program} (a : Made z m d e) (b : Turn z c d) (q : Quiet c d) (s : d.plan.steps = c.plan.steps ∧ d.plan.run = c.plan.run) :
    Made z m c e := by
  obtain ⟨a1, a2, ⟨a3, a4, a5⟩, a6⟩ := a
  have f := q.firm
  refine ⟨a1, b.trans a2, ⟨?_, fun x hx => (a4 x hx).imp (by simp [summed, f]) fun y ok r => y ok (b.ruled r), ?_⟩, a6.trans q.wide⟩
  · simpa only [IsBare, f, s.1] using a3
  · simpa only [f, s.2] using a5
theorem Made.packed (a : Made z m c d) (on : Bool) : Made z m c { d with packs := on } :=
  ⟨a.1.packed on, a.2.1.trans (turn_packed a.1 on), ⟨a.2.2.1.1, a.2.2.1.2, a.2.2.1.3⟩, a.2.2.2⟩
variable (h : Firm c n) (hm : m < 2 ^ 31)
include h hm
theorem made_shared (y : Full.Call) (hy : Fine c y) (hc : n + y.cost c < 2 ^ 31) (h1 : y.cost c ≤ m) (h2 : n + y.adds c ≤ m) (q : ¬ Loud y)
    (ho : ∀ w, y = .first (.output w) → z ≤ w.val) : Made z m c (y.next c) :=
  made_of (h.within y hy hc h1 h2 hm) (turn_call h y hy hc (quiet_call y hy q).calm ho) (quiet_call y hy q)
theorem made_lists (y : Full.Call) (hy : Fine c y) (hc : n + y.cost c < 2 ^ 31) (h1 : y.cost c ≤ m) (h2 : n + y.adds c ≤ m)
    (e : (y.next c).plan.firm = c.plan.firm) (q : Calm c (y.next c)) (ho : ∀ w, y ≠ .first (.output w)) :
    Firm (y.next c) m ∧ Turn z c (y.next c) ∧ Edits c (y.next c) :=
  ⟨h.within y hy hc h1 h2 hm, turn_call h y hy hc q fun w e => absurd e (ho w), edits_of (by rw [e])⟩
theorem made_next (ha : IsAudit c.plan → c.plan.run = true) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (h1 : x.cost c ≤ m)
    (h2 : n + x.adds c ≤ m) (no : x ≠ .old .grow ∧ (∀ i π, x ≠ .old (.named i π)) ∧ ∀ u r, x ≠ .tally u r)
    (ho : ∀ w, x = .old (.first (.output w)) → z ≤ w.val) : let d := x.next c
    Firm d m ∧ Turn z c d ∧ Edits c d ∧ ((∀ b, x ≠ .old (.first (.checkRing b))) → d.wide = c.wide) := by
  have of {d} (a : Made z m c d) (p : Prop) : Firm d m ∧ Turn z c d ∧ Edits c d ∧ (p → d.wide = c.wide) := ⟨a.1, a.2.1, a.2.2.1, fun _ => a.2.2.2⟩
  have le := adds_le c x
  have l := h.lengths
  have l2 := h.numbers_le
  have tie (v) : c.plan.ties.val <+: (snoc c.plan.ties v).val := snoc_val (v := c.plan.ties) v (by omega) ▸ List.prefix_append ..
  have one (e : 1 ≤ x.adds c) : n ≤ m ∧ Firm c m := ⟨by omega, h.mono (by omega) (by omega)⟩
  cases x
  case old x =>
    have sh (hy : Fine c x) (e1 : Call.cost c (.old x) = x.cost c) (e2 : Call.adds c (.old x) = x.adds c)
        (e3 : Call.next c (.old x) = x.next c) (q : ¬ Loud x) (p : Prop) :=
      of (e3 ▸ made_shared h hm x hy (e1 ▸ hc) (e1 ▸ h1) (e2 ▸ h2) q fun w e => ho w (by rw [e])) p
    cases x
    case first x =>
      cases x
      case source y r k =>
        exact of ((made_shared (h.need _) hm (.first (.source y r k)) ⟨hx.form, fun ok => ((need_refused ..).1 ok).2⟩ hc h1 h2 id nofun).after
          (turn_need h _) rfl ⟨rfl, rfl⟩) _
      case keep f U t =>
        simp only [Call.adds, Call.cost, Full.Call.adds, Full.Call.cost, Build.Call.cost] at hc h1 h2
        have a : n + (f.products.val.length + 1) * ((head c f).count.val + 1) + 1 +
          ((listed (0#u32 : U32).val).length + 1) * (room (head c f).ring (head c f).count.val + 2) ≤ m := by rw [Full.listed_none]; simp; omega
        have b : n + lanesOf c f ≤ m := by unfold Full.lanesOf; omega
        exact of (made_of (firm_keepIn h (by omega) hx.formed U t _ (by omega) a b) (turn_keepIn h hm hx.formed U t _ (by omega) a b (.inl rfl))
          (((Quiet.refl c).need _).packed _ |>.keepIn .. |>.packed _)) _
      case «open» f U t =>
        simp only [Call.adds, Call.cost, Full.Call.adds, Full.Call.cost, Build.Call.cost] at hc h1 h2
        have b : n + lanesOf c f ≤ m := by unfold Full.lanesOf; omega
        exact of (made_of (firm_open h (by omega) hx.formed U t (by omega) (by omega) b) (turn_open h hm hx.formed U t (by omega) (by omega) b)
          (((Quiet.refl c).need _).packed _ |>.opened .. |>.packed _)) _
      case keepUnder f U t w =>
        simp only [Call.adds, Call.cost, Full.Call.adds, Full.Call.cost, Build.Call.cost] at hc h1 h2
        have a := turn_keepUnder (z := z) h hm hx.1.formed U hx.2.held t (by omega) (by omega) (by unfold Full.lanesOf; omega)
        obtain ⟨p, e, -⟩ := keepUnder_eq f U t w c
        refine of (made_of a.2 a.1 ?_) _
        rw [e]
        exact ((((((((Quiet.refl c).need _).packed _).need _).need _).addNode _).addNode _).told _ |>.addRow _).packed _
      case tie w =>
        have a := made_lists (z := z) h hm (.first (.tie w)) hx hc h1 h2 rfl ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, ⟨rfl, rfl⟩, tie _, List.prefix_rfl⟩ nofun
        exact ⟨a.1, a.2.1, a.2.2, fun _ => rfl⟩
      case numbers j bits y =>
        have a := made_lists (z := z) h hm (.first (.numbers j bits y)) hx hc h1 h2 rfl ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, ⟨rfl, rfl⟩,
          List.prefix_rfl, snoc_val (v := c.plan.numbers) _ (by omega) ▸ List.prefix_append ..⟩ nofun
        exact ⟨a.1, a.2.1, a.2.2, fun _ => rfl⟩
      case checkRing b =>
        have a := made_lists (z := z) h hm (.first (.checkRing b)) ⟨rfl, hx⟩ hc h1 h2 rfl
          ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, ⟨rfl, rfl⟩, List.prefix_rfl, List.prefix_rfl⟩ nofun
        exact ⟨a.1, a.2.1, a.2.2, fun y => absurd rfl (y b)⟩
      case low w => exact sh ⟨rfl, hx⟩ rfl rfl rfl id _
      case given | input | loose => exact sh (Serves.form hx) rfl rfl rfl id _
      case claim f => exact sh (Named.formed hx) rfl rfl rfl id _
      case sourceUp | sourceDown | sourceSmall | guard | «seal» => exact hx.elim
      all_goals exact sh hx rfl rfl rfl id _
    case grow => exact absurd rfl no.1
    case named i π => exact absurd rfl (no.2.1 i π)
    case check => exact hx.elim
    case keepIn f U t also =>
      simp only [Call.adds, Call.cost, Full.Call.adds, Full.Call.cost, Build.Call.cost] at hc h1 h2
      have := Nat.mul_le_mul_right (room (head c f).ring (head c f).count.val + 2) (Nat.add_le_add_right (Batch.Proof.listed_le also.val) 1)
      have a : n + (f.products.val.length + 1) * ((head c f).count.val + 1) + 1 +
        ((listed also.val).length + 1) * (room (head c f).ring (head c f).count.val + 2) ≤ m := by rw [Nat.add_mul _ 2] at h2; rw [Nat.add_mul _ 1]; omega
      have b : n + lanesOf c f ≤ m := by unfold Full.lanesOf; omega
      exact of (made_of (firm_keepIn h (by omega) hx.1.formed U t _ (by omega) a b) (turn_keepIn h hm hx.1.formed U t _ (by omega) a b hx.2)
        (((Quiet.refl c).need _).packed _ |>.keepIn .. |>.packed _)) _
    case openParts l U t =>
      refine of ((made_shared (h.need _) hm (.openParts l U t) ⟨hx.1, hx.2, fun ok ⟨k, e⟩ => ?_⟩ hc h1 h2 id nofun).after
        (turn_need h _) rfl ⟨rfl, rfl⟩) _
      have := ((need_refused ..).1 ok).2
      rw [show (wire c l[0]!).ring = _ from e] at this
      simp [LaneRing] at this
    case keepDot x U t =>
      exact of (((made_shared (h.packed (c.packs && decide (Spans c (wire c x.left.wire).slot))) hm (.keepDot x U t)
        ⟨hx, packs_spans c _ _ rfl rfl⟩ hc h1 h2 id nofun).after
        (turn_packed h _) rfl ⟨rfl, rfl⟩).packed _) _
    case openDot x a U t =>
      exact of (((made_shared (h.packed (c.packs && decide (Spans c (wire c x.left.wire).slot))) hm (.openDot x a U t)
        ⟨hx.1, hx.2, packs_spans c _ _ rfl rfl⟩ hc h1 h2 id nofun).after
        (turn_packed h _) rfl ⟨rfl, rfl⟩).packed _) _
    case tieParts l =>
      have a := made_lists (z := z) h hm (.tieParts l) hx hc h1 h2 rfl ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, ⟨rfl, rfl⟩, tie _, List.prefix_rfl⟩ nofun
      exact ⟨a.1, a.2.1, a.2.2, fun _ => rfl⟩
    case tag u =>
      have a := made_tag (z := z) h u
      exact of ⟨a.1.mono (one le_rfl).1 (by omega), a.2⟩ _
    case late e t =>
      refine of (made_of ?_ (turn_late h hx t hc) ?_) _ <;> simp only [Call.next, late_eq]
      exacts [h.lateAt (by omega) e _ _ hx (late_round h hx t) h2, (Quiet.refl c).lateAt ..]
    all_goals exact sh hx rfl rfl rfl id _
  all_goals simp only [Call.adds, Call.cost] at hc h1 h2 le one
  case sourceIn y r k V =>
    have a := turn_sourceIn (z := z) h hm y hx k V h2 (by omega)
    exact of (made_of a.2 a.1 (((Quiet.refl c).need _).drawnIn ..)) _
  case tieSum a p μ => exact of (made_tieSum h hm hx.1.held hx.2.1 hx.2.2.held h2) _
  case bare w U t => exact of (made_bare h hm hx.held U t h2 (by omega)) _
  case append r k => exact of (made_append (one le_rfl).2 r k (by omega) (by omega)) _
  case tally u r => exact absurd rfl (no.2.2 u r)
  case copy P i t => exact of (made_copy h hm ha hx h1 h2).1 _

end Refine.SeedEngineFirm.Builder
