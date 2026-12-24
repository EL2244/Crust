import Gyre.Party.Bridge.Proof.Mirror
import Gyre.Engine.Proof.Formed
/-! # The relation at the end -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed.Typed (In)

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨b, hb, rb⟩ := ih a ha; exact ⟨b, List.mem_cons_of_mem _ hb, rb⟩
theorem forall₂_sum {α β : Type} {R : α → β → Prop} {f : α → ℕ} {g : β → ℕ} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (e : ∀ a b, R a b → f a = g b) : (l.map f).sum = (l'.map g).sum := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [e _ _ r, ih]
variable {p : Setup} {κ : Fixed} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
theorem born_le {gt : (x : In p (prims κ)) → x.Out} {gp z} {x : Drawn.State p} {d s b} (hm : Mirror κ H E Ends gt gp z x d s b) :
    s.born.length ≤ x.born.length := by
  obtain ⟨l, nd, sub, rel⟩ := hm.first
  unfold Gyre.Keyed.Typed.State.born
  rw [← List.toFinset_card_of_nodup (nodup_eraseDups _), Drawn.State.born, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  refine (Finset.card_le_card (t := ((x.opens.filterMap fun e => match e.1 with | .keygen => some e.2.1 | _ => none).dedup.toFinset).image
    digestOf) fun a ha => ?_).trans Finset.card_image_le
  simp only [List.mem_toFinset, Gyre.Keyed.Typed.State.born, List.mem_eraseDups, List.mem_filterMap, List.mem_reverse] at ha
  obtain ⟨e, he, ea⟩ := ha
  obtain ⟨e', he', k, sid, -, -⟩ := forall₂_left rel e he
  have hk : e.1 = .keygen := by revert ea; cases e.1 <;> simp
  rw [hk] at ea; cases ea
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_dedup, List.mem_filterMap]
  exact ⟨e'.2.1, ⟨e', sub e' he', by rw [show e'.1 = .keygen from k.1 hk]⟩, sid.symm⟩
theorem sum_le {gt : (x : In p (prims κ)) → x.Out} {gp z} {x : Drawn.State p} {d s b} (hm : Mirror κ H E Ends gt gp z x d s b) :
    (s.first.map (·.2.2.2)).sum ≤ (x.opens.map (·.2.2.2)).sum := by
  obtain ⟨l, nd, sub, rel⟩ := hm.first
  rw [forall₂_sum rel fun a b r => r.2.2.2.1]
  obtain ⟨l', perm, sl⟩ := List.subperm_of_subset nd sub
  rw [← (perm.map fun b : Job × Bytes × Bytes × ℕ => b.2.2.2).sum_eq]
  exact (sl.map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem wins : Wins := by
  intro p κ H E Ends gt gp z x d s b NG N y hm hw
  by_cases ht : d.twin = true
  · exact .inr (.inr ht)
  have ht' : d.twin = false := by simpa using ht
  rcases hw with hc | ⟨h, hh, acc, few, born, sum⟩
  · obtain ⟨n, m, hnm, x1, hx1, y1, hy1, party, p1, p2, sid⟩ := hc
    have hr : x.record ≠ none := fun e => by simp [hm.empty e] at hx1
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hr
    obtain ⟨sh1, -, t1, ht1, -, m1⟩ := hm.each n c hc x1 hx1
    obtain ⟨sh2, -, t2, ht2, -, m2⟩ := hm.each m c hc y1 hy1
    obtain ⟨b1, hb1, e1⟩ := m1.past p1
    obtain ⟨b2, hb2, e2⟩ := m2.past p2
    refine .inr (.inl ⟨n, m, hnm, t1, ht1, t2, ht2, ?_, b1, hb1, b2, hb2, by rw [e1, e2, sid]⟩)
    rw [m1.party.2.2.1, m2.party.2.2.1]
    refine Fin.ext (Nat.succ_injective ?_)
    have := m1.party.2.1; have := m2.party.2.1
    simp only [num] at *
    omega
  · refine .inl (.inr ?_)
    obtain ⟨k', hk', ename, erho, et⟩ := hm.shares h (List.mem_of_find?_eq_some hh)
    obtain ⟨k0, hk0⟩ : ∃ k0, s.disk.find? (·.name = digestOf y.1) = some k0 := by
      refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨k', hk', ?_⟩)
      have := List.find?_some hh; simp only [decide_eq_true_eq] at this; simp [ename, this]
    have hname : k0.name = digestOf y.1 := by simpa using List.find?_some hk0
    obtain ⟨r0, t0⟩ := hm.keys ht' k0 (List.mem_of_find?_eq_some hk0) k' hk' (by rw [hname, ename]; congr 1; exact (by simpa using (List.find?_some hh) : h.2.sharing.name = y.1).symm)
    refine ⟨k0, hk0, ?_, ?_, (born_le hm).trans born, (sum_le hm).trans sum⟩
    · rw [r0, t0, erho, et]; exact acc
    · rw [r0, t0, erho, et]
      refine lt_of_le_of_lt (Nat.add_le_add_left (Finset.card_le_card fun j hj => ?_) _) few
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm.approved j _ _ (Finset.mem_filter.1 hj).2⟩
end Gyre.Party.Bridge
