import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Bytes.Encoding
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games MoulinMajority

theorem kept_lt (s : Stream) (m start : ℕ) : ∀ y ∈ s.kept m start, y.1 < m := by
  intro y hy
  unfold Stream.kept at hy
  exact of_decide_eq_true (List.mem_filter.1 hy).2

theorem headD_lt {L : List (ℕ × ℕ)} {m : ℕ} (h : ∀ y ∈ L, y.1 < m) (hm : 0 < m) : (L.headD 0).1 < m := by
  cases L with
  | nil => exact hm
  | cons y ys => exact h y (List.mem_cons_self ..)

theorem audited_succ (s : Stream) (K : ℕ) (l : List ℕ) (start : ℕ) :
    audited s (K + 1) l start = (insert (l.getD ((s.kept l.length start).headD 0).1 0)
      (audited s K (l.eraseIdx ((s.kept l.length start).headD 0).1) (start + ((s.kept l.length start).headD 0).2 + 1)).1,
      (audited s K (l.eraseIdx ((s.kept l.length start).headD 0).1) (start + ((s.kept l.length start).headD 0).2 + 1)).2) := rfl

theorem audited_card (s : Stream) : ∀ (K : ℕ) (l : List ℕ) (start : ℕ), l.Nodup → K ≤ l.length →
    (audited s K l start).1 ⊆ l.toFinset ∧ #(audited s K l start).1 = K := by
  intro K
  induction K with
  | zero => intro l start _ _; exact ⟨empty_subset _, rfl⟩
  | succ K ih =>
    intro l start hl hK
    rw [audited_succ]
    have x1 := headD_lt (kept_lt s l.length start) (by omega : 0 < l.length)
    generalize (s.kept l.length start).headD 0 = x at x1 ⊢
    have hd : (l.eraseIdx x.1).Nodup := hl.sublist (List.eraseIdx_sublist _ _)
    have hlen : K ≤ (l.eraseIdx x.1).length := by rw [List.length_eraseIdx_of_lt x1]; omega
    obtain ⟨sub, card⟩ := ih (l.eraseIdx x.1) (start + x.2 + 1) hd hlen
    have e : l.getD x.1 0 = l[x.1] := by rw [List.getD_eq_getElem _ _ x1]
    have out : l[x.1] ∉ (audited s K (l.eraseIdx x.1) (start + x.2 + 1)).1 := by
      intro m
      have := List.mem_toFinset.1 (sub m)
      obtain ⟨i, hi, ne, eq⟩ := (List.mem_eraseIdx_iff_getElem).1 this
      exact ne ((hl.getElem_inj_iff).1 eq)
    rw [e]
    refine ⟨insert_subset (List.mem_toFinset.2 (List.getElem_mem _)) (sub.trans ?_), by rw [card_insert_of_notMem out, card]⟩
    intro y hy
    exact List.mem_toFinset.2 ((List.eraseIdx_sublist _ _).subset (List.mem_toFinset.1 hy))

theorem audit_count' (s : Stream) {A C : ℕ} (h : A ≤ C) (start : ℕ) :
    (audited s A (List.range C) start).1 ⊆ range C ∧ #(audited s A (List.range C) start).1 = A := by
  obtain ⟨a, b⟩ := audited_card s A (List.range C) start List.nodup_range (by rwa [List.length_range])
  exact ⟨fun x hx => mem_range.2 (List.mem_range.1 (List.mem_toFinset.1 (a hx))), b⟩
end MoulinMajority.Byte
