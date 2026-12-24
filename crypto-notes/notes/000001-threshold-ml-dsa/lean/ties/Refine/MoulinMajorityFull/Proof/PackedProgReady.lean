import Refine.MoulinMajorityFull.Proof.PackedProgReadyReads
import Refine.MoulinMajorityFull.Proof.PackedProgReadySquare
open Common MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {mw ms : Prog} {c : moulin_majority_full.packed.program.Packed}

structure WideDone (mw : Prog) (t : MoulinMajority.Task G) : Prop where
  landed : mw.count = mw.landed
  taken : mw.taken false = start t 11 ∧ mw.taken true = 0
structure SummedDone (ms : Prog) (t : MoulinMajority.Task G) (keeps : Bool) (V : Dealt) (γ : ℕ → Broadcast G) : Prop where
  values : ms.values.length = ms.count
  taken : ms.taken false = 0 ∧ ms.taken true = 2816 + 256 * t.attempts
  seen : keeps = true → ∃ y, ms.seen (ms.path y) =
    (spent t γ).map (fun x => ((x.1.1.map fun p => (MoulinMajority.read V p.1, MoulinMajority.read V p.2), MoulinMajority.read V x.1.2), x.2))

theorem checked_short (ht : Ok t) : (checked t γ).length ≤ 2 ^ 24 := by
  have F := ht.facts
  have hcl := F.claims
  have e : (checked t γ).length = 2 * roots t + ∑ n ∈ Finset.Icc 4 11, openedIn t n := by
    rw [checked, List.length_flatMap]
    have h4 : ∀ n ∈ Finset.Icc 4 11, (checkedAt t γ n).length = openedIn t n := fun n hn =>
      checked_len F coins_prof γ hn
    simp only [List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, checked_len3]
    rw [h4 4 (by decide), h4 5 (by decide), h4 6 (by decide), h4 7 (by decide), h4 8 (by decide), h4 9 (by decide),
      h4 10 (by decide), h4 11 (by decide)]
    simp [Finset.sum_Icc_succ_top, Finset.Icc_self]
    ring
  omega

theorem Is.ready (ht : Ok t) (h : Is c t seat keeps V vq cov γ 12 mw ms) (hw : WideDone mw t)
    (hs : SummedDone ms t keeps V γ) :
    ReadyCheck c t V vq (checked t γ) (spent t γ) seat keeps := by
  have hnext := h.next_all hw.landed
  have hp3 : ∀ b, place t b 3 = (count t b).1 := fun b => by
    simp [place, Finset.sum_range_succ, gives]
  have hcnt : mw.values.length = mw.count := by
    rw [h.places.2.2, hw.landed, h.places.2.1, placesTo_eq]
    simp [landedTo, valuesTo, List.length_flatMap]
  have hone : ∀ j < (count t false).1, j ≤ mw.one := by
    intro j hj; simp only [Prog.one, h.dealt.1, h.dealt.2.1]; omega
  have hones : ∀ j < (count t true).1, j ≤ ms.one := by
    intro j hj; simp only [Prog.one, h.dealt.2.2.1, h.dealt.2.2.2]; omega
  refine ⟨h.layout, h.indexed, ⟨h.closed, hnext, h.flying, h.ties_all hnext, ?_⟩, ⟨mw, h.wide.1, h.wide.2.2, hcnt,
    h.dealt.2.1, h.dealt.1, hw.taken.1, hw.taken.2, fun j hj => (h.wide.2.1.dealt j (hone j hj)).1, fun hseat => ⟨0, viewOf c mw (mw.path 0), h.view_of hw.landed _,
      ⟨h.readsCheck ht hw.landed hseat 0, h.square_view hnext mw (mw.path 0)⟩, fun j hj => ?_⟩⟩, ⟨ms, h.summed.1, h.summed.2.2, hs.values, h.dealt.2.2.1,
    h.dealt.2.2.2, hs.taken.1, hs.taken.2, fun j hj => (h.summed.2.1.dealt j (hones j hj)).1, fun hk => ?_⟩, ⟨h.ok.1, ?_⟩, ⟨h.ok.2.1, ?_⟩, ⟨h.keptQ.2, h.keptQ.1⟩, h.kept, checked_short ht⟩
  · rw [h.zeros, h.layout.covers]; simp; omega
  · rw [(h.wide.2.1.dealt j (hone j hj)).2]
    simp only [Prog.dealtVal, h.dealt.1, if_pos hj, ptsW, plainAt, lastFirst, if_false, Bool.false_eq_true]
    split_ifs <;> rfl
  · obtain ⟨y, hy⟩ := hs.seen hk
    refine ⟨y, hy, fun j hj => ?_⟩
    rw [(h.summed.2.1.dealt j (hones j hj)).2]
    simp only [Prog.dealtVal, h.dealt.2.2.1, h.dealt.2.2.2, Nat.not_lt_zero, if_false, zero_add, if_pos hj, ptsS, keptAt,
      lastFirst, if_true, Nat.sub_zero]
    split_ifs <;> rfl
  · rw [h.given.1, place_twelve, hp3]; rfl
  · rw [h.given.2, place_twelve, hp3]; rfl
end Refine.MoulinMajorityFull.Packed
