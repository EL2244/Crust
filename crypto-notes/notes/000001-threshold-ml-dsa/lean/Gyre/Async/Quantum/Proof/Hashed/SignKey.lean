import Gyre.Async.Quantum.Proof.Hashed.Keyed
import Gyre.Async.Quantum.Proof.Hashed.SignFine
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Sign
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Hashed.Keyed Classical
variable {L : Type} [Field L] [Algebra Fq L] {c : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)}
theorem held_true (hG : c.Good) (hr : c.Reachable .none σ) {s b D} (he : σ.Had (.echoed (.deal s b D)))
    {d} (hd : d ∈ Ctx.counted .none s b D) (hl : ¬ c.Lucky s d.1 d.2) {v} (hv : v ∈ c.layout s d.2.prev) :
    held c σ s d.1 d.2 v = c.truePt s 0 d.1 d.2 v := by
  have hI := Dealing.inv_reach hG hr
  obtain ⟨⟨js, h1, h2, h3⟩, -⟩ := Top.countedGood c hG σ hr s b D he d hd
  have fam : ∀ y ∈ σ.procs, ∀ j sh xs, .joined s j sh ∈ y.mem → .pts s d.1 d.2 xs ∈ y.mem →
      xs = (c.layout s d.2.prev).map (c.truePt s j d.1 d.2) := fun y hy j sh xs hj hp => by
    obtain ⟨x, hx, he⟩ := he
    obtain ⟨hdo, hro⟩ := hI.facts x hx _ he s b D rfl
    obtain ⟨hi, hc⟩ := Dealing.counted_mem hd
    have hP := Dealing.counted_passers hG hI hdo hro (Dealing.members_bounds hi).1 hc
    obtain ⟨-, j', sh', hj', hfrom⟩ := hI.facts y hy _ hp
    obtain ⟨rfl, -⟩ := (hI.once y hy).2 _ _ _ _ _ hj hj'
    exact Dealing.ptsFrom_true hG (fun σ hσ => Top.oneDecision c hG σ hσ) hro hdo.2.2 (Dealing.sound_of_noLuck hl hP)
      (Dealing.tight_of_noLuck hl hP) hfrom
  obtain ⟨x₀, hx₀, e₀⟩ := he
  have ok : c.committeeOk s.committee = true := (hI.facts x₀ hx₀ _ e₀ s b D rfl).2
  have nd : s.committee.ps.Nodup := by
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    tauto
  unfold held
  dsimp only
  generalize hf : (fun j : ℕ => σ.procs.find? fun x => (x.joinedAt s).any (·.1 = j) && (x.ptsOn s d.1 d.2).isSome) = f
  have hf' (j : ℕ) : (σ.procs.find? fun x => (x.joinedAt s).any (·.1 = j) && (x.ptsOn s d.1 d.2).isSome) = f j := congrFun hf j
  simp only [hf']
  have len : s.f < (s.members.filter fun j => (f j).isSome).length := by
    obtain ⟨k1, k2⟩ := Dealing.memberSet_spec.1 h1
    refine h2.trans_le (List.subperm_of_subset k1 fun j hj => List.mem_filter.2 ⟨k2 j hj, ?_⟩).length_le
    obtain ⟨x, hx, hp, key, item, hg⟩ := h3 j hj
    obtain ⟨-, j', sh, hj', -⟩ := hI.facts x hx _ hg
    obtain rfl : j' = j := Dealing.party_inj nd (hI.facts x hx _ hj').1 hp
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨xs, hxs⟩ := good_pts σ hr n x hn _ _ _ _ _ hg
    obtain ⟨ys, hys⟩ := Opening.ptsOn_some hxs
    rw [← hf', List.find?_isSome]
    refine ⟨x, hx, ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, x.joinedAt s = some y :=
      Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, hj', by simp⟩)
    simp [hy, hys, ((hI.once x hx).2 _ _ _ _ _ (Opening.joinedAt_mem hy) hj').1]
  rw [interp_congr c.I (v' := fun j => c.truePt s j d.1 d.2 v) fun j hj => ?_]
  · refine interp_of_isPoly c.I ((Dealing.members_nodup.filter _).sublist (List.take_sublist ..)) (fun l hl => ?_)
      (Opening.truePt_isPoly c s d.1 d.2 v) (by rw [List.length_take]; omega) 0
    have := (Dealing.members_bounds (List.mem_filter.1 (List.mem_of_mem_take hl)).1).2
    have := (Dealing.sized ok).2.2.2
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 (List.mem_of_mem_take hj)).2
    rw [hx, Option.elim_some]
    rw [← hf'] at hx
    have k := List.find?_some hx
    simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at k
    obtain ⟨⟨y, hy, rfl⟩, xs, hxs⟩ := k
    rw [Ctx.myPt, hxs, Option.getD_some, fam x (List.mem_of_find?_eq_some hx) _ _ xs (Opening.joinedAt_mem hy)
      (Opening.ptsOn_mem hxs), Opening.getD_map_idxOf _ hv]
theorem vals_held (hG : c.Good) (hr : c.Reachable .none σ) {s run pub} (hu : σ.Had (.used s .pub run pub))
    (hL : ∀ b D, σ.Had (.echoed (.deal s b D)) → ∀ d ∈ Ctx.counted .none s b D, ¬ c.Lucky s d.1 d.2) :
    c.stepVals .none s pub .pub (held c σ s) = c.stepVals .none s pub .pub (c.truePt s 0) := by
  have one : pub.deals.length = 1 := by
    rcases (Top.usedCounted c hG σ hr s _ run pub hu).2.2.2 with h | h
    · exact h.2
    · obtain ⟨_, e⟩ := Opening.pre_of_mul h.2.1
      cases e
  obtain ⟨D, hD⟩ := List.length_eq_one_iff.1 one
  obtain ⟨x, hx, hu⟩ := hu
  have he := (Top.heldCounts c hG σ hr s 1 D ⟨x, hx, (Top.afterHold c hG σ hr x hx s _ run pub hu).2.2.1 0 D
    (by rw [hD]; rfl)⟩).1
  refine Opening.stepVals_congr (fun b d hd v hv => ?_) _
  rw [hD] at hd hv
  cases b with
  | zero =>
    have h0 : d.2.prev = [] := List.length_eq_zero_iff.1 (Nat.succ.inj (Opening.counted_b hd))
    exact held_true hG hr he hd (hL _ _ he d hd) (h0 ▸ hv)
  | succ b => simp [Ctx.countedAll] at hd
end Gyre.Async.Hashed.Sign
