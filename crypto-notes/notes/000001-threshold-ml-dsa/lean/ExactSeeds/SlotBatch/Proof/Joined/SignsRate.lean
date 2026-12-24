import ExactSeeds.SlotBatch.Proof.Joined.Signs
import ExactSeeds.SlotRuns.Witness.FurtherRelease
/-! # What follows from the outcome of an honest batch and run -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open ExactSeeds.Proof (muOf pass_accepted digest_fixedHash)
open ExactSeeds.Proof.Loop (capped cappedPass_eq pass_of_capped expected_eq law_sample_seq law_pure)
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

variable {H : Bytes → Out} {σ : Slots} {a : Rho × Mat} {s : Pair} {msg : Bytes}
/-- A signature of the loop is that of a stock pass. -/
theorem loop_pass {mu : Bytes} {x : Sig} : ∀ k, some x ∈ (law (firstSome (Completes.cappedPass (fixedHash H) σ a.2 s mu) k)).support →
    ∃ y, capped H σ a.2 s mu y = some x
  | 0, h => by rw [firstSome_zero, law_pure] at h; cases (PMF.mem_support_pure_iff _ _).1 h
  | k + 1, h => by
    rw [firstSome_succ, cappedPass_eq, bind_assoc, law_sample_seq, PMF.mem_support_bind_iff] at h
    obtain ⟨y, -, h⟩ := h
    rw [pure_bind] at h
    cases e : capped H σ a.2 s mu y with
    | none => rw [e, Option.elim_none, ← cappedPass_eq] at h; exact loop_pass k h
    | some z =>
      rw [e, Option.elim_some, law_pure] at h
      exact ⟨y, e.trans ((PMF.mem_support_pure_iff _ _).1 h).symm⟩
theorem delivered_of (h2 : size s.2 ≤ 4) {y x} (e : capped H σ a.2 s (muOf H (.of a (image a.2 s)) msg) y = some x) :
    Delivered H a s msg (some x, {y | ∃ σ ∈ some x, y = (msg, σ)}, {msg}) :=
  ⟨x, rfl, ⟨x, rfl, rfl⟩, rfl, pass_accepted H a h2 _ (pass_of_capped e)⟩

theorem accepted_of (h : Signs) : Accepted := fun H Γ G J C a s x k k' n f g X h1 h2 keeps => by
  refine (event_le_add_statDist _ _ _).trans (add_le_of_nonpos_of_le (le_of_eq ?_) (h H Γ G J C a s x k k' n f g X h1 h2 keeps))
  rw [ENNReal.toReal_eq_zero_iff, ← mean_ind]
  refine .inl ((mean_ind_eq_zero _ _).2 fun o ho ⟨some', no⟩ => no ?_)
  obtain ⟨w, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  split_ifs at ho
  · rw [expected_eq] at ho
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 some'
    obtain ⟨y, e⟩ := loop_pass k hz
    exact delivered_of h2 e
  · cases (PMF.mem_support_pure_iff _ _).1 ho
    exact absurd rfl some'

theorem releases_of (h : Signs) : Releases := fun H Γ G J C a s x k k' n mu f g X h1 h2 keeps hmu => by
  obtain rfl : muOf H (.of a (image a.2 s)) x.msg = mu := Prog.ret.inj ((digest_fixedHash ..).symm.trans hmu)
  have near := h H Γ G J C a s x k k' n f g X h1 h2 keeps
  rw [statDist_comm] at near
  have gap := (event_le_add_statDist _ _ {o | Delivered H a s x.msg o}).trans (add_le_add le_rfl near)
  refine sub_le_iff_le_add.2 (le_trans (sub_le_iff_le_add.2 (sub_le_iff_le_add.2
    ((SlotRuns.Witness.capped_often H Γ.σ Γ.setting.B a.2 _ h1 h2).trans (add_le_add ?_ le_rfl)))) gap)
  rw [short, ← ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, event_ne_top _ _⟩) ?_
  rw [← mean_ind, ← mean_ind, show ∀ (p : PMF Batch.Opened) (f : Batch.Opened → PMF Completes.Outcome), p >>= f = p.bind f from
    fun _ _ => rfl, mean_bind, ← mean_add, ← mean_const (Batch.openings J.D.batch x.y.r) (mean (nonce 5) _)]
  refine mean_mono _ fun o _ => ?_
  by_cases all : ∀ i < k, o.Gives J.D.batch 0 x.y.r .low i
  · refine le_trans ?_ le_self_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero X.sizes.1.ne'
    rw [if_pos all, expected_eq, mean_map, firstSome_succ, cappedPass_eq, bind_assoc, law_sample_seq, mean_bind]
    refine mean_mono _ fun y _ => ?_
    rw [pure_bind]
    cases e : capped H Γ.σ a.2 s _ y with
    | none => exact (ind_neg (not_not.2 rfl)).le.trans zero_le
    | some σ =>
      rw [Option.elim_some, law_pure, mean_pure]
      exact ind_mono fun _ => delivered_of h2 e
  · exact (mean_ind_le_one _ _).trans (le_add_left (ind_pos all).ge)

theorem accepted : Accepted := accepted_of signs
theorem releases : Releases := releases_of signs
end ExactSeeds.SlotBatch.Joined.Proof
