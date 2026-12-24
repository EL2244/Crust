import Refine.SeedEngine.Proof.Program.Closed.Base
import Refine.SeedEngine.Proof.Program.Placing
import Refine.SeedEngine.Statement.Safe
/-! # The places of regions and rounds, and the rules on the finished plan -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof (mem_members)
variable {c d : Program} {n : ℕ}

theorem full_set {U k : ℕ} (hU : U < 2 ^ k) (h : (members U).card = k) : U = 2 ^ k - 1 := by
  have sub : members U ⊆ Finset.range k := fun j hj => by
    by_contra a
    have := Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 (by simpa using a))))
    rw [(mem_members.1 hj).2] at this; cases this
  have e := Finset.eq_of_subset_of_card_le sub (by simp [h])
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hj : j < k
  · simpa [hj] using (mem_members.1 (e ▸ Finset.mem_range.2 hj)).2
  · simpa [hj] using Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
theorem Within.card_le {U V : U32} (h : Within U V) : card U ≤ card V := Finset.card_le_card fun j hj => by
  rw [mem_members] at hj ⊢
  have := congrArg (·.testBit j) h
  simp only [Nat.testBit_and, hj.2, Bool.true_and] at this
  exact ⟨hj.1, this⟩

section
variable (h : Sound d n)
include h
theorem settle_regions : (settle d).plan.regions.val = placed (d.plan.regions.val.map (restream id)) := by
  rw [show d.plan.regions.val.map (restream id) = d.plan.regions.val from List.map_id _]
  exact vec_val (by rw [(placed_all _).1]; have := h.regions_le; have := h.small; omega)
theorem settle_length : (settle d).plan.regions.val.length = d.plan.regions.val.length := placed_length id (settle_regions h)
theorem settle_region {r : ℕ} (hr : r < d.plan.regions.val.length) :
    region (settle d).plan r = { region d.plan r with start := (region (settle d).plan r).start } := placed_region id (settle_regions h) hr
theorem roundsOf_le (hw : d.plan.weighed.val ≤ n) : roundsOf d ≤ n := max_le hw (most_le fun x hx => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  exact (h.steps s hs).1)
theorem settle_rounds (hw : d.plan.weighed.val ≤ n) : (settle d).plan.rounds.val = (List.range' 1 (roundsOf d)).map fun r =>
    vec (((List.range d.plan.steps.val.length).filter fun p => (step d.plan p).round.val = r).map word) :=
  vec_val (by have := roundsOf_le h hw; have := h.small; simp; omega)
theorem settle_from (g : Core d) {w u} (hw : w < d.plan.nodes.val.length) (a : From d.plan w u) : DrawnFrom (settle d).plan w u := by
  obtain ⟨G, a, h1, h2⟩ := a
  have := (g.nodes w hw).2.2.2.2
  rw [h1] at this
  exact ⟨G, a, .inl h1, by rw [settle_region h this.1]; exact h2⟩
theorem settle_stays (g : Core d) {w r} (a : Stays d w r) : StandsBy (settle d).plan w r :=
  ⟨a.1.1, a.2.1, fun t ht => ⟨a.1.2 t ht, by simp [(h.steps t ht).2.2.2.1]⟩, fun G x e => (a.2.2 G x e).imp (fun u => ⟨G, x, e, by rw [settle_region h (g.inside a.1.1 e)]; exact u⟩)
    fun u => ⟨G, x, e, by rw [settle_region h (g.inside a.1.1 e)]; exact u⟩⟩

theorem settle_regular (g : Core d) (hw : d.plan.weighed.val ≤ n) (hf : d.plan.folds.val ≠ [])
    (hr : ∃ k : Usize, 1 ≤ k.val ∧ k.val ≤ 41 ∧ (d.plan.folds.val.map (·.ring)).Sublist [.K, .F, .L k, .Six, .Large6])
    (hb : ∀ s ∈ d.plan.steps.val, ∀ k, s.ring = .L k → k.val = checkBits d.plan ∧
      (s.slot.val ≠ 0 → ∃ F ∈ d.plan.folds.val, F.by_slot.val ≠ []))
    (hk : guards d.plan &&& preparers d.plan = guards d.plan) : Regular (settle d).plan := by
  have hs := h.small
  have R : rounds (settle d).plan = roundsOf d := by rw [rounds, settle_rounds h hw]; simp
  have rl := settle_length h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := g.parties
  refine ⟨⟨h.terms, ⟨p1, p2, p5.trans_le p3.card_le, fun a _ => ?_⟩, ?_, fun w hw => ?_, fun p hp => ?_, fun p hp => ?_, fun r h1 h2 => ?_⟩,
    (if_neg (by simp [show (settle d).plan.run = false from h.modes.2.2.1])).mpr ⟨h.modes.2.2.2, hf⟩,
    ⟨by simp [show (settle d).plan.checks.val = [] from h.modes.2.2.2],
    hr.imp fun k a => ⟨a.1, a.2.1, a.2.2.trans (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons _ (.refl _))))))⟩⟩, h.kind.1, hk⟩
  · rcases p7 with e | e
    · exact absurd a (by show ¬ 1 < d.plan.terms.slots.val; omega)
    · exact full_set (Nat.left_le_or.trans_lt p1) e
  · have := h.lengths
    have := h.steps_le
    have := h.lines_le
    have := h.regions_le
    have := roundsOf_le h hw
    have : (d.plan.steps.val.map fun s => s.count.val).sum ≤ n := le_trans (List.sum_le_sum fun s _ => Nat.le_succ _) h.sums.1
    rw [R, rl, Proof.cap_eq]
    show d.plan.nodes.val.length < _ ∧ d.plan.steps.val.length < _ ∧ d.plan.publics.val.length < _ ∧ d.plan.lines.val.length < _ ∧ _ ∧ _ ∧
      (d.plan.steps.val.map fun s => s.count.val).sum < _
    omega
  · exact nodeOk_placed id (settle_regions h) g rfl rfl rfl hw
  · have W : Wider { d.plan with rounds := (settle d).plan.rounds, folds := d.plan.folds } (settle d).plan :=
      ⟨rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, rl.ge, fun r hr => by
        rw [settle_region h hr]; exact ⟨rfl, le_rfl⟩⟩
    refine W.stepOk le_rfl rfl (fun w hw r a e => g.inside hw (.inl e)) hp (g.steps p hp (settle d).plan.rounds d.plan.folds ?_ (hb _ (get_mem hp)))
    rw [show (settle d).plan.rounds.val.length = roundsOf d from R]
    exact le_max_of_le_right (le_most (List.mem_map.2 ⟨_, get_mem hp, rfl⟩))
  · have := h.publics (shown d.plan p) (by rw [← Proof.shown_eq (P := d.plan) hp]; exact List.getElem_mem _)
    exact ⟨this.1.up, by rw [Proof.cap_eq]; show (shown d.plan p).count.val < _; omega⟩
  · rw [R] at h2
    have hl := h.steps_le
    rw [places, settle_rounds h hw, getElem!_pos _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range']
    rw [vec_val (by rw [List.length_map]; exact (List.length_filter_le ..).trans_lt (by simp; omega)),
      show 1 + 1 * (r - 1) = r by omega]
    refine (List.map_map ..).trans ((List.map_congr_left fun p hp => ?_).trans (List.map_id _))
    exact word_val (by have := List.mem_range.1 (List.mem_of_mem_filter hp); omega)

theorem settle_draw (g : Core d) (z : Zoned d.plan) : DrawOk (settle d).plan := drawOk_placed h id (settle_regions h) g z rfl rfl
end

end Refine.SeedEngine.Batch.Build
