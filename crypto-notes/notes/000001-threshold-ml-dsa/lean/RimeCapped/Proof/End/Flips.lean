import RimeCapped.Proof.End.Flip
import RimeCapped.Proof.End.Top
import RimeCapped.Proof.Top.Table
/-! # Wins at written inputs, summed over the attempts -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row
open scoped ENNReal
namespace End
variable {ρ : Row} {S : Source ρ} {a : Rho × Mat} {img : Vec 6 Fq → Vec 6 Fq}

theorem mean_tsum {α ι : Type} (p : PMF α) (g : ι → α → ℝ≥0∞) : mean p (fun x => ∑' i, g i x) = ∑' i, mean p (g i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem tails_le (p : Core.Player ρ) (x : Joint S × Table) :
    ∑' j, val a img (Tails j) p x ≤ val a img (fun u => Sim.Unwritten u.s) p x := by
  unfold val
  rw [← mean_tsum]
  refine mean_mono _ fun r _ => ?_
  rcases e : r.1.1.owner r.1.2.2.1 with _ | j
  · simp [Tails, e]
  · rw [tsum_eq_single j fun i hi => ind_neg fun v => hi (Option.some.inj (v.2.2.symm.trans e))]
    exact ind_mono fun v => ⟨v.1, v.2.1⟩
variable (hp : ∀ c, ρ.passes c → Peak ρ.P c)
include hp
theorem mem_play {p : Core.Player ρ} {x : Joint S × Table} (h : Sound x) {r} (hr : r ∈ (lawWith hro (play a img p x.1) x.2).support) :
    (∃ T, Sound (r.1.1, T)) ∧ (r.1.2.2.2 → ∃ w, r.1.2.2.1 = r.1.2.1 ++ w1Encode w) := by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  refine ⟨⟨y.2, lawWith_serve_inv (Inv := fun u T => Sound (u, T)) (fun c u T h r hr => ?_) p h y hy⟩, fun v => (mem_finish hz v).2⟩
  exact h.step hp (a := a) (img := img) (c := c) (r := (r.1.1, r.1.2, r.2)) ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
theorem approval_le (p : Core.Player ρ) {x : Joint S × Table} (h : Sound x) :
    val a img (fun u => Core.New .approval u.s.aimed u.s.flagged) p x ≤ val a img (fun u => Sim.Unwritten u.s) p x := by
  refine mean_mono _ fun r hr => ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 fun w => ?_⟩
  obtain ⟨⟨T, s⟩, e⟩ := mem_play hp h hr
  obtain ⟨-, -, mu, m, w', e'⟩ := s.written _ w
  obtain ⟨w'', e⟩ := e v.1
  have n : r.1.2.1 ∉ r.1.1.s.aimed := by simpa only [Core.New, if_true] using v.2
  exact n ((commitment_inj (e.symm.trans e')).1 ▸ m)
theorem released_le (p : Core.Player ρ) {x : Joint S × Table} (h : Sound x) :
    val a img (fun u => Core.New .released u.s.aimed u.s.flagged) p x ≤
      val a img (fun u => Sim.Unwritten u.s) p x + ∑' j, val a img (Heads j) p x := by
  unfold val
  rw [← mean_tsum, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  by_cases w : (r.1.1.s.written r.1.2.2.1).isSome
  · obtain ⟨⟨T, s⟩, -⟩ := mem_play hp h hr
    obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (s.written _ w).2.1
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
    refine ind_mono fun v => ⟨v.1, ?_, w, e⟩
    simpa only [Core.New, reduceCtorEq, if_false] using v.2
  · exact le_add_right (ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 w⟩)
theorem val_flip (hM : 1 < ρ.M) (w : Win) (p : Core.Player ρ) (g : Seed → Out) :
    val a img (fun u => Core.New w u.s.aimed u.s.flagged) p (start S, preload g) ≤
      .ofReal (flip ρ w) * val a img (fun u => Sim.Unwritten u.s) p (start S, preload g) := by
  have h : Sound (start S, preload g) := ⟨fun y hy => by simp only [preload, hy, if_true]; rfl,
    fun y hy e => by simp [preload, hy] at e, fun y e => by cases e⟩
  cases w with
  | approval => simpa only [flip, ENNReal.ofReal_one, one_mul] using approval_le hp p h
  | released =>
    have m := sub_pos.2 hM
    rw [flip, show ρ.M / (ρ.M - 1) = 1 + 1 / (ρ.M - 1) by field_simp; ring, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, add_mul, one_mul]
    refine (released_le hp p h).trans (add_le_add_right ((ENNReal.tsum_le_tsum fun j =>
      undrawn hp hM p _ _ h ⟨Nat.zero_le j, rfl, nofun⟩).trans ?_) _)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tails_le p _) _
end End

theorem flips : Flips := fun ρ κ h S a img w B => by
  rw [Outer.law_preload, Outer.law_preload, ← mean_mul]
  refine mean_mono _ fun g _ => ?_
  rw [End.run_eq, End.run_eq]
  exact End.val_flip (fun c hc => (h.passes c hc).2) h.orders.1 w B g
end RimeCapped
