import RimeCapped.Levers.Proof.Any.End.Undrawn
import RimeCapped.Proof.End.Flips
/-! # Any T of N: wins at written inputs, summed over the teams -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro mean_tsum)
open Levers.End (Tidy)
open scoped ENNReal
namespace End
variable {G : Sharing} {S : Source G} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq}

theorem tails_le (p : Core.Player G) (x : Joint S × Table) :
    ∑' m, val a shown img (Tails m) p x ≤ val a shown img (fun u => Sim.Unwritten u.s) p x := by
  unfold val
  rw [← mean_tsum]
  refine mean_mono _ fun r _ => ?_
  rcases e : r.1.1.owner r.1.2.2.1 with _ | m
  · simp [Tails, e]
  · rw [tsum_eq_single m fun i hi => ind_neg fun v => hi (Option.some.inj (v.2.2.symm.trans e))]
    exact ind_mono fun v => ⟨v.1, v.2.1⟩
theorem approval_le (hp : Tidy G.ρ) (p : Core.Player G) {x : Joint S × Table} (h : Sound x) :
    val a shown img (fun u => Sim.New .approval u.s) p x ≤ val a shown img (fun u => Sim.Unwritten u.s) p x := by
  rw [val_eq, val_eq a shown img fun u => Sim.Unwritten u.s]
  refine mean_mono _ fun r hr => ?_
  have s := lawWith_inv (Inv := Sound) (fun c x h r hr => h.step hp hr) p h r hr
  rw [val_ret, val_ret]
  refine mean_mono _ fun d hd => ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 fun w => ?_⟩
  obtain ⟨-, -, mu, m, w', e'⟩ := s.written _ w
  obtain ⟨-, w'', e⟩ := mem_finish hd v.1
  have n : d.1.1 ∉ r.2.1.s.log.aimed := by simpa only [Sim.New, RimeCapped.Core.New, if_true] using v.2
  exact n ((commitment_inj (e.symm.trans e')).1 ▸ m)
theorem released_le (hp : Tidy G.ρ) (p : Core.Player G) {x : Joint S × Table} (h : Sound x) : val a shown img (fun u => Sim.New .released u.s) p x ≤
    val a shown img (fun u => Sim.Unwritten u.s) p x + ∑' m, val a shown img (Heads m) p x := by
  simp only [val_eq a shown img _ p]
  rw [← mean_tsum, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  have s := lawWith_inv (Inv := Sound) (fun c x h r hr => h.step hp hr) p h r hr
  simp only [val_ret]
  rw [← mean_tsum, ← mean_add]
  refine mean_mono _ fun d _ => ?_
  by_cases w : (r.2.1.s.written d.1.2.1).isSome
  · obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 (s.written _ w).2.1
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum m))
    refine ind_mono fun v => ⟨v.1, ?_, w, e⟩
    simpa only [Sim.New, RimeCapped.Core.New, reduceCtorEq, if_false] using v.2
  · exact le_add_right (ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 w⟩)
theorem val_flip {κ : Choice} (F : Levers.Fit G.ρ κ) (x φ : Centre) (w : Win) (p : Core.Player G) (g : Seed → Out) :
    val a shown img (fun u => Sim.New w u.s) p (start (own G x φ), preload g) ≤
      .ofReal (flip G.ρ w) * val a shown img (fun u => Sim.Unwritten u.s) p (start (own G x φ), preload g) := by
  have hp : Tidy G.ρ := ⟨fun c hc => (F.passes c hc).2, fun I x => (F.moves I x).1⟩
  have h : Sound (start (own G x φ), preload g) := ⟨fun y hy => by simp only [preload, hy, if_true]; rfl,
    fun y hy e => by simp [preload, hy] at e, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  cases w with
  | approval => simpa only [flip, ENNReal.ofReal_one, one_mul] using approval_le hp p h
  | released =>
    rw [flip, ENNReal.ofReal_add zero_le_one (div_nonneg zero_le_one F.flip_pos.le), ENNReal.ofReal_one, add_mul, one_mul]
    refine (released_le hp p h).trans (add_le_add_right ((ENNReal.tsum_le_tsum fun m =>
      undrawn hp F.pick.1 F.orders.1 (toss_mixed F) p _ _ h (Nat.zero_le _) nofun).trans ?_) _)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tails_le p _) _
end End

theorem flips : Flips := fun G κ h x φ a shown img w B => by
  rw [Outer.law_preload, Outer.law_preload, ← mean_mul]
  refine mean_mono _ fun g _ => ?_
  rw [End.run_eq, End.run_eq]
  exact End.val_flip h x φ w B g
end RimeCapped.Levers.Any
