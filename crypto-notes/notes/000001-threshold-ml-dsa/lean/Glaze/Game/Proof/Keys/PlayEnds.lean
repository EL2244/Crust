import MoulinUnaided.Proof.Played.EngineRelayed
/-! # A run under pads that cancel gives shares of the planned values -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset Function MoulinUnaided.Played
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
open Witness (takes)
variable {G : Setup} {Γ : Suite G}

attribute [local irreducible] cell uncell evened padOf honestRun Calm.keptOf Calm.opened Tape.replay Tape.Goes Engine.Witness.ran in
theorem ends_sums {t : Task G} {ρ : Rules G} {n} (hG : G.Ok) (ht : t.Ok) (hL : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n) {z}
    (hz : ∀ (D : Scene G) x, D.t = t → D.L = ρ.lay t → fresh D x = z → ¬ Halts D 0 x) :
    Ends (scene ρ (lone fun k => uncell fun c => z (k, c)) t) fun a out => let D := scene ρ (lone fun k => uncell fun c => z (k, c)) t
      ∃ x, fresh D x = z ∧ (Engine.Witness.ran D 0 x).1 = some out ∧ ∀ v, Engine.Witness.InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown t p c) →
        ∑ j ∈ t.old, (a j).σ v = D.L.exact z v := fun v hv => by
  obtain ⟨i, hi⟩ := Small.old_nonempty hG ht
  let y (k : Fin 176) : O := uncell fun c => z (k, c)
  have mem (j : Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  let D := scene ρ (lone y) t
  let τ (j : Party G) : Tape G := plainTape (if j = i then 1 else 0) 0
  have hτ (j) := (nulls G j 0 rfl _ (mem j)).1
  have hD : Start D := ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  have hf : fresh D (fun j => (τ j).x) = z := (funext fun x => by
    refine (sum_congr rfl (g := fun j => if j = i then z x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos (show i ∈ D.t.old from hi)])
    refine (congrArg (cell · x.2) (phase_plain D (y := y) rfl (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    exacts [cell_uncell _ _, cell_zero _])
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz D (fun j => (τ j).x) rfl rfl hf)
  obtain ⟨b, hb⟩ : ∃ b, Calm.opened D (fun j => (τ j).x) = b := ⟨_, rfl⟩
  let X : Crew G := ⟨fun j => { τ j with pad := evened t.old (fun j => padOf (v j b)) j }, fun _ _ => (0, 0, 1, 0), 0⟩
  have h : Calm.Even X D := ⟨ownR, sums_hold, hD, fun j _ => (rangedOf G j _ (hτ j)).toSized.padded _, sum_evened ⟨i, hi⟩ _⟩
  have e := h.named_eq (skip := ∅) (v := v) (fun j _ => by
    rw [show Calm.opened D (fun j => (X.τ j).x) = b from hb]; exact cong_evened (hv b) j) (by simp) (by simp)
  have c0 := coins_plain X D rfl
  rw [Calm.outcome, show (X.ran D).1 = some out from ho, Option.elim_some, if_pos fun j _ => Calm.pass_of_goes
    ((goes_pad (τ j) _ j _ _).2 (goes_plain _ j (by rw [late_c1, c0]) (late_lane _ _ c0) (mem j) _ _))] at e
  refine ⟨Calm.keptOf X D out, out, ?_, fun j hj => by unfold Calm.keptOf; rw [if_pos hj], _, hf, ho, fun u hu hs =>
    (h.sum_kept out hu hs).trans (by
      have ex : (fun j => (X.τ j).x) = fun j => (τ j).x := rfl
      rw [Crew.val, Crew.fresh, ex, hf])⟩
  rw [lifts_named, PMF.mem_support_bind_iff]
  refine ⟨τ, by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨X.c, PMF.mem_support_uniformOfFintype _, (congrArg (_ ∈ PMF.support ·) (Eq.trans ?_ e)).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
  simp only [X, D, y, replay_pad]
end MoulinUnaided.EngineWire.Played
