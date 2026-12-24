import Refine.MoulinSealedBound.Forks
import Refine.MoulinSealedBound.Proof.Transfer
import MoulinMajority.Sealed.OnBytes.Forks.Proof
/-! # Few forks lie within the budget on the code -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open scoped ENNReal
theorem upper_mono {f g : Refine.Moulin.Drawn → ℝ≥0∞} (h : f ≤ g) (one : ∀ d, g d ≤ 1) : upper f ≤ upper g := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le one ?_))))
    (le_iInf fun u => le_iInf fun m => le_iInf fun hu => iInf_le_of_le u (iInf_le_of_le m (iInf_le_of_le (h.trans hu) le_rfl)))
  have : MeasureTheory.IsProbabilityMeasure Refine.Moulin.Drawn.dist := by unfold Refine.Moulin.Drawn.dist; infer_instance
  simp
theorem sound_serve {N : Setting G V} (hG : G.Ok) (g) (p : Prog (Threshold.Move (onBytes N)) Threshold.Move.Reply α) : ∀ c : Config (onBytes N),
    Sealed.OnBytes.Sound (asRead c) → ∀ z ∈ (fixed g (p.serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c)).support, Sealed.OnBytes.Sound (asRead z.2) := by
  induction p with
  | ret a => exact fun c s z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact s
  | draw q k ih => exact fun c s z m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b c s z m
  | ask x k ih =>
    intro c s z m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
    exact ih _ _ ((sound_bytes hG x s).support g y my) z m
theorem within_at (words : Says) {N : Setting G V} {K r} {win : Goal (layered N.form) α} {A} (hN : Suits N) (hK : Refine.Moulin.Sized K) (e : ℕ → ℕ)
    (few : ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) : chanceForked N K r e win A ≤ chance N K r win A := by
  refine upper_mono (fun d => ?_) fun d => PMF.coe_le_one _ _
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  show playWith N _ _ win A True ≤ playWith N _ _ win A True
  rw [← avg_true, ← avg_true, playWith, playWith, bind', bind']
  refine Hop.avg_le_avg fun y my => ?_
  rw [bind', bind']
  refine Hop.avg_le_avg fun w mw => ?_
  have same := words G V α N (tablesOf K r d) (fun x => x.law.support_nonempty.some) A hN hK y my
  obtain ⟨z, mz, ez⟩ := (PMF.mem_support_map_iff ..).1 (same ▸ (PMF.mem_support_map_iff ..).2 ⟨w, mw, rfl⟩ :)
  have good := setup_good (N := N) _ y (fixed_setup (N := N) _ ▸ my)
  have first : Sealed.OnBytes.Sound (asRead (⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, ()⟩ : Config (onBytes N))) := ⟨fun j v => by
      obtain ⟨k, v, e⟩ := List.mem_map.1 ((asRead_bad ..).1 v); cases e; exact mem_toList.1 v,
    fun i p a (v : (y.2.1 i).2.procs p = some a) => (by rw [(good i).1] at v; cases v), fun _ _ _ _ _ _ _ _ v => by simp [asRead] at v⟩
  have s := sound_serve hN.laid.ok _ _ _ first z mz
  have el : (asRead z.2).log = w.2.log := congrArg (·.2.1) ez
  have key (v : Forked N.form w.2.log e) : Budget w.2.log := by
    rw [← el] at v ⊢
    exact fewHits G V N.form _ e hN.laid.ok s.1 fun i run x y t rid n l m =>
      have ok := s.2.2 _ _ _ _ _ _ _ _ m
      ⟨ok, v _ _ _ _ _ _ _ _ m, few _ (ok.2.1.mono ok.1)⟩
  rw [Hop.avg_map, Hop.avg_map]
  refine Hop.avg_le_avg fun b _ => ?_
  dsimp only [Function.comp]
  split_ifs with u v
  exacts [le_rfl, (v (u.imp_right fun u => ⟨u.1, key u.2⟩)).elim, zero_le_one, le_rfl]
theorem Suits.half {N : Setting G V} (s : Suits N) (ρ) (h : (G.members ρ).Nonempty) : G.f ρ + G.threshold ρ / 2 < G.threshold ρ := by
  have := ((s.laid.ok.2 ρ).2.2.resolve_left h.ne_empty).1
  unfold Setup.f; omega
theorem within_of (words : Says) : ForksWithin := fun _ _ _ _ _ _ _ _ hN hK => ⟨within_at words hN hK, within_at words hN hK _ hN.half⟩
end Refine.MoulinSealedBound
