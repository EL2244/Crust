import Refine.MoulinUnaided.Proof.GameOnline
import MoulinUnaided.Witness.Main
/-! # Tools for paths of the game on the code -/
noncomputable section
namespace Refine.MoulinUnaided.Witness
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided Finset Classical Function Middle Refine.Feed
open IdealSigner (Oracle)

/-- The goal of delivery reads the log alone. -/
theorem delivered_back {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {c : Feed.Code S} {M : Model S} (a) (g : Config S)
    (g' : Config c.scheme) (e : g.log = backLog g'.log) : M.delivered a g = (modelWith c M).delivered a g' := by
  obtain ⟨p, r⟩ := a
  have notes : (backLog g'.log).notes = g'.log.notes := by
    funext i n; simp only [Log.notes, backLog, List.flatMap_map]; congr 1; funext x; cases x <;> rfl
  have clean : (backLog g'.log).Clean = g'.log.Clean := by funext x; simp only [Log.Clean, party_back, corrupt_back]
  have serves : (backLog g'.log).Serves r = g'.log.Serves r := by
    funext x; simp only [Log.Serves, Log.Holds, started_back, noted_back, party_back, approved_back, echoed_back]; rfl
  have ready : (backLog g'.log).Ready true r = g'.log.Ready true r := by unfold Log.Ready; rw [clean, serves]
  have fits : M.Fitting (backLog g'.log) = (modelWith c M).Fitting g'.log := by funext x; unfold Model.Fitting; rw [clean]; rfl
  have live : M.Live (backLog g'.log) true p r = (modelWith c M).Live g'.log true p r := by
    simp only [Model.Live, corrupt_back, started_back, ready, fits, protects_back, line_back]
  have signed : (backLog g'.log).signed p r = g'.log.signed p r := by simp only [Log.signed, notes]; congr 2
  simp only [Model.delivered, e, live, signed]
theorem lifted_mem {γ γ' : Type} {Rel : γ → γ' → Prop} {μ : PMF γ} {μ' : PMF γ'} (h : Lifted Rel μ μ')
    (one : ∀ a b a', Rel a a' → Rel b a' → a = b) {a} (ha : a ∈ μ.support) : ∃ a' ∈ μ'.support, Rel a a' := by
  have e := h Prop (fun x => .pure (x = a)) (fun x' => .pure (Rel a x')) fun x x' r =>
    congrArg PMF.pure (propext ⟨fun e => e ▸ r, one _ _ _ r⟩)
  obtain ⟨x', hx, m⟩ := (PMF.mem_support_bind_iff ..).1 (e ▸ (PMF.mem_support_bind_iff ..).2
    ⟨a, ha, (PMF.mem_support_pure_iff ..).2 (eq_true rfl).symm⟩ : True ∈ (μ'.bind fun x' => PMF.pure (Rel a x')).support)
  exact ⟨x', hx, of_eq_true ((PMF.mem_support_pure_iff ..).1 m).symm⟩
theorem law_fixed {γ : Type} {g} (q : Prog Oracle Oracle.Answer γ) : lawWith (Env.fixed g).answer q () = (fixed g q).map (·, ()) := by
  induction q with
  | ret a => exact (PMF.pure_map (fun x : γ => (x, ())) a).symm
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (PMF.pure_bind ..).trans (ih _)
end Refine.MoulinUnaided.Witness
