import Rime.Estimates.Repair.Witness.Controls.MoveCall
noncomputable section
namespace Rime.Estimates.Repair.Live.Mv
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (Toy ev)
open Rime.Estimates.Live (honest)
open Rime.Estimates.Repair.Control (Reach Gets Only Capped onlyOf' getsOf' noDraw_give noDraw_publish reach_key)
variable {y : Toy} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out} {q a b : Party y.G} [M : Caps]
  (hy : y.Fit) (hr : ∀ i, Honest i → Ready T sess i) (hq : Honest q) (ha : Honest a) (aq : a ≠ q) (hk : 0 < M.devices)
include hy hr hq ha aq hk
theorem ne_toy (h₁ : M.keys = 1) : ∃ l s k r q q' ek, q' ≠ q ∧
    Capped (toyTable T sess fips) l s ⟨.publish k r q', some ek⟩ (.publish k r q) (·.isSome) (· = none) := by
  refine ⟨keyPlay T, mst T (signers0 y) (homes0 y) [] [] [] 0, 0, rec0 y, q, a, (), aq, reach_key hy hr, getsOf' _ _ _ _ ?_, _,
    reach_publish hy hr ha hk (by omega), onlyOf' _ _ _ (noDraw_publish ..) _
      (publish_capped hq hk (by simp [addPair, within, aq.symm, h₁]))⟩
  rw [ev_publish 0 q hk hq (pr := []) (pr' := [(0, 0, q)]) (by simp [addPair, within, h₁])]; rfl
variable (hn : y.t + 1 ≤ y.n) (hb : Honest b) (bq : b ≠ q) (hg : 0 < M.messages) (hB : 0 < M.perKey)
include hn hb bq hg hB
theorem unshown_toy (he : 2 ≤ M.keys) : ∃ l s n a q q' ek k r s', Honest q ∧ q' ≠ q ∧ s.signers[n]? = some a ∧
    (a.1.gid, q', ek) ∈ s.shown ∧ (a.1.gid, q, ek) ∉ s.shown ∧ Reach (toyTable T sess fips) l s ∧
    Only (toyTable T sess fips) s (.give n q ek) (· = none) ∧
    Reach (toyTable T sess fips) (l ++ [⟨.publish k r q, some ek⟩]) s' ∧ Gets (toyTable T sess fips) s' (.give n q ek) (·.isSome) := by
  have no : ((0 : Dig), q, ()) ∉ [((0 : Dig), a, ())] := by simp [aq.symm]
  have r := reach_publish (fips := fips) hy hr ha hk (by omega)
  refine ⟨_, _, (honest y).idxOf b, (group0 y, held0 y b), q, a, (), 0, rec0 y, _, hq, aq, signers0_get hb,
    List.mem_singleton.2 rfl, no, r, onlyOf' _ _ _ (noDraw_give ..) _ (give_none hq hb (.inl no)),
    reach_one r (ev_publish 0 q hk hq (pr := [(0, 0, a)]) (pr' := [(0, 0, a), (0, 0, q)])
      (by simp [addPair, within, aq.symm]; omega) _ _ _ _ _), getsOf' _ _ _ _ ?_⟩
  rw [give_first hy hn hq hb bq hg hB List.mem_cons_self]; rfl
theorem gift_toy (ab : a ≠ b) (he : 0 < M.keys) (h₁ : M.perKey = 1 ∨ M.messages = 1) : ∃ l s n n' q ek p, s.gifts = [] ∧
    (∃ a a', s.signers[n]? = some a ∧ s.signers[n']? = some a' ∧ a.2.i ≠ a'.2.i) ∧
    Capped (toyTable T sess fips) l s ⟨.give n' q ek, some p⟩ (.give n q ek) (·.isSome) (· = none) := by
  have r := reach_publish (fips := fips) hy hr hq hk he
  have full : addGift [((.inl b : Home y.G), (0 : Dig), b, q, ())] (.inl a, 0, a, q, ()) = none := by
    unfold addGift within
    rw [if_neg (by simp [ab]), if_neg fun h => by simp at h; omega]
  refine ⟨_, _, (honest y).idxOf a, (honest y).idxOf b, q, (), parcelOf b q, rfl,
    ⟨_, _, signers0_get ha, signers0_get hb, ab⟩, r, getsOf' _ _ _ _ ?_, _,
    reach_one r (give_first hy hn hq hb bq hg hB List.mem_cons_self),
    onlyOf' _ _ _ (noDraw_give ..) _ (give_none hq ha (.inr full))⟩
  rw [give_first hy hn hq ha aq hg hB List.mem_cons_self]; rfl
end Rime.Estimates.Repair.Live.Mv
