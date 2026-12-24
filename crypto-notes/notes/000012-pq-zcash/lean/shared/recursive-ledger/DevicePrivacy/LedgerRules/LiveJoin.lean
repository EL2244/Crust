import DevicePrivacy.LedgerRules.StateSize
import LedgerRules.LiveLaw
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The node with gap files, under either window: join from headers and recent pairs. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {two : Bool} {K : Nat} {vs as} {s : St W (Win W)}
/-- The state is rebuilt from the height, the live anchors (headers), openings of two anchors (three frontiers, five words), and the pairs of the blocks from k on, k no later than the start of the epoch 1 (two = false) or 2 (two = true) epochs before the last block's epoch. -/
theorem join_hGap (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : NumInj o) (hl : two = true → P.lag = 0)
    (h : Spec o P (hGap P two K) vs as s) {D}
    (nc : NC o.H (zero o) D) (d : ancsC o P as ⊆ D) {fr fr' cur : Fr W} {e old sp e' hr' old' sp' k}
    (sf : fr'.map (·.isSome) = bitsOf P.dH (P.x s.n * P.E + P.lag))
    (sh : fr.map (·.isSome) = bitsOf P.dH s.n) (sh' : cur.map (·.isSome) = bitsOf (P.dH - P.lgE) (P.x s.n - two.toNat))
    (q : (as[s.n]?).map (·.word o P) = some (openW o P e (fr.root o DomainTagNumber.nd) (cur.root o DomainTagNumber.hn) old sp))
    (q' : (as[P.x s.n * P.E + P.lag]?).map (·.word o P) = some (openW o P e' (fr'.root o DomainTagNumber.nd) hr' old' sp'))
    (d1 : openWC o e (fr.root o DomainTagNumber.nd) (cur.root o DomainTagNumber.hn) old sp ⊆ D) (d2 : openWC o e' (fr'.root o DomainTagNumber.nd) hr' old' sp' ⊆ D)
    (d3 : frCalls o DomainTagNumber.nd none fr ⊆ D) (d4 : frCalls o DomainTagNumber.nd none s.fr ⊆ D) (d5 : frCalls o DomainTagNumber.hn none cur ⊆ D)
    (d6 : frCalls o DomainTagNumber.hn none s.hs.cur ⊆ D) (d7 : frCalls o DomainTagNumber.nd none fr' ⊆ D)
    (d8 : frCalls o DomainTagNumber.nd none (frOf o DomainTagNumber.nd P.dH ((vs.take (P.x s.n * P.E + P.lag)).map (·.root))) ⊆ D) (z : P.x s.n ≠ 0)
    (hk : k ≤ ((s.n - 1) / P.E - (1 + two.toNat)) * P.E) :
    rebuild o P s.n s.ancs fr old (PrunedWindows.rebuild o P two s.n k cur (vs.drop k)) (fr'.filterMap id ++ [hr', old']) = s := by
  obtain ⟨a, b⟩ := h.join hP (hGap_sound o two hP K ho hn hl) nc d sh sf q q' d1 d2 d3 d4 d7 d8 z
  have st := congrArg Win.cur (PrunedWindows.run_inv o two hP h.run).st
  have : cur = s.hs.cur := by
    have b : cur.root o DomainTagNumber.hn = s.hs.cur.root o DomainTagNumber.hn := b
    rw [st] at d6 b ⊢
    exact fr_bind nc d5 d6 (by simpa [PrunedWindows.roots, h.n] using sh') b
  rw [h.n] at hk
  rw [this, h.n, ← PrunedWindows.win_rebuild o two hP h.run hk, ← h.n]; exact a
end DevicePrivacy.LedgerRules.ChainCircuits
