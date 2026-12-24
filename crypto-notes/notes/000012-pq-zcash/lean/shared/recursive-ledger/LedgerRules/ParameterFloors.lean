import LedgerRules.CoreGame
import LedgerRules.SafeTry
import LedgerRules.GameMeaning
/-! The settings meet the parameter floors: the declared caps are at the floors or above, so fair reads them as declared. -/
namespace LedgerRules
variable {W : Type} [DecidableEq W] {mde : Mode}
def Floors (c : Core W) : Prop := 64 ≤ c.maxActs ∧ 64 ≤ c.maxMemo ∧ 2100000000000000 ≤ c.maxValue ∧ 2 ^ 24 ≤ life c
theorem Floors.of {c : Core W} (h : Params c = true) : Floors c := by
  simp only [Params, Bool.and_eq_true, decide_eq_true_eq] at h; unfold Floors; omega
theorem fair0_cap {c : Core W} {w : World c} (fl : Floors c) (h : fair0 mde w = true) (q : Req c.Note W) (e : ∃ e ∈ w.ev, e.Of q) :
    q.ins.length + q.outs.length ≤ c.maxActs ∧ q.memo.length ≤ c.maxMemo ∧ q.ext.coin + q.ext.till < 2 ^ 32 ∧
      q.pub.natAbs + q.cap + (q.outs.map (·.2.1)).sum ≤ c.maxValue := by
  have := (fair_read h).1 q e; unfold Capped at this; unfold Floors at fl; omega
theorem fair_cap {c : Core W} {w : World c} (fl : Floors c) (h : fair mde w = true) : (∀ q : Req c.Note W, (∃ e ∈ w.ev, e.Of q) →
    q.ins.length + q.outs.length ≤ c.maxActs ∧ q.memo.length ≤ c.maxMemo ∧ q.ext.coin + q.ext.till < 2 ^ 32 ∧
      q.pub.natAbs + q.cap + (q.outs.map (·.2.1)).sum ≤ c.maxValue) ∧ ∀ n ∈ w.nodes, nextEpoch c n + 1 < c.maxEpoch := by
  refine ⟨fair0_cap fl (fair_fair0 h).1, fun n m => ?_⟩
  have a := (fair_fair0 h).2 n m
  rw [Nat.max_eq_left fl.2.2.2] at a
  exact Nat.add_lt_of_lt_sub (Nat.div_lt_of_lt_mul a)
namespace ChainCircuits
/-- the dials and the slot's capacity reach the floors -/
class Flo (P : Par) (Hs : Hist) : Prop where
  n : 64 ≤ P.maxN
  v : 2100000000000000 ≤ P.MAX.toNat
  life : 2 ^ 24 ≤ P.E * (min (Hs.cap + 1) (2 ^ (P.dH - P.lgE) - 2) - 1)
theorem Flo.floors {P Hs} [f : Flo P Hs] {o : Ops W} {low ar} : Floors (coreAt o P Hs low ar) := ⟨f.n, (by decide : 64 ≤ 32768), f.v, f.life⟩
theorem Flo.of {P Hs} {o : Ops W} {low ar} (h : Params (coreAt o P Hs low ar) = true) : Flo P Hs := have f := Floors.of h; ⟨f.1, f.2.2.1, f.2.2.2⟩
end ChainCircuits
end LedgerRules
