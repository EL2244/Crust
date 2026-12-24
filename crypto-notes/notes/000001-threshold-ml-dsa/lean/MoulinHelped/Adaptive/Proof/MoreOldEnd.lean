import MoulinHelped.Adaptive.Proof.MoreFalls
import MoulinHelped.Adaptive.Proof.MoreEnd
import MoulinHelped.Adaptive.Proof.MoreRounds
/-! # Falls inside P, and the right draws -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem fall_left (fit : G.Fit) (h : Inv g P j Sx ω z n l) (hi : i ∈ P) (may : z.May i) : Inv g P j Sx ω (z.without i) n l :=
  fall_inv fit h hi may
theorem fall_right (goal : Goal g P j Sx ω ω' tot zf nf lf) (h : Inv g P j Sx ω z n l) (hi : i ∈ P) (ahead : Toward g P Sx zf nf z n l)
    (near : Near P j ω' tot z n z' n') (pads : (z'.history i).pads = (z.history i).pads) :
    z'.history i = z.history i ∧ Near P j ω' tot (z.without i) n (z'.without i) n' :=
  fall_twin goal h hi ahead near pads
/-- The totals of the records. -/
def totals' (n : Notes G) (no : ℕ) : OutputShares := (n.moved[no]?.map (·.total)).getD 0
/-- The right draws for streams, dithers and wide masks, where X gives the moves of rounds of four on the right side. -/
theorem old_finish (patches : Patch.Patches) (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (last : zf.fallen = P) (inv : Inv g P j Sx ω zf nf lf)
    (X : ℕ → OutputShares) (hX : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, Hidden (mat g I.1.1) (loose Sx I.1.1 no) (X no) ∧ Within I.1.1 (Told zf.w no) (X no)) :
    ∃ ω', ∃ tot : Tot G, (∀ no, tot no = totals' nf no + X no) ∧ Pact g P j Sx ω ω' tot zf nf ∧ (∀ k, nf.coins.length ≤ k → ω' k = ω k) ∧
      (∀ k, coinLaw G (ω' k) = coinLaw G (ω k)) ∧ (∀ k, (ω' k).round = (ω k).round) ∧
      ∀ z' n', Near P j ω' tot zf nf z' n' → n'.extra = X →
        patch P j (z', n') = ({ zf with links := z'.links }, { n' with coins := nf.coins }) := by
  obtain ⟨tot, e, made⟩ := exists_made (P := P) (j := j) (ω := ω) (z := zf) (n := nf) fun no => totals' nf no + X no
  obtain ⟨ω', h⟩ := finish patches fit out bears last inv made (fun no y hy => by
    rw [congrFun e no, totals', show nf.moved[no]? = some y from hy]; rfl) hX
  exact ⟨ω', tot, congrFun e, h⟩
end MoulinHelped.Adaptive.More
