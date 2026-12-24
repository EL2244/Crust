import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Whole.Pairwise.Prf
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Ends
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Layer Nothing onBelow)

theorem any_le {Z ι : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : ι → Prog (Empty ⊕ Z) (Two Nothing V) Bool) (l : List ι) (T) :
    lazy ν (raise (l.anyM f)) T true ≤ (l.map fun i => lazy ν (raise (f i)) T true).sum := by
  induction l generalizing T with
  | nil => exact (PMF.pure_apply_of_ne false true nofun).le
  | cons i l ih =>
    have e : raise ((i :: l).anyM f) = raise (f i) >>= fun b => raise (match b with | true => pure true | false => l.anyM f) :=
      raise_bind _ _
    rw [e, lazy_bind, List.map_cons, List.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl (ih T))
    rw [← extraT (raise (f i)) (raise (l.anyM f)) T, lazy_eq_map (raise (f i)), PMF.map,
      PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    obtain ⟨_ | _, T'⟩ := r
    exacts [mul_le_mul_right le_add_self _, mul_le_mul_right le_self_add _]
theorem sum_filter {ι : Type} (l : List ι) (c : ι → Prop) [DecidablePred c] (f : ι → ℝ≥0∞) :
    ((l.filter (c ·)).map f).sum = (l.map fun i => if c i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : c i <;> simp [h, ih]

end MoulinUnaided.Whole.DigestLayer.Lines.Ends
