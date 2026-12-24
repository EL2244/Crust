import Graupel.Adaptive.Keygen.Witness.Spec
import Graupel.Keygen.Whole.Witness.RelayRun
/-! # Key generation under adaptive corruption: fixed answers, and the points of an honest run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common
open Graupel.Keygen.Whole (Stream Point TrueShares follows through pairOf)
open Graupel.Keygen.Whole.Relay (Path uploaders mem_uploaders mem_honest through_node)

/-- The answers that the code on views reads. -/
def still (g : (z : Ask) → z.Ans) : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z
  | .inl z => g (.inl (.inl z)) | .inr z => g (.inr z)
variable {T N : ℕ} {ρ : Path}
theorem fit_none (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) : Keygen.Whole.Relay.Fit T N ∅ :=
  ⟨room, most, one, fun _ h => absurd h (notMem_empty _)⟩
theorem honest_none : Keygen.Whole.honest N ∅ = ({i | i.val < N} : Finset Party) :=
  Finset.ext fun i => by simp only [mem_honest, notMem_empty, not_false_iff, and_true, mem_filter, mem_univ, true_and]
theorem uploaders_none (room : T ≤ N) : uploaders T N ∅ = ({i | i.val < T} : Finset Party) := Finset.ext fun i => by
  simp only [mem_uploaders, mem_honest, notMem_empty, not_false_iff, and_true, mem_filter, mem_univ, true_and]
  omega
theorem point_eq (room : T ≤ N) (j : Party) : ρ.point T N ∅ j = ∑ i with i.val < T, through T N i (ρ.f i).dealt (ρ.x i) j := by
  rw [Path.point, uploaders_none room]
  refine sum_congr rfl fun i _ => congrArg (through T N i _ · j) (funext fun k => ?_)
  exact if_neg (notMem_empty k)
theorem through_congr {i : Party} (c : Point) {s s' : Party → Point} (h : ∀ j ∈ follows T N i, s j = s' j) :
    through T N i c s = through T N i c s' := by
  funext x
  refine sum_congr rfl fun o m => congrArg _ ?_
  rcases o with _ | j
  exacts [rfl, h j (some_mem_insertNone.1 m)]
theorem through_again (i : Party) (c : Point) (s : Party → Point) : through T N i c (through T N i c s) = through T N i c s :=
  through_congr c fun _ h => through_node h c s
theorem unmasked_key (room : T ≤ N) (h : ρ.Sizes T N ∅) :
    (pairOf ((ρ.v24 T N ∅).opened + ∑ j with j.val < T, (ρ.f j).mask)).1 = ρ.d.made.s.1 := by
  funext i
  show ((ρ.v24 T N ∅).opened + ∑ j with j.val < T, (ρ.f j).mask) (.s1 i) = ρ.d.made.value (.s1 i)
  rw [Path.opened_eq h, Pi.add_apply, Path.seen_opened, uploaders_none room, Finset.sum_apply, sub_add_cancel]
theorem all_shares (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (h : ρ.Sizes T N ∅) (e : ρ.e = 0) {x : Party → RQ}
    (hx : ∀ i : Party, i.val < N → x i = ρ.share T N ∅ i) : TrueShares T ρ.d.made {i | i.val < N} x :=
  honest_none (N := N) ▸ Path.true_shares (fit_none one room most) (Path.opened_ok h) e fun i m => hx i (mem_honest.1 m).1
end Graupel.Adaptive.Keygen.Control
