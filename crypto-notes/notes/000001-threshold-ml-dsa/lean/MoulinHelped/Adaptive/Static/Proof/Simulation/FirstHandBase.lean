-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstHandBase`.
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstAlg
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeDigest
open MoulinMajority MoulinHelped.Adaptive.Sim
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {a : PrepRun G} {κ : PrepResult G} {l : List Box.KeyState}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

abbrev Three := Fin 3 → Fin 5912 → Twin
def maskAim (x : Vals) : Vals := cat (5912, 2608) x (testMasks (skip (5912, 2608) x))
def handAim (m : Vals) : OutputShares := fun | .keyMask => m | _ => 0
def simMask (u : Three) : Vals := cat (5912, 2608) (nth (u 0)) (nth (u 2))
def simHand (w : World G) (a : PrepRun G) (κ : PrepResult G) (m : Vals) (π : Table G) (j : Party G) : OutputShares :=
  shiftTo a.transcript.task (w.secrets a κ) (handAim m) j + Pi.single .pad (padOn (a.transcript.task.padSet j \ G.corrupt) π j)
theorem ideal_hand (ht : a.transcript.task = .reshare S key ρ) {law} (F : OutputShares → ℝ≥0∞) :
    avg (w.idealOn law a κ) (fun aim => F (a.transcript.task.untagged (a.transcript.task.unguarded aim))) = avg (unif (Fin 5976 → Twin)) fun u =>
      F (handAim (maskAim (if w.Doomed a.transcript then w.secrets a κ .keyMask else cut (5976, 2736) (nth u)))) := by
  have : w.idealOn law a κ = w.handed a κ := by unfold World.idealOn; rw [ht]
  rw [this, World.handed, Up.mean_map, ht]
  refine congrArg _ (funext fun u => congrArg F (funext fun x => ?_))
  cases x <;> simp [Task.untagged, Task.unguarded, handAim, maskAim]
theorem first_hand (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (p) :
    onBox G g (firstCommit { w with committed := p } a κ) l = (unif (Table G × Three)).map fun x =>
      (simHand w a κ (maskAim (if w.Doomed a.transcript then w.secrets a κ .keyMask else simMask x.2)) x.1, l) := by
  obtain ⟨h, hh⟩ := leads_exists hG ok
  unfold Task.IsLeader at hh
  unfold firstCommit
  simp only [hh, onBox_bind, onBox_sample, PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  simp only [ht, comp]
  refine congrArg (fun v => PMF.pure (v, l)) (funext fun j => ?_)
  unfold simHand; rw [ht]
  show _ + _ + Pi.single Output.wideMask (if j = h then 0 else 0) = _
  rw [ite_self, Pi.single_zero, add_zero]
  rfl
def maskA : Vals →+ Vals := (catA (5912, 2608)).comp ((AddMonoidHom.id _).prod
  ((onlyA fun e => (e ∈ [2, 5, 6, 7], e ∈ [2, 5, 6, 7])).comp (skipL (5912, 2608)).toAddMonoidHom))
theorem maskAim_cut (x : Vals) : maskAim (cut (5976, 2736) x) = maskAim x := by
  rw [maskAim, maskAim, show ((5976, 2736) : ℕ × ℕ) = (5912 + 64, 2608 + 128) from rfl, skip_cut (5912, 2608) (64, 128), testMasks_cut,
    ← cat_cut _ (cut _ x), cut_cut, ← cat_cut _ x]
  rfl
theorem maskAim_cat (x y : Vals) : maskAim (cat (5912, 2608) x y) = cat (5912, 2608) x (testMasks y) := by
  rw [maskAim, skip_cat, ← cat_cut, cut_cat, cat_cut]
theorem mean_masks (F : Vals → ℝ≥0∞) : avg (unif (Fin 5976 → Twin)) (fun u => F (maskAim (cut (5976, 2736) (nth u)))) =
    avg (unif Three) fun u => F (maskAim (simMask u)) := by
  simp only [maskAim_cut]
  let f : (Fin 5976 → Twin) →+ Vals := maskA.comp (nthA 5976)
  let f' : Three →+ Vals := maskA.comp ((catA (5912, 2608)).comp (((nthA 5912).comp (Pi.evalAddMonoidHom _ 0)).prod
    ((nthA 5912).comp (Pi.evalAddMonoidHom _ 2))))
  refine mean_range f f' (fun u => ⟨![upTo 5912 (nth u), 0, upTo 5912 (skip (5912, 2608) (nth u))], ?_⟩)
    (fun u => ⟨upTo 5976 (simMask u), ?_⟩) F
  · show maskAim (cat _ (nth (upTo 5912 (nth u))) (nth (upTo 5912 (skip (5912, 2608) (nth u))))) = maskAim (nth u)
    rw [maskAim_cat, ← cat_cut, cut_upTo le_rfl (by decide), cat_cut, ← testMasks_cut, cut_upTo (by decide) (by decide), testMasks_cut]
    rfl
  · show maskAim (nth (upTo 5976 (simMask u))) = maskAim (simMask u)
    rw [← maskAim_cut, cut_upTo le_rfl (by decide), maskAim_cut]
theorem mask_shift (u : Three) {K : Vals} (hK : cut (5912, 2608) K = K) :
    maskAim (simMask (u + ![upTo 5912 K, 0, 0])) - maskAim (simMask u) = K := by
  have e : simMask (u + ![upTo 5912 K, 0, 0]) = simMask u + cat (5912, 2608) (nth (upTo 5912 K)) 0 := by
    rw [simMask, simMask, ← cat_add, add_zero]
    exact congrArg₂ _ ((nthA 5912).map_add ..) (congrArg nth (add_zero _))
  rw [e, show ∀ x y, maskAim (x + y) = maskAim x + maskAim y from maskA.map_add, add_sub_cancel_left, maskAim_cat,
    show testMasks 0 = 0 from (onlyA fun e => (e ∈ [2, 5, 6, 7], e ∈ [2, 5, 6, 7])).map_zero, ← cat_cut,
    cut_upTo le_rfl (by decide), ← skip_cut_self (5912, 2608) K, hK, ← cat_cut, cat_cut_skip]
end MoulinHelped.Adaptive.Up
