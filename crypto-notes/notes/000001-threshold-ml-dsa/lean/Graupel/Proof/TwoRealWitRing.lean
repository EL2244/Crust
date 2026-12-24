import Graupel.Proof.GPlanWitRun
import Graupel.Proof.RealWitRing
import Graupel.Proof.TwoRealWitSpec
import Graupel.Proof.TwoRowsWit
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.UpElseExact
import Graupel.Statement.Reductions.Imitate
open Common
noncomputable section
namespace Graupel.Proof.Two.Actual.Wit
open Classical Finset Function Real Mldsa.LawG.VG Graupel.Proof.Actual Graupel.Proof.Actual.Wit
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance point_le)
open Graupel.Proof.Up (modulus)
open Graupel (RQ)
open Graupel.Proof.Bind (Slot ones)
open Graupel.Proof.Plan.Wit (mem_each)
set_option maxRecDepth 100000

theorem gives (r : ℝ) (y : RQ) {cap B : ℝ} (c : 1 / 2 ^ 161 ≤ cap) (b : 1 / 2 ^ 159 ≤ B) :
    HoldsConstant ((clear r).1 + (clear r).2 * y) r cap B := by
  refine ⟨Up.Sums.Wit.near r, 1, ones, by rw [Rows.Wit.red_ones]; exact (congrArg _ (zero_mul _)).trans (add_zero _),
    Up.Sums.Wit.within_near (r' := fun _ => r) (fun _ => rfl) (fun _ => ⟨0, by simp⟩) (by decide) c, ?_⟩
  rw [finsum_eq_sum_of_fintype, Bind.elt_ones]
  simp only [map_one, norm_one, one_pow, sum_const, card_univ, Bind.card_embeddings]
  refine le_trans (by norm_num) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul b Up.Sums.Wit.q6_big (by positivity) (le_trans (by positivity) b)) 2)

theorem small_mem (a : Coefficients) (b : Fin 3 → Coefficients) (c : Fin 20 → Coefficients) :
    ∃ e, (e, ringElement a, fun r => ringElement (b r), fun r => LockRing.element (c r)) ∈ rowsOk.noise.support := by
  have law (v : Coefficients) : v ∈ (coefficientsOf (gauss 4.53)).support := mem_each fun _ => gauss_mem (by norm_num) _
  obtain ⟨e, he⟩ := (rowErrors rowsUnderOk).support_nonempty
  exact ⟨e, (PMF.mem_support_bind_iff ..).2 ⟨e, he, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨a, law a,
    (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun r => (PMF.mem_support_map_iff ..).2 ⟨b r, law _, rfl⟩,
      (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun r => (PMF.mem_support_map_iff ..).2 ⟨c r, law _, rfl⟩,
        (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
theorem trit_mem {x : ℤ} (h : x = 0 ∨ x = 1) : x ∈ ternary.support := by
  rcases h with rfl | rfl
  exacts [(PMF.mem_support_map_iff ..).2 ⟨(false, false), PMF.mem_support_uniformOfFintype _, rfl⟩,
    (PMF.mem_support_map_iff ..).2 ⟨(true, false), PMF.mem_support_uniformOfFintype _, rfl⟩]
theorem lane_mem {D : LockSecret} (h : ∀ i, D i = 0 ∨ D i = 1 ∧ i.val % 256 < 240) : D ∈ lockSecret.support := mem_each fun i => by
  split_ifs with low
  exacts [trit_mem ((h i).imp_right And.left), (PMF.mem_support_pure_iff ..).2 ((h i).resolve_right fun e => low e.2)]
end Graupel.Proof.Two.Actual.Wit
