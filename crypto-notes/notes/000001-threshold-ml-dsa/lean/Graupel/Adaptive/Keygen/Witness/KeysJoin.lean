import Graupel.Adaptive.Keygen.Witness.KeysBase
import Graupel.Keygen.Whole.Proof.Laws.Chains
import Graupel.Keygen.Whole.Proof.Made
import Graupel.Keygen.Whole.Proof.Trials
import Graupel.Keygen.Whole.Witness.RelayRates
import Graupel.Proof.RealRing
/-! # Key generation under adaptive corruption: T points give the opening key, and the table then gives s1 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Polynomial
open Graupel.Keygen.Whole (Draw Point Group follows through)
open Graupel.Keygen.Whole.Relay (Path uploaders)
open Graupel.Reshare (basis point unit_points basis_node)
open Graupel.Adaptive.Control (readKey)
attribute [local irreducible] rowsUnderSk rowsUnderOk RingSk.element RingOk.element
variable {T N : ℕ} {ρ : Path} {S : Finset Party}

theorem lagrange_eval (p : ZQ[X]) (low : p.natDegree < #S) : ∑ j ∈ S, lagrange S j * p.eval (point j) = p.eval 0 :=
  Proof.Offsets.interpolate point S (fun _ _ _ _ => unit_points) p low 0
theorem degree_le {K ι : Type} [CommRing K] (U : Finset ι) (x y : ι → K) : (∏ k ∈ U, (X - .C (x k)) * .C (y k) : K[X]).natDegree ≤ #U := by
  refine (natDegree_prod_le ..).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun k _ => (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)
/-- T or more points of a dealing give the dealt value. -/
theorem lagrange_through (one : 1 ≤ T) (many : T ≤ #S) {i : Party} (h : i.val < N) (c : Point) (s : Party → Point) :
    ∑ j ∈ S, lagrange S j • through T N i c s j = c := by
  let S' := insertNone (follows T N i)
  let x : Option Party → ZQ := (·.elim 0 point)
  let B (o : Option Party) : ZQ[X] := ∏ k ∈ S'.erase o, (X - .C (x k)) * .C (Ring.inverse (x o - x k))
  have value (o a) : (B o).eval a = basis x S' a o := by simp only [B, basis, eval_prod, eval_mul, eval_sub, eval_X, eval_C]
  have low (o) (m : o ∈ S') : (B o).natDegree < #S := by
    refine (degree_le (S'.erase o) x fun k => Ring.inverse (x o - x k)).trans_lt ?_
    have := Keygen.Whole.Relay.card_follows (T := T) one h
    rw [card_erase_of_mem m, card_insertNone]; omega
  have e (j) : through T N i c s j = ∑ o ∈ S', (B o).eval (point j) • o.elim c s := by simp only [value]; rfl
  simp only [e, smul_sum, smul_smul]
  rw [sum_comm]
  refine (sum_congr rfl fun o m => ?_).trans
    (basis_node (i := none) (fun a _ b _ => Keygen.Whole.Dealing.nodes_apart a b) none_mem_insertNone (·.elim c s))
  rw [← sum_smul, lagrange_eval _ (low o m), value]; rfl
theorem joined_ok (one : 1 ≤ T) (room : T ≤ N) (h : ρ.Sizes T N ∅) (e : ρ.e = 0) (many : T ≤ #S) :
    ∑ j ∈ S, lagrange S j • ρ.share T N ∅ j = ringElement ρ.d.made.ok := by
  have unit : ∑ j ∈ S, lagrange S j = 1 := by
    simpa only [eval_one, mul_one] using lagrange_eval (S := S) 1 (by rw [natDegree_one]; omega)
  have points : ∑ j ∈ S, lagrange S j • ρ.point T N ∅ j = ρ.dealt T N ∅ := by
    simp only [point_eq room, smul_sum]
    rw [sum_comm, Path.dealt, uploaders_none room]
    exact sum_congr rfl fun i m => lagrange_through one many ((mem_filter.1 m).2.trans_le room) ..
  let o : Vec 60 ZQ := fun k => (ρ.v31 T N ∅).opened (.ok k)
  have share (j) : ρ.share T N ∅ j = coefficientElement (o + (ρ.point T N ∅ j).1) := by
    rw [Path.share, e, Pi.zero_apply, add_zero]; rfl
  simp only [share, ← map_smul]
  rw [← map_sum, ← ofCoefficients_cast, ← coefficientElement_eq]
  refine congrArg _ ?_
  simp only [smul_add, sum_add_distrib]
  rw [← sum_smul, unit, one_smul, show ∑ j ∈ S, lagrange S j • (ρ.point T N ∅ j).1 = (ρ.dealt T N ∅).1 by
    rw [← points, Prod.fst_sum]; rfl]
  exact funext (Path.opened_ok h)
/-- The errors of all uploaders on the row of s1 stay small. -/
theorem error_small (hf : ∀ i, ρ.f i ∈ Draw.law.support) (k) :
    |(ρ.joint T N ∅).e .small 0 k| ≤ 7680 := by
  have one (i) : |(ρ.f i).e .small 0 k| ≤ 60 := by
    have := (Keygen.Whole.Samplers.mem_law (hf i)).2 .small 0 k
    rw [Keygen.Whole.errorDraw, if_neg (show ¬ Group.small.Seed from (by decide : ¬ (51 ≤ 0)))] at this
    exact Proof.Round.draw_size this
  show |(∑ i ∈ uploaders T N ∅, (ρ.f i).e) .small 0 k| ≤ _
  simp only [Finset.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 60 fun i _ => one i).trans ?_)
  have := card_le_univ (uploaders T N ∅)
  rw [Fintype.card_fin] at this
  rw [nsmul_eq_mul]; omega
theorem key_small {κ : Keygen.Whole.Made} (h : κ ∈ Keygen.Whole.Made.law.support) (i) : |κ.s.1 i| ≤ 4 := by
  iterate 3 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact (Proof.Sign.mem_stockKey.1 m).1 i
theorem joined_key (one : 1 ≤ T) (room : T ≤ N) (h : ρ.Sizes T N ∅) (e : ρ.e = 0)
    (hd : ρ.d ∈ Keygen.Whole.Drawn.law.support) (hf : ∀ i, ρ.f i ∈ Draw.law.support) (many : T ≤ #S) :
    readKey (ρ.v25 T N ∅).table (∑ j ∈ S, lagrange S j • ρ.share T N ∅ j) = modq ρ.d.made.s.1 := by
  rw [joined_ok one room h e many]
  let v := (ρ.joint T N ∅).e .small 0
  have sum : (ρ.v25 T N ∅).table.bodiesOk.2.1 + (ρ.v25 T N ∅).table.halvesOk.2.1 * ringElement ρ.d.made.ok =
      ringElement (v + (roundedQuotient q : ℤ) • padded ρ.d.made.s.1) := by
    rw [Path.table_eq h, Keygen.Whole.rowsOf, Keygen.Whole.Made.phi_made, Proof.Bind.red_add, Proof.Bind.red_smul, Int.cast_natCast]
    show ringElement (padded ρ.d.made.s.1) * roundedQuotient q + 0 + 0 * ringElement ρ.d.made.ok -
      ρ.P.table.halvesOk.2.1 * ringElement ρ.d.made.ok + ringElement v + ρ.P.table.halvesOk.2.1 * ringElement ρ.d.made.ok = _
    ring
  funext i
  have s := abs_le.1 (key_small (Keygen.Whole.Trials.made_mem hd) i)
  have u := abs_le.1 (error_small (T := T) (N := N) hf (i.castLE (by decide)))
  have D : 90000 < (roundedQuotient q : ℤ) ∧ 10 * (roundedQuotient q : ℤ) < Q := by decide +kernel
  simp only [readKey, sum, Proof.Actual.coef_red, Pi.add_apply, Pi.smul_apply, smul_eq_mul, padded, Fin.val_castLE, i.2, dif_pos, Fin.eta]
  generalize (roundedQuotient q : ℤ) = d at D
  change -7680 ≤ v _ ∧ v _ ≤ 7680 at u
  rw [(ZMod.valMinAbs_spec _ (v (i.castLE (by decide)) + d * ρ.d.made.s.1 i)).2 ⟨rfl, by constructor <;> nlinarith⟩,
    show 2 * (v (i.castLE (by decide)) + d * ρ.d.made.s.1 i) + d = 2 * v (i.castLE (by decide)) + d + 2 * d * ρ.d.made.s.1 i by ring,
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]; rfl
end Graupel.Adaptive.Keygen.Control
