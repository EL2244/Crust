import Refine.Freshet.Proof.Carry.Values
import Freshet.Dealing.Proof.Packed
/-! # The points of an honest dealer lie on polynomials -/
noncomputable section
namespace Refine.Freshet.Whole.Deal
open Common Rust Spec Prepare Prepare.Sharing Classical Function
open Refine.Nilas (label first bodyBytes padBytes drawnVec used)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok lagrange_eval)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open Polynomial Finset

/-- The row v is the sum of the rows L under the weights w. -/
def Sums {ι : Type} [Fintype ι] (w : ι → Fq) (L : ι → Vals) (v : Vals) : Prop :=
  (∀ i, (L i).length = v.length) ∧ ∀ k : ℕ, v[k]! = ∑ i, w i * (L i)[k]!
section
variable {ι : Type} [Fintype ι] {w : ι → Fq}
theorem Sums.ofFn {n : ℕ} {L : ι → Fin n → Fq} {v : Fin n → Fq} (h : ∀ k, v k = ∑ i, w i * L i k) :
    Sums w (fun i => .ofFn (L i)) (.ofFn v) := by
  refine ⟨fun i => by simp, fun k => ?_⟩
  by_cases c : k < n
  · simp only [ofFn_get _ (⟨k, c⟩ : Fin n), h]
  · rw [getElem!_neg _ k (by simpa using c)]
    exact (sum_eq_zero fun i _ => by rw [getElem!_neg _ k (by simpa using c)]; exact mul_zero _).symm
theorem Sums.append {L L' : ι → Vals} {v v' : Vals} (h : Sums w L v) (h' : Sums w L' v') : Sums w (fun i => L i ++ L' i) (v ++ v') := by
  refine ⟨fun i => by simp [h.1, h'.1], fun k => ?_⟩
  simp only [append_get!, h.1]
  split
  · exact h.2 k
  · exact h'.2 _
theorem Sums.take {L : ι → Vals} {v : Vals} (h : Sums w L v) (n : ℕ) : Sums w (fun i => (L i).take n) (v.take n) := by
  refine ⟨fun i => by simp [h.1], fun k => ?_⟩
  by_cases c : k < n
  · simp only [take_get! _ _ _ c, h.2]
  · rw [getElem!_neg _ k (by simp; omega)]
    exact (sum_eq_zero fun i _ => by rw [getElem!_neg _ k (by simp; omega)]; exact mul_zero _).symm
theorem Sums.flatten {n : ℕ} {L : ι → Fin n → Vals} {v : Fin n → Vals} (h : ∀ a, Sums w (L · a) (v a)) :
    Sums w (fun i => (List.ofFn (L i)).flatten) (List.ofFn v).flatten := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun k => (sum_eq_zero fun _ _ => mul_zero _).symm⟩
  | succ n ih => simpa only [List.ofFn_succ, List.flatten_cons] using (h 0).append (ih fun a => h a.succ)
theorem Sums.flat {n m : ℕ} {L : ι → Fin n → Fin m → Fq} {v : Fin n → Fin m → Fq} (h : ∀ a k, v a k = ∑ i, w i * L i a k) :
    Sums w (fun i => flat (L i)) (flat v) := Sums.flatten fun a => .ofFn (h a)
end

/-- Rows on polynomials give the values of these polynomials. -/
theorem blend_eval {base : Vals} (hd : base.Nodup) {n : ℕ} (hn : base.length = n + 1) {rows : List Vals} {P : Fq[X]} (hP : P.natDegree ≤ n)
    {a len k : ℕ} (hk : k < len) (h : ∀ j < n + 1, (rows[j]!)[a + k]! = P.eval base[j]!) (z : Fq) :
    (blend rows (lagrange base z) a len)[k]! = P.eval z := by
  rw [blend_get _ _ _ hk, ← lagrange_eval hd hn hP, lagrange_length, hn]
  exact sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]

variable [Lock] {Y : Setting} (T : Y.Table) (κ : Fin Y.U) (i : Party Y)
/-- The low row of the coefficients of one power. -/
def lowCoef (e : Fin (Y.s.f + 1)) : Vals := let c := coinsOf T κ i
  lowOf ⟨fun a => Fin.cons (α := fun _ => Op) (c.seed a).1 (c.seed a).2 e,
    fun a => if a.val < Y.G.ks then Fin.cons (α := fun _ => Op) (drawOf T κ i a).2 (c.opCoef a) e else 0,
    Fin.cons (α := fun _ => Op) c.master.1 c.master.2 e, fun v k => c.rows v k e, 0, []⟩
    (fun r => Fin.cons (α := fun _ => Fq) (c.maskF r).1 (c.maskF r).2 e, 0)
/-- The high row at a slot or at an extra point. -/
def highGiven (p : Fin Y.s.slots ⊕ Fin Y.s.f) : Vals := let c := coinsOf T κ i
  flat (fun (a : Lot Y) (k : Fin (Y.G.views.Gp * 256)) => p.elim
    (fun u => Views.slotVal (St := Y.G.views) (modq (Y.drawn a (drawOf T κ i a).1).1) k.divNat u k.modNat) fun e => c.extra a e k) ++
    .ofFn fun r => p.elim (c.maskE r).1 (c.maskE r).2
def givenAt (Y : Setting) : Fin Y.s.slots ⊕ Fin Y.s.f → Fq := Sum.elim (Views.slotq (St := Y.G.views)) (Dealing.extraq (G := Y.G))

theorem poly_sum {n : ℕ} (v : Fin n → Fq) (coef : Fin Y.G.f → Fin n → Fq) (l : Party Y) (k : Fin n) : Dealing.poly (G := Y.G) v coef l k =
    ∑ e : Fin (Y.s.f + 1), ((l.val + 1 : ℕ) : Fq) ^ e.val * Fin.cons (α := fun _ => Fin n → Fq) v coef e k := by
  rw [Fin.sum_univ_succ]; simp [Dealing.poly, Finset.sum_apply]; rfl
theorem low_sums (l : Party Y) : Sums (fun e : Fin (Y.s.f + 1) => ((l.val + 1 : ℕ) : Fq) ^ e.val) (lowCoef T κ i)
    (lowOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l)) := by
  refine ((((Sums.flat fun a k => poly_sum ..).append (Sums.take (Sums.flat fun a k => ?_) _)).append (.ofFn fun k => poly_sum ..)).append
    (Sums.flatten fun v => Sums.flat fun c k => ?_)).append (.ofFn fun r => ?_)
  · simp only [heldOf]
    split
    · exact poly_sum ..
    · simp
  · simp only [heldOf, Locks.evalRow, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun e _ => ?_
    rw [Dealing.Setting.x, ← map_pow, mul_comm, ← Algebra.smul_def, map_smul]; rfl
  · rw [Fin.sum_univ_succ]; simp [Dealing.Coins.maskAt, Dealing.poly]; rfl
theorem high_sums (l : Party Y) : Sums (fun p => Dealing.lagGiven Y.G (givenAt Y p) ((l.val + 1 : ℕ) : Fq)) (highGiven T κ i)
    (highOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l)) :=
  (Sums.flat fun a k => by rw [Fintype.sum_sum_type]; rfl).append (.ofFn fun r => by rw [Fintype.sum_sum_type]; rfl)

/-- The polynomial of place k of the low row. -/
def lowPoly (k : ℕ) : Fq[X] := ∑ e : Fin (Y.s.f + 1), C (lowCoef T κ i e)[k]! * X ^ e.val
theorem lowPoly_facts (k : ℕ) : (lowPoly T κ i k).natDegree ≤ Y.s.f ∧ (∀ e : Fin (Y.s.f + 1), (lowPoly T κ i k).coeff e = (lowCoef T κ i e)[k]!) ∧
    (lowPoly T κ i k).eval 0 = (lowCoef T κ i 0)[k]! ∧
    ∀ l : Party Y, (lowPoly T κ i k).eval ((l.val + 1 : ℕ) : Fq) = (lowOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l))[k]! := by
  have co : ∀ e : Fin (Y.s.f + 1), (lowPoly T κ i k).coeff e = (lowCoef T κ i e)[k]! := fun e => by
    simp only [lowPoly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, sum_ite_eq, mem_univ, if_true]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_X_pow_le ..).trans (Nat.lt_succ_iff.1 e.isLt), co,
    by rw [← coeff_zero_eq_eval_zero]; exact co 0, fun l => ?_⟩
  rw [(low_sums T κ i l).2, lowPoly, eval_finsetSum]
  exact sum_congr rfl fun e _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
/-- The polynomial of place k of the high row. -/
def highPoly (k : ℕ) : Fq[X] := ∑ p, C (highGiven T κ i p)[k]! * Lagrange.basis (Dealing.givenPts Y.G) id (givenAt Y p)
theorem highPoly_facts (hG : Y.G.Valid) (k : ℕ) : (highPoly T κ i k).natDegree ≤ Y.s.degree ∧
    (∀ u : Fin Y.s.slots, (highPoly T κ i k).eval (slot u) = (highGiven T κ i (.inl u))[k]!) ∧
    ∀ l : Party Y, (highPoly T κ i k).eval ((l.val + 1 : ℕ) : Fq) = (highOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l))[k]! := by
  have mem : ∀ p, givenAt Y p ∈ Dealing.givenPts Y.G := fun p => by
    cases p
    · exact Dealing.slotq_mem _
    · exact Dealing.extraq_mem _
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le ..).trans ?_, fun u => ?_, fun l => ?_⟩
  · rw [Lagrange.natDegree_basis (Set.injOn_id _) (mem p), Dealing.givenPts_card hG]
    exact le_of_eq (by show Y.s.slots + Y.s.f - 1 = Y.s.f + Y.s.slots - 1; rw [add_comm])
  · rw [highPoly, eval_finsetSum, sum_eq_single (.inl u) (fun p _ ne => ?_) (by simp)]
    · rw [eval_mul, eval_C, show slot u = id (givenAt Y (.inl u)) from rfl, Lagrange.eval_basis_self (Set.injOn_id _) (mem _), mul_one]
    · rw [eval_mul, show slot u = id (givenAt Y (.inl u)) from rfl, Lagrange.eval_basis_of_ne (fun e => ?_) (mem _), mul_zero]
      cases p
      · exact ne (congrArg _ (Dealing.slotq_inj hG e))
      · exact Dealing.slotq_ne_extraq hG _ _ e.symm
  · rw [(high_sums T κ i l).2, highPoly, eval_finsetSum]
    exact sum_congr rfl fun p _ => by rw [eval_mul, eval_C, Dealing.eval_basis_id, mul_comm]; rfl

end Refine.Freshet.Whole.Deal
