import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Proof.Finds
import Common.Tools.Ring
/-! # Packed shares of sums of lots -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys (range_map_get)
open Refine.RangeKeys.Bridge (ofFn_get)
variable {R : Run} {s : Setting}

/-- The values φ at the parties lie on polynomials of degree e that hold z at the slots. -/
def Packs (s : Setting) (z : Vec 5 ℤ) (φ : ℕ → Vec s.groups Fq) : Prop := ∃ r : ℕ → Fq[X], (∀ k, (r k).natDegree ≤ s.degree) ∧
  (∀ i : Fin (5 * 256), (r (256 * (i.divNat / s.slots) + i.modNat)).eval (slot (i.divNat % s.slots)) = modq z i) ∧
  ∀ (l : ℕ) (k : Fin (s.groups * 256)), φ l k = (r k).eval (l : Fq)
theorem Packs.zero : Packs s 0 fun _ => 0 := ⟨fun _ => 0, fun _ => by simp, fun _ => by simp [modq], fun _ _ => by simp⟩
theorem Packs.add {z z' φ φ'} (a : Packs s z φ) (b : Packs s z' φ') : Packs s (z + z') fun l => φ l + φ' l :=
  let ⟨r, a1, a2, a3⟩ := a; let ⟨r', b1, b2, b3⟩ := b
  ⟨fun k => r k + r' k, fun k => (natDegree_add_le ..).trans (max_le (a1 k) (b1 k)),
    fun i => by simp only [eval_add, a2, b2, modq, Pi.add_apply, Int.cast_add], fun l k => by simp only [eval_add, Pi.add_apply, a3, b3]⟩
theorem Packs.sum {ι : Type} (L : List ι) {z : ι → Vec 5 ℤ} {φ : ι → ℕ → Vec s.groups Fq} (h : ∀ a ∈ L, Packs s (z a) (φ a)) :
    Packs s (L.map z).sum fun l => (L.map (φ · l)).sum := by
  induction L with
  | nil => exact .zero
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem Packs.scale {z φ} (a : Packs s z φ) (c : Fin 256 → ℤ) : Packs s (scale c z) fun l => scale c (φ l) := by
  obtain ⟨r, a1, a2, a3⟩ := a
  let w (k e : Fin 256) : Fq := if e ≤ k then (c (k - e) : Fq) else -(c (k - e) : Fq)
  refine ⟨fun n => ∑ e : Fin 256, C (w ⟨n % 256, Nat.mod_lt _ (by norm_num)⟩ e) * r (256 * (n / 256) + e),
    fun n => natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_le ..).trans (a1 _), fun i => ?_, fun l k => ?_⟩
  · have m := i.modNat.isLt
    rw [modq_scale, Common.scale, ringMul, eval_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have d : (finProdFinEquiv (i.divNat, e)).divNat = i.divNat := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i.divNat, e))
    have u : (finProdFinEquiv (i.divNat, e)).modNat = e := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i.divNat, e))
    rw [eval_mul, eval_C, ← a2, d, u, show (256 * (i.divNat / s.slots) + i.modNat) / 256 = i.divNat / s.slots by omega,
      show (⟨(256 * (i.divNat / s.slots) + i.modNat) % 256, _⟩ : Fin 256) = i.modNat from Fin.ext (by dsimp only; omega)]
  · beta_reduce
    rw [Common.scale, ringMul, eval_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [eval_mul, eval_C, a3, show (finProdFinEquiv (k.divNat, e)).val = 256 * (k.val / 256) + e from Nat.add_comm ..]
    rfl
theorem Packs.rot {z φ} (a : Packs s z φ) (g : ZMod 512) : Packs s (rot g z) fun l => rot g (φ l) := a.scale _
theorem fst_sum {ι : Type} (L : List ι) (x : ι → Pair) : (L.map x).sum.1 = (L.map fun i => (x i).1).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Prod.fst_add, ih]
/-- The points of a lot. -/
theorem packs_lot (h : R.Fair) (V : R.Values) (i : ℕ) {a : ℕ} (ha : a < R.sh.lots R.g) :
    Packs R.g.s (R.lot i a).x.1 fun l => vecAt (R.high i l) (R.g.s.width * a) R.g.s.groups := by
  choose P p1 p2 p3 using V.high i a ha
  obtain ⟨-, -, -, -, -, s1, -, -, -, -, -, -, s2, -⟩ := h.ok.sizes
  refine ⟨fun k => if c : k < R.g.s.width then P k c else 0, fun k => ?_, fun j => ?_, fun l k => ?_⟩ <;> beta_reduce
  · split
    exacts [p1 .., by simp]
  · have m := j.modNat.isLt
    have d := j.divNat.isLt
    have lt : j.divNat.val / R.g.s.slots < R.g.s.groups := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]; omega
    have c : 256 * (j.divNat / R.g.s.slots) + j.modNat < R.g.s.width := by rw [Setting.width]; omega
    rw [dif_pos c, p3 _ _ _ (Nat.mod_lt _ (by omega)), Lot.atSlot, range_map_get _ c, ← ofFn_get (modq _),
      show (256 * (j.divNat / R.g.s.slots) + j.modNat) / 256 = j.divNat / R.g.s.slots by omega, Nat.div_add_mod',
      show (256 * (j.divNat / R.g.s.slots) + j.modNat) % 256 = j.modNat by omega]
    exact congrArg (fun n : ℕ => (List.ofFn _)[n]!) (Nat.div_add_mod ..)
  · rw [dif_pos (show k.val < R.g.s.width from k.isLt.trans_eq (Nat.mul_comm ..)), ← p2]; rfl

/-- The share of l in nonce v. -/
def Run.nonceShare (R : Run) (v l : ℕ) : Vec R.g.s.groups Fq := ((List.range (R.g.s.f + 1)).map fun j => rot (spin R.O R.planDigest v j)
  (vecAt (R.high (R.spot v j).1 l) (R.g.s.width * (R.spot v j).2) R.g.s.groups)).sum
theorem packs_response (h : R.Fair) (V : R.Values) (L : R.Lays) {v κ : ℕ} (hv : v < R.supply) (hκ : κ < R.sh.keys) (c : Fin 256 → ℤ) :
    Packs R.g.s (((R.nonce v).map fun y => rot y.1 y.2.1).sum + scale c (R.key κ).1)
      fun l => R.nonceShare v l + scale c (R.keyShare κ l) := by
  have a := Packs.sum (List.range (R.g.s.f + 1)) fun j hj =>
    (packs_lot h V (R.spot v j).1 (L.spot v hv j (Nat.le_of_lt_succ (List.mem_range.1 hj))).2.2).rot (spin R.O R.planDigest v j)
  have b := Packs.sum R.makers fun i _ => packs_lot h V i ((L.keyLot i κ hκ).trans_le (by unfold Shape.lots; omega))
  rw [Run.nonce, List.map_map, Run.key, fst_sum]
  exact a.add (b.scale c)

end Refine.Freshet.Prepare.Honest
