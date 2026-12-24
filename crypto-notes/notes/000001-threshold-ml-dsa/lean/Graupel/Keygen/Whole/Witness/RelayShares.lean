import Graupel.Keygen.Whole.Witness.RelayPath
import Graupel.Keygen.Whole.Proof.Deals
/-! # Key generation: the dealt points lie on polynomials -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Polynomial
open Checks (primeQ OnPoly)
open Graupel.Reshare (basis point basis_node)
variable {T N : ℕ} {C : Finset Party} {ρ : Path}

/-! ## Interpolation -/
theorem through_node {i j : Party} (h : j ∈ follows T N i) (c s) : through T N i c s j = s j :=
  basis_node (i := some j) (fun a _ b _ => Dealing.nodes_apart a b) (some_mem_insertNone.2 h) (·.elim c s)
theorem card_follows {i : Party} (pos : 0 < T) (h : i.val < N) : #(follows T N i) < T := by
  have rest {j : Party} (l : j.val < N) : (j.val + N - i) % N = if i.val ≤ j then j.val - i else j.val + N - i := by
    split_ifs
    · rw [show j.val + N - i = j - i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  refine (card_le_card_of_injOn (t := Ico 1 T) (fun j : Party => (j.val + N - i) % N) (fun j m => ?_) fun j m k m' e => ?_).trans_lt
    (by rw [Nat.card_Ico]; omega)
  · obtain ⟨l, ne, lt⟩ := (mem_filter.1 (mem_coe.1 m)).2
    have := Fin.val_ne_of_ne ne
    refine mem_coe.2 (mem_Ico.2 ⟨?_, lt⟩)
    show 1 ≤ (j.val + N - i) % N
    rw [rest l]; split_ifs <;> omega
  · have l := (mem_filter.1 (mem_coe.1 m)).2.1
    have l' := (mem_filter.1 (mem_coe.1 m')).2.1
    have e : (j.val + N - i) % N = (k.val + N - i) % N := e
    rw [rest l, rest l'] at e
    exact Fin.ext (by split_ifs at e <;> omega)
/-- The value a at 0 and the values y at all parties lie on one polynomial of degree below T. -/
def Curve {p : ℕ} (T : ℕ) (a : ZMod p) (y : Party → ZMod p) : Prop :=
  ∃ f : (ZMod p)[X], f.degree < T ∧ f.eval 0 = a ∧ ∀ j : Party, f.eval ((j.val + 1 : ℕ) : ZMod p) = y j
section
variable {p : ℕ} {a a' : ZMod p} {y y' : Party → ZMod p}
theorem Curve.add (h : Curve T a y) (h' : Curve T a' y') : Curve T (a + a') fun j => y j + y' j :=
  let ⟨f, d, e, v⟩ := h; let ⟨f', d', e', v'⟩ := h'
  ⟨f + f', (degree_add_le ..).trans_lt (max_lt d d'), by rw [eval_add, e, e'], fun j => by rw [eval_add, v, v']⟩
theorem curve_const (pos : 0 < T) (a : ZMod p) : Curve T a fun _ => a :=
  ⟨.C a, degree_C_le.trans_lt (by exact_mod_cast pos), eval_C, fun _ => eval_C⟩
theorem curve_sum {ι : Type} (pos : 0 < T) (s : Finset ι) {a : ι → ZMod p} {y : ι → Party → ZMod p}
    (h : ∀ i ∈ s, Curve T (a i) (y i)) : Curve T (∑ i ∈ s, a i) fun j => ∑ i ∈ s, y i j := by
  induction s using Finset.induction_on with
  | empty => exact curve_const pos 0
  | insert i s n ih =>
    simp only [sum_insert n]
    exact (h i (mem_insert_self ..)).add (ih fun k m => h k (mem_insert_of_mem m))
theorem Curve.onPoly (h : Curve T a y) {H : Finset ℕ} {z : ℕ → ZMod p}
    (e : ∀ i ∈ H, ∃ j : Party, i = j.val + 1 ∧ z i = y j) : OnPoly T H a z :=
  h.imp fun _ ⟨d, o, v⟩ => ⟨d, o, fun i m => let ⟨j, u, w⟩ := e i m; u ▸ (v j).trans (u ▸ w.symm)⟩
variable (π : ZQ →+* ZMod p) (L : Point →+ ZMod p) (scale : ∀ a x, L (a • x) = π a * L x)
include scale
theorem curve_through {i : Party} (pos : 0 < T) (h : i.val < N) (c s) : Curve T (L c) fun j => L (through T N i c s j) := by
  let S := insertNone (follows T N i)
  let x : Option Party → ZQ := (·.elim 0 point)
  let f : (ZMod p)[X] := ∑ o ∈ S, (∏ k ∈ S.erase o, (X - .C (π (x k))) * .C (π (Ring.inverse (x o - x k)))) * .C (L (o.elim c s))
  have value (a : ZQ) : f.eval (π a) = L (∑ o ∈ S, basis x S a o • o.elim c s) := by
    simp only [f, basis, eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_X, eval_C, map_sum, scale, map_prod, map_mul, map_sub]
  have low : f.natDegree ≤ #(follows T N i) := natDegree_sum_le_of_forall_le _ _ fun o m => by
    refine (natDegree_mul_C_le ..).trans ((natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun k _ =>
      (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)).trans ?_))
    rw [card_erase_of_mem m, card_insertNone, smul_eq_mul]; omega
  refine ⟨f, degree_le_natDegree.trans_lt (by exact_mod_cast low.trans_lt (card_follows pos h)), ?_, fun j => ?_⟩
  · rw [← map_zero π]
    exact (value 0).trans (congrArg L
      (basis_node (i := none) (fun a _ b _ => Dealing.nodes_apart a b) none_mem_insertNone (·.elim c s)))
  · rw [← map_natCast π]; exact value (point j)
theorem Path.curve (fit : Fit T N C) : Curve T (L (ρ.dealt T N C)) fun j => L (ρ.point T N C j) := by
  have pos : 0 < T := by have := fit.few; omega
  simp only [Path.dealt, Path.point, map_sum]
  exact curve_sum pos _ fun i m => curve_through π L scale pos (mem_honest.1 (mem_uploaders.1 m).1).1 _ _
end

/-! ## Values modulo one prime of Q -/
def reduce (l : Fin 6) : ZQ →+* ZMod (primeQ l) := ZMod.castHom (by revert l; decide +kernel) _
theorem val_eq (l : Fin 6) (a : ZQ) : ((a.val : ℕ) : ZMod (primeQ l)) = reduce l a := by
  rw [ZMod.natCast_val, reduce, ZMod.castHom_apply]
theorem exists_reduce {a : ZQ} (h : a ≠ 0) : ∃ l, reduce l a ≠ 0 := by
  by_contra! all
  refine h ((ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt ?_ (ZMod.val_lt a)))
  refine (show Q = ∏ l, primeQ l by decide +kernel).dvd.trans (prod_dvd_of_isRelPrime
    (fun l _ l' _ ne => Nat.coprime_iff_isRelPrime.1 ?_) fun l _ => (ZMod.natCast_eq_zero_iff ..).1 ((val_eq l a).trans (all l)))
  revert l l'; decide +kernel
/-- One value of a list, and one coefficient of a point, as additive maps. -/
def listing (v : View) (l : Fin 6) (c : Fin 10) : Point →+ ZMod (primeQ l) :=
  .mk' (fun x => v.list x l c) fun x y => by
    simp only [View.list, val_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add, sum_add_distrib]; ring
theorem listing_smul (v l c) (a : ZQ) (x : Point) : listing v l c (a • x) = reduce l a * listing v l c x := by
  show v.list _ l c = _ * v.list x l c
  simp only [View.list, val_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, mul_sum,
    mul_left_comm (reduce l a)]
theorem list_add (v : View) (x y : Point) : v.list (x + y) = v.list x + v.list y :=
  funext fun l => funext fun c => map_add (listing v l c) x y
def reading (l : Fin 6) (k : Fin 15360) : Point →+ ZMod (primeQ l) := .mk' (fun x => reduce l (x.1 k)) fun _ _ => map_add ..
theorem party_eq (j : Party) : Fin.ofNat 128 (j.val + 1 - 1) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

namespace Path
/-- K5 passes if each member's list is that of its true point. -/
theorem k5 (fit : Fit T N C) (joined : ∀ l c, let v := ρ.v30 T N C
      (v.joinedAt (.shares l c) : ZMod (primeQ l)) - ∑ k, v.weights.2.2 l c k * v.opened (.ok k) =
        (ρ.v29 T N C).list (ρ.dealt T N C) l c)
    (lists : ∀ j : Party, j.val < N → (ρ.v30 T N C).lists j = (ρ.v29 T N C).list (ρ.point T N C j)) : (ρ.v30 T N C).K5 T N := by
  intro l c
  rw [joined l c]
  refine (curve (reduce l) (listing _ l c) (listing_smul _ l c) fit).onPoly fun i m => ?_
  obtain ⟨one, le⟩ := mem_Icc.1 m
  have := fit.most
  obtain ⟨j, rfl⟩ : ∃ j : Party, i = j.val + 1 := ⟨⟨i - 1, by omega⟩, by dsimp only; omega⟩
  exact ⟨j, rfl, by rw [party_eq, lists j le]; rfl⟩
variable (fit : Fit T N C) (ok : ∀ k, ((ρ.v31 T N C).opened (.ok k) : ZQ) + (ρ.dealt T N C).1 k = ρ.d.made.ok k)
theorem share_val (i : Party) (l k) : ((coefficients (ρ.share T N C i) k).val : ZMod (primeQ l)) =
    reduce l ((ρ.v31 T N C).opened (.ok k)) + reading l k (ρ.point T N C i) + reduce l ((ρ.e i).1 k) := by
  have back (v) : coefficients (coefficientElement v) = v := by
    rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  rw [share, back, val_eq, map_add, add_assoc]
  exact congrArg _ (map_add ..)
include fit ok
theorem curve_ok (l k) : Curve T (ρ.d.made.ok k : ZMod (primeQ l))
    fun j => reduce l ((ρ.v31 T N C).opened (.ok k)) + reading l k (ρ.point T N C j) := by
  rw [← map_intCast (reduce l), ← ok, map_add]
  exact (curve_const (by have := fit.few; omega) _).add (curve (reduce l) (reading l k) (fun a x => map_mul (reduce l) a (x.1 k)) fit)
theorem true_shares (e : ρ.e = 0) {x : Party → RQ} (hx : ∀ i ∈ honest N C, x i = ρ.share T N C i) :
    TrueShares T ρ.d.made (honest N C) x := fun l k => (curve_ok fit ok l k).onPoly fun i m => by
  obtain ⟨j, hj, rfl⟩ := mem_image.1 m
  exact ⟨j, rfl, by rw [party_eq, hx j hj, share_val, e]; exact (congrArg _ (map_zero _)).trans (add_zero _)⟩
/-- With T or more honest parties, a change of one point makes the shares false. -/
theorem false_shares (many : T ≤ #(honest N C))
    {j : Party} (hj : j ∈ honest N C) {y : Point} (hy : y.1 ≠ 0) (e : ρ.e = fun i => if i = j then y else 0)
    {x : Party → RQ} (hx : ∀ i ∈ honest N C, x i = ρ.share T N C i) : ¬ TrueShares T ρ.d.made (honest N C) x := by
  intro all
  obtain ⟨k, hk⟩ := ne_iff.1 hy
  obtain ⟨l, hl⟩ := exists_reduce hk
  obtain ⟨f, d, o, v⟩ := curve_ok fit ok l k
  obtain ⟨f', d', o', v'⟩ := all l k
  have moved (i) (m : i ∈ honest N C) : f'.eval ((i.val + 1 : ℕ) : ZMod (primeQ l)) =
      f.eval ((i.val + 1 : ℕ) : ZMod (primeQ l)) + reduce l ((ρ.e i).1 k) := by
    rw [v' _ (mem_image_of_mem _ m), v, ← share_val, ← hx i m]
    exact congrArg (fun a => ((coefficients (x a) k).val : ZMod (primeQ l))) (party_eq i)
  let H := ((honest N C).erase j).image (·.val + 1)
  have small (i) (m : i ∈ H) : 0 < i ∧ i < primeQ l := by
    obtain ⟨a, -, rfl⟩ := mem_image.1 m
    have : ∀ l, 128 < primeQ l := by decide +kernel
    have := this l
    omega
  have card : T ≤ #(insert 0 H) := by
    have := card_pos.2 ⟨j, hj⟩
    rw [card_insert_of_notMem fun m => (small 0 m).1.false,
      card_image_of_injective _ fun a b u => Fin.ext (Nat.succ_injective u), card_erase_of_mem hj]
    omega
  have same : f' = f := eq_of_degree_sub_lt_of_eval_index_eq _ (Checks.nodes_inj small)
    ((degree_sub_le ..).trans_lt ((max_lt d' d).trans_le (by exact_mod_cast card))) fun i m => by
      rcases mem_insert.1 m with rfl | m
      · rw [Nat.cast_zero, o, o']
      · obtain ⟨a, u, rfl⟩ := mem_image.1 m
        rw [moved a (mem_of_mem_erase u), e]
        dsimp only
        rw [if_neg (ne_of_mem_erase u)]
        exact (congrArg _ (map_zero _)).trans (add_zero _)
  have := moved j hj
  rw [same, e] at this
  dsimp only at this
  rw [if_pos rfl] at this
  exact hl (left_eq_add.1 this)
end Path
end Graupel.Keygen.Whole.Relay
