import Graupel.Proof.UpFitSum
import Graupel.Statement.Resharing.Steps
open Graupel.Proof
/-! # Graupel across resharing: the dealt points lie on polynomials, and honest lists pass the tests -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function
variable {M M' ι : Type} [AddCommGroup M] [Module ZQ M] [AddCommGroup M'] [Module ZQ M'] {T N : ℕ}

/-! ## Interpolation -/
theorem unit_point (i : Party) : IsUnit (point i) := Offsets.unit_small _ (by omega) (by omega)
theorem unit_points {i j : Party} (h : i ≠ j) : IsUnit (point i - point j) := by
  have key (a b : Party) (h : a.val < b.val) : IsUnit (point b - point a) := by
    rw [point, point, ← Nat.cast_sub (by omega)]; exact Offsets.unit_small _ (by omega) (by omega)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h | h
  · exact neg_sub (point j) _ ▸ (key i j h).neg
  · exact key j i h
/-- Interpolation through T or more points gives f back, as for a polynomial of degree below T. -/
def Low (T : ℕ) (f : ZQ → M) : Prop := ∀ S : Finset Party, T ≤ #S → ∀ a, ∑ j ∈ S, basis point S a j • f (point j) = f a
theorem low_poly (p : Polynomial ZQ) (h : p.natDegree < T) (v : M) : Low T fun a => p.eval a • v := fun S room a => by
  simp only [smul_smul, ← sum_smul]
  exact congrArg (· • v) (Offsets.interpolate point S (fun _ _ _ _ => unit_points) p (h.trans_le room) a)
theorem low_const (h : 0 < T) (v : M) : Low T fun _ => v := by simpa using low_poly 1 (by simpa using h) v
theorem Low.add {f g : ZQ → M} (h : Low T f) (h' : Low T g) : Low T fun a => f a + g a := fun S room a => by
  simp only [smul_add, sum_add_distrib, h S room a, h' S room a]
theorem low_sum {s : Finset ι} {f : ι → ZQ → M} (h : ∀ i ∈ s, Low T (f i)) : Low T fun a => ∑ i ∈ s, f i a := fun S room a => by
  simp only [smul_sum]
  exact sum_comm.trans (sum_congr rfl fun i m => h i m S room a)
theorem Low.map {f : ZQ → M} (h : Low T f) (φ : M →ₗ[ZQ] M') : Low T fun a => φ (f a) := fun S room a => by
  simp only [← map_smul, ← map_sum, h S room a]
theorem low_dealt (h : 0 < T) (x : M) (c : Fin (T - 1) → M) : Low T fun a => x + ∑ k, a ^ (k.val + 1) • c k :=
  (low_const h x).add (low_sum fun k _ => by
    simpa using low_poly (Polynomial.X ^ (k.val + 1)) (Polynomial.natDegree_X_pow_le _ |>.trans_lt (by omega)) (c k))
theorem low_basis [DecidableEq ι] (x : ι → ZQ) {P : Finset ι} {o : ι} (m : o ∈ P) (h : #P ≤ T) (v : M) :
    Low T fun a => basis x P a o • v := by
  have := low_poly (T := T) (∏ k ∈ P.erase o, (Polynomial.X - Polynomial.C (x k)) * Polynomial.C (Ring.inverse (x o - x k))) (by
    refine (Polynomial.natDegree_prod_le ..).trans_lt ((sum_le_card_nsmul _ _ 1 fun k _ =>
      (Polynomial.natDegree_mul_C_le ..).trans (Polynomial.natDegree_X_sub_C_le _)).trans_lt ?_)
    have := card_pos.2 ⟨o, m⟩
    rw [card_erase_of_mem m, smul_eq_mul]; omega) v
  simpa only [basis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using this
theorem basis_node [DecidableEq ι] {x : ι → ZQ} {P : Finset ι} (h : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → IsUnit (x i - x j)) {i : ι}
    (m : i ∈ P) (v : ι → M) : ∑ o ∈ P, basis x P (x i) o • v o = v i := by
  rw [sum_eq_single_of_mem i m fun o _ ne => ?_, basis, prod_eq_one fun k hk => ?_, one_smul]
  · exact Ring.mul_inverse_cancel _ (h i m k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm)
  · rw [basis, prod_eq_zero (mem_erase.2 ⟨ne.symm, m⟩) (by rw [sub_self, zero_mul]), zero_smul]

/-! ## A dealer's polynomial -/
def curve (T : ℕ) (c : Point) (s : Party → Point) (a : ZQ) : Point :=
  ∑ o ∈ insertNone (low T), basis (·.elim 0 point) (insertNone (low T)) a o • o.elim c s
theorem nodes_apart : ∀ i ∈ insertNone (low T), ∀ j ∈ insertNone (low T), i ≠ j →
    IsUnit (Option.elim i 0 point - Option.elim j 0 point) := by
  rintro (_ | i) - (_ | j) - ne
  · exact (ne rfl).elim
  · simpa using unit_point j
  · simpa using unit_point i
  · exact unit_points fun e => ne (congrArg some e)
theorem curve_zero (c s) : curve T c s 0 = c := basis_node (i := none) nodes_apart (by simp) (·.elim c s)
theorem curve_low (c s) {i} (h : i ∈ low T) : curve T c s (point i) = s i :=
  basis_node (i := some i) nodes_apart (by simpa using h) (·.elim c s)
theorem low_curve (h : 0 < T) (c s) : Low T (curve T c s) := low_sum fun o m => low_basis _ m (by
  have e : low T = ({i | i.val < T - 1} : Finset Party) := by ext i; simp only [low, mem_filter, mem_univ, true_and]; omega
  rw [card_insertNone, e, Fin.card_filter_val_lt]; omega) _

/-! ## The lists -/
/-- The part of a list that is linear in the point. -/
def slope (table : Table) (w : Weights) : Point →ₗ[ZQ] Values where
  toFun p l := p.2 l + ∑ z : Fin 3, ∑ k : Fin (60 * 256),
    w l ⟨15360 * z + k, by omega⟩ * coefficients ((zeroRow table z).2 * p.1) k
  map_add' p p' := by
    funext l; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, map_add, sum_add_distrib]; abel
  map_smul' a p := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply, mul_add,
      mul_sum, mul_left_comm a]
theorem listOf_eq (table : Table) (w : Weights) (p : Point) : listOf table w p = listOf table w 0 + slope table w p := by
  funext l
  simp only [listOf, slope, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero,
    add_zero, zero_add, map_add, mul_add, sum_add_distrib]
  abel
theorem Low.lists {f : ZQ → Point} (h : Low T f) (pos : 0 < T) (table w) : Low T fun a => listOf table w (f a) := by
  simp only [listOf_eq table w (f _)]
  exact (low_const pos _).add (h.map _)
theorem card_first (h : T ≤ 128) : #({j | j.val < T} : Finset Party) = T := by rw [Fin.card_filter_val_lt]; omega
/-- The value of the lists' polynomial at a. -/
theorem Low.first {f : ZQ → Values} (h : Low T f) (room : T ≤ N) (most : N ≤ 128) {l : Party → Values}
    (e : ∀ k : Party, k.val < T → l k = f (point k)) (a : ZQ) :
    ∑ j with j.val < T, basis point {j | j.val < T} a j • l j = f a :=
  (sum_congr rfl fun j m => by rw [e j (mem_filter.1 m).2]).trans (h _ (card_first (by omega)).ge a)
theorem Low.passes {f : ZQ → Values} (h : Low T f) (room : T ≤ N) (most : N ≤ 128) {l : Party → Values}
    (e : ∀ k : Party, k.val < N → l k = f (point k)) (small : ∀ v, |(f 0 v).valMinAbs| < 2 ^ 85) : Passes T N l :=
  have u := h.first room most fun k m => e k (by omega)
  ⟨fun k m => (e k m).trans (u _).symm, fun v => (congrArg (fun y : Values => |(y v).valMinAbs| < 2 ^ 85) (u 0)).mpr (small v)⟩

/-! ## Sizes -/
/-- x is the class of an integer of size B at most. -/
def Near (B : ℤ) (x : ZQ) : Prop := ∃ m : ℤ, (m : ZQ) = x ∧ |m| ≤ B
theorem Near.add {B B' x x'} (h : Near B x) (h' : Near B' x') : Near (B + B') (x + x') :=
  let ⟨m, e, l⟩ := h; let ⟨m', e', l'⟩ := h'
  ⟨m + m', by rw [Int.cast_add, e, e'], (abs_add_le ..).trans (add_le_add l l')⟩
theorem near_sum {B} {s : Finset ι} {x : ι → ZQ} (h : ∀ i ∈ s, Near B (x i)) : Near (#s * B) (∑ i ∈ s, x i) := by
  choose! m e l using h
  exact ⟨∑ i ∈ s, m i, by rw [Int.cast_sum]; exact sum_congr rfl e,
    (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ l).trans_eq (nsmul_eq_mul ..))⟩
theorem Near.mul {B A x} {a : ℤ} (h : Near B x) (l : |a| ≤ A) : Near (A * B) (a * x) :=
  let ⟨m, e, l'⟩ := h
  ⟨a * m, by rw [Int.cast_mul, e], (abs_mul ..).trans_le (mul_le_mul l l' (abs_nonneg _) ((abs_nonneg _).trans l))⟩
theorem Near.mono {B B' x} (h : Near B x) (l : B ≤ B') : Near B' x := h.imp fun _ u => ⟨u.1, u.2.trans l⟩
theorem Near.size {B x} (h : Near B x) : |x.valMinAbs| ≤ B := by
  obtain ⟨m, e, l⟩ := h
  have := ZMod.natAbs_min_of_le_div_two _ x.valMinAbs m ((ZMod.coe_valMinAbs x).trans e.symm) (ZMod.natAbs_valMinAbs_le x)
  rw [Int.abs_eq_natAbs] at l ⊢
  omega
theorem near_within {n : ℕ} {x : Fin n → ZQ} (h : Within x 0 (42200 / realQ)) (i) : Near 42200 (x i) := by
  obtain ⟨e, l, a⟩ := h
  have Q : (0 : ℝ) < realQ := by unfold realQ; norm_num
  have q : ((_root_.Graupel.Q : ℕ) : ℝ) = realQ := by norm_num [_root_.Graupel.Q, realQ, primes, Fin.prod_univ_succ]
  obtain ⟨z, hz⟩ := (Up.aims_val (x i)).differ (a i)
  have s : |e i| ≤ 42200 / realQ :=
    abs_le_of_sq_le_sq ((single_le_sum (f := fun i => e i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans l) (by positivity)
  refine ⟨(x i).val - _root_.Graupel.Q * z, by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ZMod.natCast_zmod_val], ?_⟩
  have : (((x i).val - _root_.Graupel.Q * z : ℤ) : ℝ) = realQ * e i := by
    rw [div_eq_iff Q.ne', Pi.zero_apply] at hz
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, q, hz]; ring
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, this, abs_mul, abs_of_pos Q]
  exact (le_div_iff₀' Q).1 s |>.trans (by norm_num)
theorem scan_le (v) : |tableScan v| ≤ 155 := by
  have : ∀ p : ℕ → Prop, ∀ _ : DecidablePred p, #{k ∈ Icc 1 155 | p k} ≤ 155 := fun _ _ => (card_filter_le ..).trans (by simp)
  unfold tableScan
  dsimp only
  split_ifs <;> simp only [abs_neg, Nat.abs_cast] <;> exact_mod_cast this _ _
theorem blind_le (u : BlindBytes) : |blind u| ≤ 541 * 2 ^ 69 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => (abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (scan_le _) (abs_nonneg _))).trans ?_)
  decide +kernel
/-- The value at 0 of honest lists passes the test on size, if the phases of the encryptions of zero are short and 121
signers at most deal. -/
theorem list_small {table : Table} {x : RQ} (short : ∀ z k, Near 42200 (coefficients ((zeroRow table z).1 + (zeroRow table z).2 * x) k))
    {w : Weights} (hw : ∀ l k, |w l k| ≤ 128) {S : Finset Party} (few : #S ≤ 121) (b : Party → Fin 40 → BlindBytes) (v) :
    |(listOf table w (x, ∑ j ∈ S, fun l => (blind (b j l) : ZQ)) v).valMinAbs| < 2 ^ 85 := by
  have few' : (#S : ℤ) ≤ 121 := by exact_mod_cast few
  have one : Near (121 * (541 * 2 ^ 69)) ((∑ j ∈ S, fun l => (blind (b j l) : ZQ) : Values) v) := by
    rw [Finset.sum_apply]
    exact (near_sum fun j _ => ⟨_, rfl, blind_le _⟩).mono (by nlinarith)
  refine ((one.add (near_sum fun z _ => near_sum fun k _ => (short z k).mul (hw ..))).size).trans_lt ?_
  simp
end Graupel.Reshare
