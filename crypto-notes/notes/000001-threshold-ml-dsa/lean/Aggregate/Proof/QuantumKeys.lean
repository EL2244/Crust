import Aggregate.Statement.QuantumKeys
import Quantum.Proof.IndependentTop
import Common.Tools.Mean
/-! # Keyed functions from polynomials over several fields -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum
open scoped ENNReal
variable {Z Z' V ι : Type} {E : Z → Type} {E' : Z' → Type}

/-! ## Uniform values -/
theorem unif_bij {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {f : X → Y} (h : Bijective f) :
    (unif X).map f = unif Y := unif_map_equiv (Equiv.ofBijective f h)
theorem unif_eq {X : Type} (i j : Fintype X) (n m : Nonempty X) : @unif X i n = @unif X j m := by rw [Subsingleton.elim i j]
theorem unif_comp {X Y U : Type} {f : X → Y} {g : Y → U} {p : PMF X} {r : PMF U} {i j n m} (h : p.map f = @unif Y i n)
    (h' : (@unif Y j m).map g = r) : p.map (g ∘ f) = r := by rw [← PMF.map_comp, h, unif_eq i j n m, h']
theorem unif_pi_apply [Fintype ι] {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (x : ∀ i, X i) :
    unif (∀ i, X i) x = ∏ i, unif (X i) (x i) := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib fun i _ j _ _ => .inl (by simp)
/-- Maps that keep each place uniform keep the whole uniform. -/
theorem unif_pi_map [Fintype ι] {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Y i)] {f : ∀ i, X i → Y i} (h : ∀ i, (unif (X i)).map (f i) = unif (Y i)) :
    (unif (∀ i, X i)).map (fun x i => f i (x i)) = unif (∀ i, Y i) := by
  ext y
  simp only [unif_pi_apply y, ← h, PMF.map_apply, tsum_fintype]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases e : y = fun i => f i (x i)
  · rw [if_pos e, unif_pi_apply x]; exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun e i)).symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 e
    rw [if_neg e]; exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-! ## Fields -/
theorem wise_keyed [Fintype V] [Nonempty V] {X : Fields Z V} (h : X.Fits) (N : ℕ) : (X.keyed N).Wise N := by
  intro T hT
  have a := unif_pi_map fun i => Wise.polys (X.F i) Z (X.code i) N (h.1 i) T hT
  have b := unif_map_equiv (Equiv.piComm fun (i : X.ι) (_ : T) => X.F i)
  have c := unif_pi_map (ι := T) fun _ => h.2
  exact (unif_comp (unif_comp a b) c).trans (unif_eq _ _ _ _)
theorem card_keyed (X : Fields Z V) (N : ℕ) : Nat.card (X.keyed N).Key = (∏ i, Fintype.card (X.F i)) ^ N := by
  show Nat.card (∀ i, Fin N → X.F i) = _
  simp [Nat.card_eq_fintype_card, Finset.prod_pow]
theorem numbered_injective [Fintype Z] [Fintype V] [Nonempty V] (h : Fintype.card Z ≤ Fintype.card V) :
    Injective (numbered (Z := Z) V) := fun z z' e => by
  have := congrArg Fin.val ((Fintype.equivFin V).symm.injective e)
  simp only [Fin.ofNat, Nat.mod_eq_of_lt ((Fintype.equivFin Z _).2.trans_le h)] at this
  exact (Fintype.equivFin Z).injective (Fin.ext this)
theorem unif_coords (p d a : ℕ) [Fact p.Prime] [Fintype (GaloisField p d)] (ha : a ≤ d) (hd : d ≠ 0) :
    (unif (GaloisField p d)).map (coords p d a) = unif (Fin a → ZMod p) := by
  have r := GaloisField.finrank p hd
  have lt (i : Fin a) : i.1 < Module.finrank (ZMod p) (GaloisField p d) := by rw [r]; exact i.2.trans_le ha
  let b := Module.finBasis (ZMod p) (GaloisField p d)
  let L : GaloisField p d →+ (Fin a → ZMod p) := AddMonoidHom.mk' (coords p d a) fun x y => funext fun i => by
    simp [coords, lt i]
  refine Wise.map_unif L fun w => ⟨b.equivFun.symm fun j => if h : j.1 < a then w ⟨j, h⟩ else 0, funext fun i => ?_⟩
  show coords p d a _ i = _
  rw [coords, dif_pos (lt i), ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, dif_pos i.2]
variable [Fintype Z] [Fintype V] [Nonempty V]
theorem exponent_pos (p : (Fintype.card V).primeFactors) : 0 < (Fintype.card V).factorization p :=
  (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd Fintype.card_ne_zero (Nat.dvd_of_mem_primeFactors p.2)
theorem card_field (p : (Fintype.card V).primeFactors) : @Fintype.card _ ((primeFields Z V).size p) =
    p.1 ^ max ((Fintype.card V).factorization p) (Nat.clog p (Fintype.card Z)) :=
  (@Nat.card_eq_fintype_card _ ((primeFields Z V).size p)).symm.trans
    (GaloisField.card p _ (lt_max_of_lt_left (exponent_pos p)).ne')
theorem prod_powers : ∏ p : (Fintype.card V).primeFactors, p.1 ^ (Fintype.card V).factorization p = Fintype.card V := by
  rw [Finset.prod_coe_sort (f := fun p => p ^ (Fintype.card V).factorization p)]
  exact Nat.prod_factorization_pow_eq_self Fintype.card_ne_zero
theorem fits_prime : (primeFields Z V).Fits := by
  refine ⟨fun p => numbered_injective ?_, ?_⟩
  · have one := (Nat.prime_of_mem_primeFactors p.2).one_lt
    exact ((Nat.le_pow_clog one _).trans (Nat.pow_le_pow_right one.le (le_max_right _ _))).trans_eq (card_field p).symm
  · letI (p d : ℕ) [Fact p.Prime] : Fintype (GaloisField p d) := Fintype.ofFinite _
    have a := unif_pi_map fun p : (Fintype.card V).primeFactors =>
      unif_coords p (max ((Fintype.card V).factorization p) (Nat.clog p (Fintype.card Z))) ((Fintype.card V).factorization p)
        (le_max_left _ _) (lt_max_of_lt_left (exponent_pos p)).ne'
    have size : Fintype.card (∀ p : (Fintype.card V).primeFactors, Fin ((Fintype.card V).factorization p) → ZMod p) =
        Fintype.card V := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
      exact prod_powers
    have b := unif_bij ((Fintype.bijective_iff_injective_and_card _).2 ⟨numbered_injective size.le, size⟩)
    have c := unif_comp a b
    exact (congrArg (PMF.map _) (unif_eq _ _ inferInstance _)).trans c
theorem card_prime : ∏ p, Fintype.card ((primeFields Z V).F p) ≤
    max 1 (Fintype.card Z) ^ (Fintype.card V).primeFactors.card * Fintype.card V := by
  have each (p : (Fintype.card V).primeFactors) : @Fintype.card _ ((primeFields Z V).size p) ≤
      max 1 (Fintype.card Z) * p.1 ^ (Fintype.card V).factorization p := by
    have one := (Nat.prime_of_mem_primeFactors p.2).one_lt
    rw [card_field]
    rcases le_total (Nat.clog p (Fintype.card Z)) ((Fintype.card V).factorization p) with h | h
    · rw [max_eq_left h]; exact Nat.le_mul_of_pos_left _ (by omega)
    · have pos := (exponent_pos p).trans_le h
      rw [max_eq_right h, ← Nat.succ_pred_eq_of_pos pos, pow_succ]
      exact Nat.mul_le_mul ((Nat.pow_lt_of_lt_clog (Nat.pred_lt pos.ne')).le.trans (le_max_right _ _))
        (Nat.le_self_pow (exponent_pos p).ne' _)
  show ∏ p : (Fintype.card V).primeFactors, @Fintype.card _ ((primeFields Z V).size p) ≤ _
  refine (Finset.prod_le_prod' fun p _ => each p).trans_eq ?_
  rw [Finset.prod_mul_distrib, prod_powers, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-! ## Two families -/
omit [Fintype Z] [Fintype V] [Nonempty V]
variable [∀ z, Fintype (E z)] [∀ z, Nonempty (E z)] [∀ z, Fintype (E' z)] [∀ z, Nonempty (E' z)] {N : ℕ}
theorem wise_pair {k : Keyed E} {k' : Keyed E'} (h : k.Wise N) (h' : k'.Wise N) : (k.pair k').Wise N := by
  intro T hT
  let join (g : ((z : T.toLeft) → E z) × ((z : T.toRight) → E' z)) : (z : T) → Two E E' z
    | ⟨.inl z, hz⟩ => g.1 ⟨z, Finset.mem_toLeft.2 hz⟩
    | ⟨.inr z, hz⟩ => g.2 ⟨z, Finset.mem_toRight.2 hz⟩
  have bij : Bijective join := ⟨fun g g' e => Prod.ext
      (funext fun z => congrFun e ⟨.inl z.1, Finset.mem_toLeft.1 z.2⟩) (funext fun z => congrFun e ⟨.inr z.1, Finset.mem_toRight.1 z.2⟩),
    fun w => ⟨(fun z => w ⟨.inl z.1, Finset.mem_toLeft.1 z.2⟩, fun z => w ⟨.inr z.1, Finset.mem_toRight.1 z.2⟩),
      funext fun ⟨z, _⟩ => by cases z <;> rfl⟩⟩
  have b := unif_bij bij
  rw [unif_prod, ← (h _ (Finset.card_toLeft_le.trans hT)).trans (unif_eq _ _ _ _),
    ← (h' _ (Finset.card_toRight_le.trans hT)).trans (unif_eq _ _ _ _)] at b
  refine Eq.trans ?_ (b.trans (unif_eq _ _ _ _))
  simp only [Keyed.pair, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def]
  refine congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun a' => funext fun ⟨z, _⟩ => ?_))
  cases z <;> rfl
theorem wise_part {Y : Type} {D : Y → Type} [∀ y, Fintype (D y)] [∀ y, Nonempty (D y)] {κ : Type} {ω : PMF κ}
    {tab : κ → (y : Y) → D y} (h : Wise ω tab N) (e : Z ↪ Y) : Wise (V := fun z => D (e z)) ω (fun a z => tab a (e z)) N := by
  intro T hT
  let cut (g : (y : T.map e) → D y) (z : T) : D (e z) := g ⟨e z, Finset.mem_map_of_mem e z.2⟩
  have bij : Bijective cut := (Fintype.bijective_iff_injective_and_card _).2 ⟨fun g g' a => funext fun ⟨y, hy⟩ => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
      exact congrFun a ⟨z, hz⟩, by
    simp only [Fintype.card_pi]
    rw [Finset.prod_coe_sort (f := fun y => Fintype.card (D y)), Finset.prod_coe_sort (f := fun z => Fintype.card (D (e z))),
      Finset.prod_map]⟩
  exact (unif_comp (h _ ((Finset.card_map e).trans_le hT)) (unif_bij bij)).trans (unif_eq _ _ _ _)
theorem keys : Keys :=
  ⟨fun _ _ _ _ X N h => ⟨wise_keyed h N, card_keyed X N⟩,
    fun _ _ _ _ _ N => ⟨fits_prime, wise_keyed fits_prime N, (card_keyed _ N).trans_le (Nat.pow_le_pow_left card_prime N)⟩,
    fun _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => wise_pair, fun _ h => ⟨wise_part h .inl, wise_part h .inr⟩⟩⟩
end Aggregate.Quantum.Tables
