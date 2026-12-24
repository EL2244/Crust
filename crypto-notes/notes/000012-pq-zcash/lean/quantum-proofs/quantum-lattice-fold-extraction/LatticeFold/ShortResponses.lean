import LatticeFold.OwnOutputs
import LatticeFold.ViewPins
import LatticeFold.Parameters
import InstanceStatements
/-! A protocol with the commitment [A | I] and short responses, and its honest prover. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

/-- A nonzero element of degree below d/2 is a unit. -/
theorem low_unit {p : ℕ} [hp : Fact p.Prime] (a : ℕ) {r : ZMod p} (h8 : p % 8 = 5) (hr : r ^ 2 = -1)
    (e : Fin (2 * 2 ^ a) → ℤ) (hi : ∀ i : Fin (2 * 2 ^ a), 2 ^ a ≤ (i : ℕ) → e i = 0) (i0) (ne : (e i0 : ZMod p) ≠ 0) :
    IsUnit ((twoSlots a h8 hr).red (∑ i, e i • (twoSlots a h8 hr).b i)) := by
  set c := twoSlots a h8 hr
  let g : Polynomial (ZMod p) := ∑ i : Fin (2 * 2 ^ a), Polynomial.monomial (i : ℕ) (e i : ZMod p)
  have co : ∀ j : Fin (2 * 2 ^ a), g.coeff j = e j := fun j => by
    simp [g, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj]
  have b : c.red (∑ i, e i • c.b i) = AdjoinRoot.mk _ g := by
    rw [map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_zsmul, show c.b i = AdjoinRoot.root _ ^ (i : ℕ) from negBasis_eq (by positivity) i, map_pow,
      show c.red (AdjoinRoot.root _) = AdjoinRoot.root _ from AdjoinRoot.map_root _ _ _ (by simp),
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp
  rw [b, ← MulEquiv.isUnit_map c.e, Pi.isUnit_iff]
  refine fun s => isUnit_iff_ne_zero.2 fun z => ne ?_
  have d : fac a r s ∣ g := AdjoinRoot.mk_eq_zero.1 ((toSlots_mk a hr g s).symm.trans z)
  have l : g.degree < (fac a r s).degree := by
    rw [fac, Polynomial.degree_X_pow_sub_C (by positivity), Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    by_cases k : m < 2 * 2 ^ a
    · rw [show g.coeff m = _ from co ⟨m, k⟩, hi _ hm, Int.cast_zero]
    · simp only [g, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
      exact sum_eq_zero fun i _ => if_neg fun h : (i : ℕ) = m => k (h ▸ i.2)
  rw [← co, Polynomial.eq_zero_of_dvd_of_degree_lt d l, Polynomial.coeff_zero]

section
variable {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) (k m n t : ℕ)
  (Ω Dg : Type) [Fintype Ω] [Nonempty Ω] [Fintype Dg]
/-- Four rounds and k columns. A message lists the commitments to the columns and to the mask. -/
abbrev latSets : Sets :=
  { r := 3, k := k, St := Unit, Dg := Dg, Msg := Option (Fin k) → Fin n ⊕ Fin t → Rp, Rg := Rp, Zm := Rp, Cm := Rp,
    Ym := Rp, Ω := Ω, Cl := Ω, O := Unit, Z := Ω, o0 := () }
variable {k m n t Ω Dg}
/-- [A | I] as a linear map. -/
def comMap (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) : (Idx m n t → Rp) →ₗ[Rp] Fin n ⊕ Fin t → Rp where
  toFun := Cyc.com A
  map_add' x y := by ext i; simp [Cyc.com, Matrix.mulVec, dotProduct, mul_add, sum_add_distrib]; ring
  map_smul' a x := by ext i; simp [Cyc.com, Matrix.mulVec, dotProduct, mul_add, mul_sum, mul_left_comm]
/-- The challenges: short elements whose differences are units. -/
structure Seeds (Ω : Type) (τ : ℝ) where
  lift : Ω → R
  short : ∀ ω, c.sq (lift ω) ≤ τ
  unit : ∀ ω ω', ω ≠ ω' → IsUnit (c.red (lift ω - lift ω'))
/-- z has a representative of norm at most β. -/
def ShortVec (β : ℝ) (z : Idx m n t → Rp) : Prop :=
  ∃ y : Idx m n t → R, (fun j => c.red (y j)) = z ∧ ∑ j, c.sq (Cyc.cen 0 y 0 j) ≤ 4 * β ^ 2
/-- The representatives of pairs. -/
def rep (τ β : ℝ) : (Idx m n t → Rp) × Rp → (Idx m n t → R) × R :=
  (openings_exist (𝕊 := latSets (Rp := Rp) 1 n t Unit Unit) c (0 : Idx m n t → R) τ β).1.choose
variable {c}
/-- The digest of a message is its value under any function H, and the response is short. A witness lists preimages
of the commitments on which the linear maps L false and L true vanish, and the first challenge batches the two claims. -/
def latProto {τ : ℝ} (s : Seeds c Ω τ) (β : ℝ) (H : (Option (Fin k) → Fin n ⊕ Fin t → Rp) → Dg)
    (L : Bool → (Idx m n t → Rp) →ₗ[Rp] Rp) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) :
    Proto ((latSets (Rp := Rp) k n t Ω Dg).lattice m n t) (1 / Fintype.card Ω) fun _ => 1 / Fintype.card Ω where
  valid _ d M := H M = d
  ok _ := True
  ch ω := c.red (s.lift ω)
  cls ω := ω
  small n := by simpa using card_le_one.2 fun a p b q => (mem_filter.1 p).2.trans (mem_filter.1 q).2.symm
  Com := comMap A
  U M i := M (some i)
  U0 M := M none
  Y _ _ := 0
  Y0 _ := 0
  Ev _ _ ρ := L false + c.red (s.lift (ρ (0 : Fin 3)).1) • L true
  Vis _ _ _ := True
  Vl z _ := ShortVec c β z
  Op o := IsUnit o.2 ∧ c.sq (rep c τ β o).2 ≤ 4 * τ ∧ ∑ j, c.sq (Cyc.cen 0 (rep c τ β o).1 (rep c τ β o).2 j) ≤ 4 * (2 * β) ^ 2
  unit _ h := h.1
  forks := by
    rintro _ _ ω j ω' - - ne ⟨y, rfl, hy⟩ ⟨y', rfl, hy'⟩
    obtain ⟨e, k⟩ := openings_exist (𝕊 := latSets (Rp := Rp) 1 n t Unit Unit) c (0 : Idx m n t → R) τ β
    have := e.choose_spec.2 (y - y', s.lift (ω j) - s.lift ω') (k y y' _ _ 0 (s.short _) (s.short _)
      (by simpa [Cyc.cen] using hy) (by simpa [Cyc.cen] using hy'))
    simp only [Pi.sub_apply, map_sub] at this
    exact ⟨map_sub c.red _ _ ▸ s.unit _ _ ne, this⟩
  Wit _ M W := ∀ i, Cyc.com A (W i) = M (some i) ∧ ∀ b, L b (W i) = 0
  Bad _ _ _ _ W := univ.filter fun v => (∃ i b, L b (W i) ≠ 0) ∧ ∀ i, L false (W i) + c.red (s.lift v.1) * L true (W i) = 0
  past _ _ _ _ _ _ _ _ _ := rfl
  sparse _ _ _ _ W _ := one_seed _ fun v p v' q => by_contra fun ne => by
    obtain ⟨⟨i, b, hb⟩, p⟩ := (mem_filter.1 p).2
    have q := (mem_filter.1 q).2.2 i
    have z : L true (W i) = 0 := (s.unit _ _ ne).mul_right_eq_zero.1 (by rw [map_sub]; linear_combination p i - q)
    cases b
    · exact hb (by simpa [z] using q)
    · exact hb z
  lucky _ _ _ W h _ k := ⟨(0 : Fin 3), mem_filter.2 ⟨mem_univ _, by
    by_contra! z
    exact h fun i => ⟨(k i).1, z i⟩, fun i => (k i).2⟩⟩
/-- The messages of the honest prover with the mask w none and the columns w (some i). -/
def latHead (H : (Option (Fin k) → Fin n ⊕ Fin t → Rp) → Dg) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp)
    (w : Option (Fin k) → Idx m n t → Rp) : ((latSets (Rp := Rp) k n t Ω Dg).lattice m n t).Head :=
  ((), fun _ => H fun i => Cyc.com A (w i))
/-- One query, at the last point. -/
def latQuery (H : (Option (Fin k) → Fin n ⊕ Fin t → Rp) → Dg) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp)
    (w : Option (Fin k) → Idx m n t → Rp) : Strategy ((latSets (Rp := Rp) k n t Ω Dg).lattice m n t).Pt
      ((latSets (Rp := Rp) k n t Ω Dg).lattice m n t).Val :=
  ⟨1, Classical.arbitrary _, fun _ _ => pt (Fin.last _) (latHead H A w), fun _ _ _ _ => rfl⟩
/-- The honest prover, with the response w₀ + Σ c_i w_i. -/
def latRun {τ : ℝ} (s : Seeds c Ω τ) (β : ℝ) (H : (Option (Fin k) → Fin n ⊕ Fin t → Rp) → Dg)
    (L : Bool → (Idx m n t → Rp) →ₗ[Rp] Rp) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) (w : Option (Fin k) → Idx m n t → Rp)
    (τ0 β0 τ1 β1 : ℝ) : Run ((latSets (Rp := Rp) k n t Ω Dg).lattice m n t) (1 / Fintype.card Ω)
      (fun _ => 1 / Fintype.card Ω)
      (Fin 1 → ((latSets (Rp := Rp) k n t Ω Dg).lattice m n t).Val) :=
  ⟨latProto s β H L A, (latQuery H A w).adv,
    fun a => (latHead H A w, fun _ i => Cyc.com A (w i), w none + ∑ i, c.red (s.lift ((a 0).2.2 i)) • w (some i)),
    fun _ => True, τ0, β0, τ1, β1⟩
theorem lat_w0 {τ : ℝ} (s : Seeds c Ω τ) (β : ℝ) (H : (Option (Fin k) → Fin n ⊕ Fin t → Rp) → Dg)
    (L : Bool → (Idx m n t → Rp) →ₗ[Rp] Rp) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) (w : Option (Fin k) → Idx m n t → Rp)
    (hL : ∀ b i, L b (w i) = 0) (hw : ∀ ω : Fin k → Ω, ShortVec c β (w none + ∑ i, c.red (s.lift (ω i)) • w (some i)))
    (τ0 β0 τ1 β1 : ℝ) : (latRun s β H L A w τ0 β0 τ1 β1).w0 = 1 := by
  refine (congrArg (‖·‖ ^ 2) (pj_fix_iff.2 fun b ne => ?_)).trans (QuantumRewinding.Adv.φ_norm _)
  have e : b.1 0 = b.2 (pt (Fin.last _) (latHead H A w)) := Strategy.answers (latQuery (Ω := Ω) H A w) ne (i := 0) Nat.one_pos
  refine ⟨⟨fun _ => rfl, rfl, fun _ => trivial, trivial, hw _, ?_, ?_⟩, trivial⟩
  · show comMap A (w none + ∑ i, c.red (s.lift ((b.1 0).2.2 i)) • w (some i)) = comMap A (w none)
      + ∑ i, c.red (s.lift ((b.2 (pt (Fin.last _) (latHead H A w))).2.2 i)) • comMap A (w (some i))
    simp only [e, map_add, map_sum, map_smul]
  · show (L false + _ • L true) (w none + ∑ i, c.red (s.lift ((b.1 0).2.2 i)) • w (some i)) = 0 + ∑ i, _ • 0
    simp [hL]
variable (c) in
/-- The ring element whose coefficients are the digits e, each 0 or 1. -/
def Cyc.bits (e : Fin (2 * h) → Bool) : R := ∑ l, if e l then c.b l else 0
variable (c) in
/-- No mask, and columns with the digit d i j l in the coefficient l of the coordinate j of the column i. -/
def Cyc.cols (d : Fin k → Idx m n t → Fin (2 * h) → Bool) : Option (Fin k) → Idx m n t → Rp :=
  fun i => i.elim 0 fun i j => c.red (c.bits (d i j))
omit [Fintype Rp] in
theorem sq_bits (a : R) (e : Fin (2 * h) → Bool) : c.sq (a * c.bits e) ≤ (2 * h) ^ 2 * c.sq a := by
  have z : ∀ i, ‖c.ζ i (c.bits e)‖ ≤ 2 * h := fun i => by
    rw [Cyc.bits, map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 1) fun l _ => ?_).trans (by simp))
    split_ifs <;> simp [c.unit]
  rw [Cyc.sq, Cyc.sq, c.parseval, c.parseval, ← mul_div_assoc, mul_sum]
  gcongr with i
  rw [map_mul, norm_mul, mul_pow, mul_comm]
  gcongr
  exact z i
theorem digits_short {τ β : ℝ} (s : Seeds c Ω τ) (d : Fin k → Idx m n t → Fin (2 * h) → Bool)
    (hβ : (Fintype.card (Idx m n t) : ℝ) * (k * (k * ((2 * h) ^ 2 * τ))) ≤ β ^ 2) (ω : Fin k → Ω) :
    ShortVec c β (c.cols d none + ∑ i, c.red (s.lift (ω i)) • c.cols d (some i)) := by
  refine ⟨fun j => ∑ i, s.lift (ω i) * c.bits (d i j), funext fun j => ?_, ?_⟩
  · simp [Cyc.cols]
  · refine (sum_le_sum (g := fun _ => 4 * (k * (k * ((2 * h) ^ 2 * τ)))) fun j _ => ?_).trans (by
      rw [sum_const, card_univ, nsmul_eq_mul]; linarith)
    have a : ∀ i, c.sq (s.lift (ω i) * c.bits (d i j)) ≤ (2 * h) ^ 2 * τ := fun i =>
      (sq_bits _ _).trans (mul_le_mul_of_nonneg_left (s.short _) (sq_nonneg _))
    obtain ⟨x, e⟩ : ∃ x : Fin k → R, ∀ i, s.lift (ω i) * c.bits (d i j) = x i := ⟨_, fun _ => rfl⟩
    simp only [e] at a
    calc _ = ∑ l, 4 * (∑ i, (c.b.repr (x i) l : ℝ)) ^ 2 := by
          simp only [Cyc.sq, Cyc.cen, zero_mul, sub_zero, e, two_mul, map_add, map_sum, Finsupp.add_apply,
            Finsupp.finset_sum_apply]
          push_cast
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ l, 4 * (k * ∑ i, (c.b.repr (x i) l : ℝ) ^ 2) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (by simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i =>
            (c.b.repr (x i) l : ℝ))) (by norm_num)
      _ ≤ _ := by
          rw [← mul_sum, ← mul_sum, sum_comm]
          gcongr
          exact (sum_le_sum fun i _ => a i).trans (by simp)
include c in
/-- For v ≠ 0, at most a share Q^(−rows) of the matrices A satisfy Av = b. -/
theorem solutions_le {ν : Type} [Fintype ν] [DecidableEq ν] {v : Fin m → Rp} (hv : v ≠ 0) (b : ν → Rp) :
    (univ.filter fun A : Matrix ν (Fin m) Rp => A.mulVec v = b).card * Q ^ Fintype.card ν
      ≤ Fintype.card (Matrix ν (Fin m) Rp) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  obtain ⟨s, hs⟩ := Function.ne_iff.1 (show c.e (v j) ≠ 0 from fun z => hj (c.e.map_eq_zero_iff.1 z))
  let φ : Matrix ν (Fin m) Rp →+ ν → c.F s :=
    ⟨⟨fun A r => c.e (A.mulVec v r) s, by ext; simp⟩, fun _ _ => by ext; simp [Matrix.add_mulVec]⟩
  have sj : Function.Surjective φ := fun δ =>
    ⟨Matrix.of fun r i => if i = j then c.inJ s (δ r / c.e (v j) s) else 0, funext fun r => by
      show c.e (∑ i, (if i = j then c.inJ s (δ r / c.e (v j) s) else 0) * v i) s = δ r
      rw [sum_eq_single j (fun i _ ne => by rw [if_neg ne, zero_mul]) (by simp), if_pos rfl, map_mul, Cyc.inJ,
        RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same, div_mul_cancel₀ _ hs]⟩
  have := fiber_card φ sj fun r => c.e (b r) s
  rw [Fintype.card_fun, c.card] at this
  have k : ∀ A : Matrix ν (Fin m) Rp, A.mulVec v = b → φ A = fun r => c.e (b r) s := fun A a =>
    funext fun r => congrArg (fun x => c.e (x r) s) a
  rw [← this]
  refine Nat.mul_le_mul_right _ (card_le_card ?_)
  intro A
  simp only [mem_filter, mem_univ, true_and]
  exact k A
include c in
/-- If the first blocks of k columns are linearly independent, so are their commitments, under all keys but a share
|R_p|^k/Q^(n+t). -/
theorem dependent_le (w : Fin k → Idx m n t → Rp) (hw : LinearIndependent Rp fun i j => w i (.inl j)) :
    (univ.filter fun A => ¬ LinearIndependent Rp fun i => Cyc.com A (w i)).card * Q ^ (n + t)
      ≤ (Q ^ f) ^ k * Fintype.card (Matrix (Fin n ⊕ Fin t) (Fin m) Rp) := by
  let T := fun a : Fin k → Rp => univ.filter fun A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp =>
    A.mulVec (∑ i, a i • fun j => w i (.inl j)) = -∑ i, a i • fun j => w i (.inr j)
  have sub : (univ.filter fun A => ¬ LinearIndependent Rp fun i => Cyc.com A (w i))
      ⊆ (univ.filter fun a : Fin k → Rp => a ≠ 0).biUnion T := fun A h => by
    obtain ⟨a, e, i, ne⟩ := Fintype.not_linearIndependent_iff.1 (mem_filter.1 h).2
    refine mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, fun z => ne (congrFun z i)⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [eq_neg_iff_add_eq_zero, ← e, Matrix.mulVec_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Cyc.com, smul_add, Matrix.mulVec_smul]
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ (Fintype.card (Matrix (Fin n ⊕ Fin t) (Fin m) Rp)) fun a h => ?_).trans ?_
  · have := solutions_le (c := c) (ν := Fin n ⊕ Fin t) (v := ∑ i, a i • fun j => w i (.inl j))
      (fun z => (mem_filter.1 h).2 (funext (Fintype.linearIndependent_iff.1 hw a z))) (-∑ i, a i • fun j => w i (.inr j))
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (by rw [Fintype.card_fun, c.card_eq, Fintype.card_fin]))
omit [Fintype Rp] in
theorem span_sub (w : Option (Fin k) → Idx m n t → Rp) (r r' : Fin k → Rp) : (w none + ∑ i, r i • w (some i))
    - (w none + ∑ i, r' i • w (some i)) ∈ Submodule.span Rp (Set.range fun i => w (some i)) := by
  rw [add_sub_add_left_eq_sub]
  refine Submodule.sub_mem _ ?_ ?_ <;>
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
omit [Fintype Rp] in
theorem span_inj (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) (w : Fin k → Idx m n t → Rp)
    (hd : LinearIndependent Rp (fun i => Cyc.com A (w i)) ∨ ∀ i j, w i (.inl j) = 0) :
    ∀ z ∈ Submodule.span Rp (Set.range w), Cyc.com A z = 0 → z = 0 := fun z hz e => by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
  rcases hd with hd | hd
  · have : ∑ i, r i • Cyc.com A (w i) = 0 := by
      have := (map_sum (comMap A) _ _).symm.trans e
      simp only [map_smul] at this
      exact this
    simp [Fintype.linearIndependent_iff.1 hd r this]
  · have z1 : ∀ j, (∑ i, r i • w i) (.inl j) = 0 := fun j => by simp [hd]
    rw [Cyc.com, show (fun j => (∑ i, r i • w i) (.inl j)) = 0 from funext z1, Matrix.mulVec_zero, zero_add] at e
    exact funext fun j => by cases j; exacts [z1 _, congrFun e _]
omit [Fintype Rp] in
theorem sq_sum (e : Fin (2 * h) → ℤ) : c.sq (∑ i, e i • c.b i) = ∑ i, (e i : ℝ) ^ 2 :=
  sum_congr rfl fun i _ => by rw [congrFun (c.b.repr_sum_self e) i]
end

/-- The coefficient i of the challenge with the seed ω. -/
def lowCoef (ω : Fin 32 → Fin 3) (i : Fin (2 * 2 ^ 5)) : ℤ := if h : (i : ℕ) < 32 then (ω ⟨i, h⟩ : ℕ) - 1 else 0
/-- The 3³² challenges of degree below 32 with coefficients −1, 0 and 1. -/
def lowSeeds : Seeds ring₀ (Fin 32 → Fin 3) 88 where
  lift ω := ∑ i, lowCoef ω i • ring₀.b i
  short ω := by
    rw [sq_sum]
    refine (sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans
      (by rw [sum_const, card_univ, Fintype.card_fin]; norm_num)
    unfold lowCoef
    split_ifs with h
    · generalize ω ⟨i, h⟩ = x; fin_cases x <;> norm_num
    · norm_num
  unit ω ω' ne := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    rw [← sum_sub_distrib]
    simp only [← sub_smul]
    refine low_unit 5 _ root_sq (fun i => lowCoef ω i - lowCoef ω' i) (fun i h => by
      simp only [lowCoef, dif_neg (not_lt.2 (show 32 ≤ (i : ℕ) from h)), sub_self]) ⟨i, i.2.trans (by norm_num)⟩ ?_
    simp only [lowCoef, i.2, dif_pos, Fin.eta]
    revert hi
    generalize ω i = x; generalize ω' i = y
    fin_cases x <;> fin_cases y <;> decide
end LatticeFold
