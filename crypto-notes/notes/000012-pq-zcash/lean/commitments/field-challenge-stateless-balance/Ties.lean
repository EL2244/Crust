import Mathlib
import Slopes
import BadOutputs
import ChallengeTies
/-! Lemma B10: ties single out one word vector of the list rows. -/
open Finset

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ TieCounts
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type*} [Field F]
  {pp : Params P F} {ρ ι τ : Type*}

/-- the key, the block t₂ and further rows -/
def extend (S : Rows pp ρ) (row : ι → Row pp) : Rows pp (ρ ⊕ ι) := ⟨S.A, S.t1, Sum.elim S.row row⟩

/-- the word vectors that openings give to the rows ι -/
def wordList (S : Rows pp ρ) (row : ι → Row pp) : Set (ι → F) :=
  {μ | ∃ o : Opening (extend S row), μ = fun r => o.word (.inr r)}

theorem coeff_X_pow (j : ℕ) (f : K) (t : ℝ) (h : ∀ i, |P.b.repr f i| ≤ t) (i : Fin d) :
    |P.b.repr (((XR P ^ j : P.R) : K) * f) i| ≤ t := by
  have hm : ∀ l : Fin d, P.X ^ j * P.b l =
      ((-1 : ℝ) ^ ((j + l : ℕ) / d)) • P.b (⟨j % d, Nat.mod_lt _ (NeZero.pos d)⟩ + l) := fun l => by
    rw [P.hb, ← pow_add, pow_eq]; congr 2; ext; simp [Fin.val_add]
  change |P.b.repr (P.X ^ j * f) i| ≤ t
  conv_lhs => rw [← P.b.sum_repr f, mul_sum]
  simp only [mul_smul_comm, hm, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [sum_eq_single (i - ⟨j % d, Nat.mod_lt _ (NeZero.pos d)⟩) (fun l _ hl => by
    rw [if_neg fun e => hl (by rw [← e]; abel)]; simp) (by simp)]
  simpa [abs_mul] using h _

variable {A : Fin pp.M → pp.Vec} {t1 : Fin pp.M → P.R} {ty : ρ → RowType} {a : ρ → pp.Vec} {u : ρ → P.R}

omit [NeZero d] in
theorem Straight.slope (st : Straight A t1 ty a) {ι' : Type*} {row : ι → Row pp} {row' : ι' → Row pp}
    (o : Opening (extend (block A t1 ty a u) row)) (o' : Opening (extend (block A t1 ty a u) row')) :
    o.OneSlope o' := st u (o.restrict .inl _ fun _ => rfl) (o'.restrict .inl _ fun _ => rfl)

/-- n_L = n_c/2d -/
noncomputable def Params.nL (pp : Params P F) : ℝ := nc P pp.τ' / (2 * d)

/-- on a straight key, list rows with β < 1/4 get at most n_L word vectors -/
theorem list_size (hv : pp.Valid) (st : Straight A t1 ty a) (row : ι → Row pp)
    (hl : ∀ r, (row r).ty.list = true ∧ (row r).ty.β < 1 / 4) :
    ∃ L : Finset (ι → F), (#L : ℝ) ≤ pp.nL ∧ wordList (block A t1 ty a u) row ⊆ L := by
  classical
  obtain ⟨k, hd⟩ := hv.pow2
  obtain ⟨T, h1, h2⟩ := reps (P := P) _ hd pp.τ'
  have c0 : ∀ o : Opening (extend (block A t1 ty a u) row), o.c ≠ 0 := fun o z => o.unit (by rw [z, map_zero])
  have key : ∀ (o o' : Opening (extend (block A t1 ty a u) row)) j j', XR P ^ j * o.c = XR P ^ j' * o'.c →
      ∀ r, o.word (.inr r) = o'.word (.inr r) := fun o o' j j' e r => by
    have ez : XR P ^ j • o.z = XR P ^ j' • o'.z := funext fun i => cancel _ hd (c0 o') (by
      have : o'.c * o.z i = o.c * o'.z i := congrFun (st.slope o o') i
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination XR P ^ j * this + o'.z i * e)
    have e1 := congrArg (Row.lin (row r)) ez
    have e2 := congrArg Subtype.val e
    have b : _ = (row r).lin o.z + _ - _ := o.eq (.inr (.inr r))
    have b' : _ = (row r).lin o'.z + _ - _ := o'.eq (.inr (.inr r))
    have hf := o.hf (.inr r); have hf' := o'.hf (.inr r)
    simp only [extend, Sum.elim_inr, Row.Bd, (hl r).1, if_true] at hf hf'
    rw [Row.lin_smul, Row.lin_smul] at e1
    have eI : XR P ^ j * o.I (.inr (.inr r)) - XR P ^ j' * o'.I (.inr (.inr r)) = 0 :=
      Subtype.ext (small_zero P _ (Subtype.prop _) fun i => by
        have : ((XR P ^ j * o.I (.inr (.inr r)) - XR P ^ j' * o'.I (.inr (.inr r)) : P.R) : K) =
            (XR P ^ j : P.R) * o.f (.inr (.inr r)) - (XR P ^ j' : P.R) * o'.f (.inr (.inr r)) := by
          simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at e2 ⊢
          linear_combination ((XR P ^ j : P.R) : K) * b - ((XR P ^ j' : P.R) : K) * b' + e1 -
            ((extend (block A t1 ty a u) row).all (.inr (.inr r))).frac * e2
        rw [this, map_sub, Finsupp.sub_apply]
        have := coeff_X_pow j _ _ hf i; have := coeff_X_pow j' _ _ hf' i; have := (hl r).2
        exact (abs_sub _ _).trans_lt (by linarith))
    have p1 := congrArg pp.φ e; have p2 := congrArg pp.φ (sub_eq_zero.1 eI)
    simp only [map_mul] at p1 p2
    rw [Opening.word, Opening.word, ← mul_div_mul_left _ _ (phi_X pp.φ j), mul_neg, p1, p2, ← mul_neg,
      mul_div_mul_left _ _ (phi_X pp.φ j')]
  let w : P.R → ι → F := fun c => if h : ∃ (o : Opening (extend (block A t1 ty a u) row)) (j : ℕ),
    XR P ^ j * o.c = c then fun r => h.choose.word (.inr r) else 0
  refine ⟨T.image w, ?_, ?_⟩
  · have d0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
    rw [Params.nL, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right _ card_image_le).trans h1
  · rintro _ ⟨o, rfl⟩
    obtain ⟨j, hj⟩ := h2 o.c (c0 o) o.hc
    have ex : ∃ (o' : Opening (extend (block A t1 ty a u) row)) (j' : ℕ), XR P ^ j' * o'.c = XR P ^ j * o.c :=
      ⟨o, j, rfl⟩
    refine mem_coe.2 (mem_image.2 ⟨_, hj, funext fun r => ?_⟩)
    obtain ⟨j', e⟩ := ex.choose_spec
    simp only [w, dif_pos ex]
    exact key _ _ _ _ e r

/-- the bad set for χ: three affinely independent word vectors have one image -/
def BadChi (S : Rows pp ρ) (row : ι → Row pp) : Set ((ι → F) →ₗ[F] τ → F) :=
  {χ | ∃ a ∈ wordList S row, ∃ b ∈ wordList S row, ∃ c ∈ wordList S row,
    LinearIndependent F ![b - a, c - a] ∧ χ a = χ b ∧ χ a = χ c}

/-- the word vectors of the openings that satisfy the relations of the ties τ, with offsets x -/
def tiedList (S : Rows pp ρ) (row : ι → Row pp) (tie : τ → Row pp) (χ : (ι → F) →ₗ[F] τ → F) (x : τ → F) :
    Set (ι → F) :=
  {μ | ∃ o : Opening (extend S (Sum.elim row tie)), μ = (fun r => o.word (.inr (.inl r))) ∧
    ∀ t, o.word (.inr (.inr t)) + x t = χ μ t}

/-- the bad set for χ': two of those word vectors have one image -/
def BadChi' (S : Rows pp ρ) (row : ι → Row pp) (tie : τ → Row pp) (χ : (ι → F) →ₗ[F] τ → F) (x : τ → F) :
    Set ((ι → F) →ₗ[F] F) :=
  {χ' | ∃ a ∈ tiedList S row tie χ x, ∃ b ∈ tiedList S row tie χ x, a ≠ b ∧ χ' a = χ' b}

/-- the relations of all T₀ + 1 ties as one map: the last tie is none -/
def allTies (χ : (ι → F) →ₗ[F] τ → F) (χ' : (ι → F) →ₗ[F] F) : (ι → F) →ₗ[F] Option τ → F :=
  .pi fun t => t.elim χ' fun t => (LinearMap.proj t).comp χ

/-- Lemma B10. On a straight key, the bad set for χ has density at most n_L³/(6 N^(2T₀)); if χ is not bad, the bad
set for χ' has density at most 1/N; and if χ' is not bad, all openings that satisfy the T₀ + 1 relations give the
list rows the same words. -/
theorem ties [Finite F] [Fintype ι] [Fintype τ] (hv : pp.Valid) (st : Straight A t1 ty a) (row : ι → Row pp)
    (hl : ∀ r, (row r).ty.list = true ∧ (row r).ty.β < 1 / 4) :
    dens (BadChi (τ := τ) (block A t1 ty a u) row) ≤ pp.nL ^ 3 / (6 * Nat.card F ^ (2 * Fintype.card τ)) ∧
    ∀ (tie : τ → Row pp) (χ : (ι → F) →ₗ[F] τ → F) (x : τ → F),
      (χ ∉ BadChi (block A t1 ty a u) row → (∀ t, (tie t).ty.list = false ∧ 4 * pp.τ' * (tie t).ty.β < 1) →
        dens (BadChi' (block A t1 ty a u) row tie χ x) ≤ 1 / Nat.card F) ∧
      ∀ χ' ∉ BadChi' (block A t1 ty a u) row tie χ x, ∀ (last : Row pp) (x' : F), last.ty.list = false →
        4 * pp.τ' * last.ty.β < 1 →
        (tiedList (block A t1 ty a u) row (·.elim last tie) (allTies χ χ') (·.elim x' x)).Subsingleton := by
  classical
  have := Fintype.ofFinite F
  have := @Fintype.ofFinite ((ι → F) →ₗ[F] τ → F) (Finite.of_injective _ DFunLike.coe_injective)
  have := @Fintype.ofFinite ((ι → F) →ₗ[F] F) (Finite.of_injective _ DFunLike.coe_injective)
  obtain ⟨L0, h0, h2⟩ := list_size (u := u) hv st row hl
  let L := (Set.toFinite (wordList (block A t1 ty a u) row)).toFinset
  have h1 : (#L : ℝ) ≤ pp.nL := le_trans (Nat.cast_le.2 (card_le_card (by simpa [L] using h2))) h0
  have hB : ∀ χ : (ι → F) →ₗ[F] τ → F, χ ∈ BadChi (block A t1 ty a u) row ↔ Bad3 L χ := fun χ => by
    simp [BadChi, Bad3, L]
  have N0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, fun tie χ x => ⟨fun hχ ht => ?_, fun χ' hχ' last x' l1 l2 => ?_⟩⟩
  · have := bad3_count (F := F) (W := τ → F) L
    rw [show BadChi _ row = {χ | Bad3 L χ} from Set.ext hB, dens, Set.ncard_eq_toFinset_card', Set.toFinset_setOf,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)]
    have e1 : ((#L).choose 3 : ℝ) ≤ pp.nL ^ 3 / 6 := by
      have := Nat.choose_le_pow_div (α := ℝ) 3 (#L)
      norm_num [Nat.factorial] at this
      exact this.trans (by gcongr)
    rw [Fintype.card_fun, ← pow_mul, mul_comm _ 2] at this
    have e2 := (Nat.cast_le (α := ℝ)).2 this
    push_cast at e2
    have := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (Fintype.card ((ι → F) →ₗ[F] τ → F)))
    convert (mul_le_mul_of_nonneg_left (e2.trans this) (by norm_num : (0 : ℝ) ≤ 6)) using 1 <;> ring
  · rcases (tiedList (block A t1 ty a u) row tie χ x).eq_empty_or_nonempty with e | ⟨μ0, o0, -, r0⟩
    · simp [BadChi', e, dens]
    have mem : ∀ μ ∈ tiedList (block A t1 ty a u) row tie χ x, μ ∈ L ∧ χ μ = χ μ0 := by
      rintro _ ⟨o, rfl, r⟩
      refine ⟨(Set.Finite.mem_toFinset _).2 ⟨o.restrict (Sum.map id .inl) _ (by rintro (_ | _) <;> rfl), rfl⟩,
        funext fun t => ?_⟩
      rw [← r, ← r0, one_word o o0 (st.slope _ _) (.inr (.inr t)) (.inr (.inr t)) rfl (ht t).1 (ht t).2]
    refine (dens_mono (t := {χ' | Two L χ (χ μ0) χ'}) ?_).trans ?_
    · rintro χ' ⟨a, ha, b, hb, ne, e⟩
      exact ⟨_, a, (mem a ha).1, b, (mem b hb).1, ne, (mem a ha).2, (mem b hb).2, rfl, e.symm⟩
    · rw [dens, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) N0, one_mul]
      exact_mod_cast line_count L χ _ (mt (hB χ).2 hχ)
  · rintro _ ⟨o, rfl, r⟩ _ ⟨o', rfl, r'⟩
    by_contra ne
    refine hχ' ⟨_, ⟨o.restrict (Sum.map id (Sum.map id some)) _ (by rintro (_ | _ | _) <;> rfl), rfl, fun t => r (some t)⟩,
      _, ⟨o'.restrict (Sum.map id (Sum.map id some)) _ (by rintro (_ | _ | _) <;> rfl), rfl, fun t => r' (some t)⟩,
      ne, (r none).symm.trans (.trans ?_ (r' none))⟩
    rw [one_word o o' (st.slope _ _) (.inr (.inr none)) (.inr (.inr none)) rfl l1 l2]

#print axioms list_size
#print axioms ties
end FieldChallenge
