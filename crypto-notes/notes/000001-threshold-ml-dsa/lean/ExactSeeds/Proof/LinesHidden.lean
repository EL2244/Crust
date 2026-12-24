import ExactSeeds.Statement.Lines
import Common.Tools.Mean
import Common.Tools.Ring
/-! # Hidden lines, leaders and absorbed values -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Matrix ExactSeeds.Lines
open scoped BigOperators ENNReal

/-- The image of a uniform value under an additive map that is onto is uniform, at any offset. -/
theorem unif_map_surjective {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (z : H) : (unif G).map (fun g => z + f g) = unif H := by
  have hfib : ∀ y : H, (univ.filter fun g => f g = y).card = (univ.filter fun g => f g = 0).card := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have hsum : Fintype.card G = Fintype.card H * (univ.filter fun g => f g = 0).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    simp [hfib]
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : (univ.filter fun g => y = z + f g) = univ.filter fun g => f g = y - z := by
    ext g; simp only [mem_filter, mem_univ, true_and]; constructor
    · intro h; rw [h]; abel
    · intro h; rw [h]; abel
  have hk : (univ.filter fun g => f g = 0).card ≠ 0 := card_ne_zero.2 ⟨0, by simp⟩
  have hk' : (((univ.filter fun g => f g = 0).card : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  rw [h1, hfib, hsum, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hk'), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel hk' (ENNReal.natCast_ne_top _), mul_one]

/-- A matrix over a field has full row rank exactly if its product with vectors is onto. -/
theorem rank_eq_card_iff {F κ ι : Type} [Field F] [Fintype κ] [Fintype ι] (A : Matrix κ ι F) :
    A.rank = Fintype.card κ ↔ Function.Surjective A.mulVec := by
  have e : Function.Surjective A.mulVec ↔ LinearMap.range A.mulVecLin = ⊤ :=
    (LinearMap.range_eq_top (f := A.mulVecLin)).symm
  rw [e, Matrix.rank]
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fintype_fun_eq_card])
  · intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- A product with a vector that vanishes on the columns of `C` reads the other columns alone. -/
theorem mulVec_off {R P κ ι : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (dealer : ι → P) (C : Finset P) (r : ι → R) :
    A *ᵥ (fun d => if dealer d ∈ C then 0 else r d) =
      A.submatrix id (Subtype.val : {d // dealer d ∉ C} → ι) *ᵥ fun d => r d.1 := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply, id]
  rw [← Finset.sum_subtype (univ.filter fun d => dealer d ∉ C) (by simp) fun d => A i d * r d, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : dealer d ∈ C <;> simp [h]

/-- The columns of the dealers outside `C` have full rank exactly if each vector is a product with a vector that vanishes
on the columns of `C`. -/
theorem rank_off_iff (m : ℕ) [Fact m.Prime] {P κ ι : Type} [Fintype κ] [Fintype ι] (c : Code P κ ι) (C : Finset P) :
    ((c.mod m).submatrix id (Subtype.val : {d // c.dealer d ∉ C} → ι)).rank = Fintype.card κ ↔
      ∀ y, ∃ r : ι → ZMod m, (∀ d, c.dealer d ∈ C → r d = 0) ∧ c.mod m *ᵥ r = y := by
  rw [rank_eq_card_iff]
  refine forall_congr' fun y => ⟨fun ⟨x, hx⟩ => ⟨fun d => if c.dealer d ∈ C then 0 else
    if h : c.dealer d ∉ C then x ⟨d, h⟩ else 0, fun d h => if_pos h, ?_⟩, fun ⟨r, h0, hr⟩ => ⟨fun d => r d.1, ?_⟩⟩
  · rw [mulVec_off, ← hx]
    congr 1
    funext d
    exact dif_pos d.2
  · rw [← mulVec_off, ← hr]
    congr 1
    funext d
    split_ifs with h
    · exact (h0 d h).symm
    · rfl

theorem hides_iff (m f : ℕ) [Fact m.Prime] {P κ ι : Type} [Fintype κ] [Fintype ι] (c : Code P κ ι) : c.Hides m f ↔
    ∀ C : Finset P, #C ≤ f → ∀ y, ∃ r : ι → ZMod m, (∀ d, c.dealer d ∈ C → r d = 0) ∧ c.mod m *ᵥ r = y :=
  forall₂_congr fun C _ => rank_off_iff m c C

theorem hiddenLines : HiddenLines := by
  intro m _ P κ ι γ _ _ _ c f C known hc hC
  have hs := (rank_eq_card_iff _).1 (hc C hC)
  let φ : (γ → ι → ZMod m) →+ (γ → κ → ZMod m) :=
    { toFun := fun r g => c.mod m *ᵥ fun d => if c.dealer d ∈ C then 0 else r g d
      map_zero' := by funext g; simp only [Pi.zero_apply, ite_self]; exact mulVec_zero _
      map_add' := fun r r' => by
        funext g
        simp only [mulVec_off, Pi.add_apply]
        exact mulVec_add _ _ _ }
  have hφ : Function.Surjective φ := fun y => by
    choose x hx using fun g => hs (y g)
    refine ⟨fun g d => if h : c.dealer d ∉ C then x g ⟨d, h⟩ else 0, funext fun g => ?_⟩
    show c.mod m *ᵥ _ = _
    rw [mulVec_off, ← hx g]
    congr 1
    funext d
    exact dif_pos d.2
  refine .trans ?_ (unif_map_surjective φ hφ fun g => c.mod m *ᵥ known g)
  congr 1
  funext r g
  exact mulVec_add (c.mod m) (known g) _

/-- The value of the leaders' set and their summands add to the values of all sets. -/
theorem sum_summand {P R : Type} [Fintype P] [AddCommMonoid R] {f : ℕ} {L : Finset P} (hL : #L = f) (group : Finset P → P)
    (hg : ∀ T, #T = f → T ≠ L → group T ∈ L) (r : Finset P → R) :
    r L + ∑ d ∈ L, summand f L group r d = ∑ T ∈ powersetCard f univ, r T := by
  have hm : L ∈ powersetCard f (univ : Finset P) := by simp [hL]
  rw [← add_sum_erase _ _ hm, ← sum_fiberwise_of_maps_to (s := (powersetCard f univ).erase L) (t := L) (g := group)
    (fun T hT => hg T (by simpa using (mem_erase.1 hT).2) (mem_erase.1 hT).1)]
  congr 1
  refine sum_congr rfl fun d _ => sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [mem_filter, mem_erase]
  tauto

theorem leaders : Leaders := by
  intro m _ P γ _ _ f L C hL hC
  refine ⟨fun g T hT hne => ?_, fun group known hg => ⟨?_, fun g x x' d hd => ?_⟩⟩
  · by_contra h
    push Not at h
    exact hne (eq_of_subset_of_card_le h (by rw [hT, hL g])).symm
  · have hm : C ∈ powersetCard f (univ : Finset P) := by simp [hC]
    refine .trans ?_ (unif_map_add (α := γ → ZMod m) fun g => ∑ T ∈ (powersetCard f univ) \ {C}, known g T)
    congr 1
    funext x g
    rw [sum_summand (hL g) _ (fun T h h' => (hg g T h h').1), sum_update_of_mem hm, add_comm]
    rfl
  · refine sum_congr rfl fun T hT => ?_
    obtain ⟨-, hne, hd'⟩ := mem_filter.1 hT
    have : T ≠ C := by
      rintro rfl
      rcases hd with h | h | h
      · exact (hg g T hC hne).2 (hd' ▸ h)
      · exact hne h
      · exact h hd'.symm
    simp only [Function.update_of_ne this]

/-- A vector that is spread over the columns `S` meets these columns alone. -/
theorem mulVec_extend {R κ ι : Type} [CommRing R] [Fintype κ] [Fintype ι] (A : Matrix κ ι R) (S : κ ↪ ι) (w : κ → R) :
    A *ᵥ Function.extend S w 0 = A.submatrix id S *ᵥ w := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply, id]
  rw [← sum_subset (subset_univ (univ.map S)), sum_map]
  · exact sum_congr rfl fun j _ => by rw [S.injective.extend_apply]
  · intro d _ hd
    rw [Function.extend_apply' _ _ _ (by simpa using hd)]
    simp

theorem absorb : Absorb := by
  intro m P κ ι _ _ c S off D ξ V T hu hV hT i
  have h1 : (T i : ZMod m) = (c.mod m *ᵥ fun d => (V d : ZMod m)) i + off i := by
    have := congrArg (Int.cast : ℤ → ZMod m) (hT i)
    simpa [mulVec, dotProduct, Code.mod] using this
  rw [h1, show (fun d => (V d : ZMod m)) = ξ + Function.extend S _ 0 from funext hV, mulVec_add, mulVec_extend,
    mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem difference : Difference := by
  intro A _ _ p
  refine congrArg (p.bind) (funext fun x => ?_)
  show (unif A).map (fun ξ => (x, x - ξ)) = (unif A).map fun D => (x, D)
  conv_rhs => rw [← unif_map_sub x, PMF.map_comp]
  rfl
end ExactSeeds.Proof
