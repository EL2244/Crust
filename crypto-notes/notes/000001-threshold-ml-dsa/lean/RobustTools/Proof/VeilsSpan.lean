import RobustTools.Statement.Accounts
import RobustTools.Proof.WordsSpan
import RobustTools.Proof.WordsFoul
/-! Veils: their degree, their zeros, the span of the hidden part, and the values that are free. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Polynomial
open SeedEngine (Points Sets lagrange)

namespace Veil
variable {H K : Type} [CommRing K] {π : Points H K} {f : ℕ} {a : K} {C D E : Finset H} {F : Finset (Sets H f)} {j : H} {y : H → K}

/-- Points on one polynomial of degree `f` follow from `f + 1` of them. -/
theorem eq_lagrange {M : Set H} (k : Lies π M f y) (hE : ↑E ⊆ M) (h : f < #E) {v : H → K} (hv : ∀ l ∈ E, v l = y l) {l : H} (hl : l ∈ M) :
    y l = lagrange π.x E v (π.x l) := by
  obtain ⟨g, hd, hg⟩ := k
  rw [Word.lagrange_eq _ _ (π.apart_on E) (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (hd.trans_lt h)))
    fun u hu => (hv u hu).trans (hg u (hE hu)).symm, hg l hl]

/-- Any values on up to `f + 1` holders lie on a polynomial of degree `f`. -/
theorem free (h : #E ≤ f + 1) (v : H → K) : ∃ y, Lies π Set.univ f y ∧ ∀ l ∈ E, y l = v l :=
  ⟨fun l => (SeedEngine.Interp.through π.x E v).eval (π.x l),
    ⟨_, (SeedEngine.Interp.natDegree_through ..).trans (by omega), fun _ _ => rfl⟩,
    fun _ hl => SeedEngine.Interp.eval_through_node _ _ (π.apart_on E) v hl⟩

theorem lies_add {M : Set H} {y' : H → K} (k : Lies π M f y) (k' : Lies π M f y') : Lies π M f fun l => y l + y' l := by
  obtain ⟨g, h1, h2⟩ := k
  obtain ⟨g', h1', h2'⟩ := k'
  exact ⟨g + g', natDegree_add_le_of_degree_le h1 h1', fun l hl => by rw [eval_add, h2 l hl, h2' l hl]⟩

variable [Fintype H]
theorem veil_eq (p : Sets H f → K) (l : H) : veil π a j p l = ∑ U : Sets H f, (if j ∈ U.1 then p U else 0) * π.phi a U.1 (π.x l) := by
  simp [veil, π.point_eq_sum, only, holding]

theorem shares (p : Sets H f → K) : π.Shares (π.x j) Set.univ f (veil π a j p) 0 := by
  refine (Points.Shares.sum univ fun U _ => ((Points.Shares.phi π (π.x j) a _ U.1).mono U.2.le).const_mul
    (if j ∈ U.1 then p U else 0)).congr (fun l _ => (veil_eq p l).symm) (sum_eq_zero fun U _ => ?_)
  split_ifs with h
  · rw [π.phi_mem _ h, mul_zero]
  · rw [zero_mul]

theorem lies (p : Sets H f → K) : Lies π Set.univ f (veil π a j p) :=
  let ⟨g, h1, _, h2⟩ := shares (π := π) (a := a) (j := j) p; ⟨g, h1, h2⟩

theorem veil_add (p p' : Sets H f → K) (l : H) : veil π a j (p + p') l = veil π a j p l + veil π a j p' l := by
  simp only [veil_eq, ← sum_add_distrib, ← add_mul, Pi.add_apply]
  exact sum_congr rfl fun U _ => by split_ifs <;> simp

theorem veil_zero (l : H) : veil π a j (0 : Sets H f → K) l = 0 := by simp [veil_eq]

/-- The hidden part is zero on `C` and at the prover. -/
theorem zero (hF : ∀ U ∈ F, C ⊆ U.1) (p : Sets H f → K) {l : H} (hl : l ∈ insert j C) : veil π a j (only F p) l = 0 := by
  rw [veil_eq]
  refine sum_eq_zero fun U _ => ?_
  by_cases h : l ∈ U.1
  · rw [π.phi_mem _ h, mul_zero]
  · rcases mem_insert.1 hl with rfl | c
    · rw [if_neg h, zero_mul]
    · rw [only, if_neg fun k : U ∈ F => h (hF U k c), ite_self, zero_mul]

/-- The hidden part takes each polynomial of degree `f` that is zero on `C` and at the prover. -/
theorem span (ha : π.Slot a) (hF : HidesAll C F) (k : Lies π Set.univ f y) (z : ∀ l ∈ insert j C, y l = 0) : ∃ p, veil π a j (only F p) = y := by
  obtain ⟨W, hW, cW, all⟩ := hF.2 j
  let U (u : W) : Sets H f := ⟨W.erase u, by rw [card_erase_of_mem u.2, cW]; rfl⟩
  have inj : Injective U := fun u v e => Subtype.ext (erase_injOn W u.2 v.2 (congrArg Subtype.val e))
  let p : Sets H f → K := fun V => ∑ u with U u = V, y u * Ring.inverse (π.phi a V.1 (π.x u))
  have sub (u : W) (h : u.1 ∉ insert j C) : insert j C ⊆ (U u).1 := subset_erase.2 ⟨hW, h⟩
  have val (l : W) : veil π a j (only F p) l = y l := by
    by_cases h : l.1 ∈ insert j C
    · rw [zero hF.1.2.1 p h, z l h]
    rw [veil_eq, sum_eq_single (U l) (fun V _ ne => ?_) (by simp), if_pos (sub l h (mem_insert_self ..)), only,
      if_pos (all _ (sub l h) (erase_subset _ _))]
    · simp only [p, inj.eq_iff, filter_eq', mem_univ, if_true, sum_singleton]
      rw [mul_assoc, Ring.inverse_mul_cancel _ (Points.isUnit_phi ha (notMem_erase _ _)), mul_one]
    · by_cases m : l.1 ∈ V.1
      · rw [π.phi_mem _ m, mul_zero]
      · have : p V = 0 := sum_eq_zero fun u hu => by
          obtain rfl := (mem_filter.1 hu).2
          exact absurd (mem_erase.2 ⟨fun e => ne (congrArg U (Subtype.ext e.symm)), l.2⟩) m
        simp [only, this]
  exact ⟨p, funext fun l => (eq_lagrange (lies _) (Set.subset_univ _) (by omega) (fun u hu => (val ⟨u, hu⟩).symm) trivial).trans
    (eq_lagrange k (Set.subset_univ _) (by omega) (fun _ _ => rfl) trivial).symm⟩

/-- Hidden streams move the veil at one holder by `δ`, and keep it at the holders of a small set. -/
theorem move (ha : π.Slot a) (hF : HidesAll C F) {l : H} (hl : l ∉ insert j C ∪ E) (h : #(insert j C ∪ E) ≤ f) (δ : K) :
    ∃ p, veil π a j (only F p) l = δ ∧ ∀ l' ∈ E, veil π a j (only F p) l' = 0 := by
  obtain ⟨y, k, e⟩ := free (π := π) (E := insert l (insert j C ∪ E)) (f := f) (by rw [card_insert_of_notMem hl]; omega) (Pi.single l δ)
  have off (l') (h : l' ∈ insert j C ∪ E) : y l' = 0 :=
    (e l' (mem_insert_of_mem h)).trans (Pi.single_eq_of_ne (fun c : l' = l => hl (c ▸ h)) _)
  obtain ⟨p, hp⟩ := span ha hF k fun l' h => off l' (mem_union_left _ h)
  exact ⟨p, by rw [hp, e l (mem_insert_self ..), Pi.single_eq_same], fun l' h => by rw [hp, off l' (mem_union_right _ h)]⟩

/-- The hidden part as an additive map of the streams. -/
def hom (π : Points H K) (a : K) (j : H) (F : Finset (Sets H f)) : (Sets H f → K) →+ (H → K) where
  toFun p := veil π a j (only F p)
  map_zero' := funext fun l => by rw [Word.only_zero, veil_zero]; rfl
  map_add' p p' := funext fun l => by rw [Word.only_add, veil_add]; rfl
end Veil

theorem veilLaw : VeilLaw := fun _ _ _ _ _ π _ a C F j ha => ⟨fun p p' => ⟨Veil.shares p, funext (Veil.veil_add p p')⟩, fun hF =>
  have both (y) : (Lies π Set.univ _ y ∧ ∀ l ∈ insert j C, y l = 0) ↔ ∃ p, veil π a j (only F p) = y :=
    ⟨fun k => Veil.span ha hF k.1 k.2, fun ⟨p, e⟩ => e ▸ ⟨Veil.lies _, fun _ => Veil.zero hF.1.2.1 p⟩⟩
  ⟨both, Table.unif_map_hom (Veil.hom π a j F) both⟩⟩

end RobustTools.Proof
