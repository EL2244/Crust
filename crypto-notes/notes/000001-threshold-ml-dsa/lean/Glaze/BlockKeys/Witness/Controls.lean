import Glaze.BlockKeys.Main
import LowerBounds.Looks.Main
import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! # Witnesses and controls for sharings on two blocks -/
noncomputable section
namespace Glaze.BlockKeys.Witness
open Finset Matrix LowerBounds.FewVectors Proof

/-- Under the premises the least value is no junk value. -/
theorem one_le_least {N T : ℕ} (cut : Fin N → Fin 2) (h1 : 1 ≤ T) (h2 : T ≤ N) : 1 ≤ least T cut := by
  refine le_csInf values_nonempty ?_
  rintro F ⟨Γ, ⟨hp, hd, -⟩, h⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simpa using h2)
  obtain ⟨i, hi⟩ : S.Nonempty := by rw [← card_pos]; omega
  obtain ⟨x, hx, hF⟩ := h ⟨S, hS⟩ i hi
  let J : Sets N (T - 1) := ⟨S.erase i, by rw [card_erase_of_mem hi, hS]⟩
  have ht : target cut ⟨S, hS⟩ i J = 1 := by
    have e1 : side cut S (cut i) \ S.erase i = {i} := by
      ext p; simp only [side, mem_sdiff, mem_filter, mem_erase, mem_singleton]
      constructor
      · rintro ⟨⟨a, -⟩, b⟩; by_contra c; exact b ⟨c, a⟩
      · rintro rfl; simp [hi]
    have e2 : #(side cut (S.erase i) (cut i)) < #(side cut S (cut i)) := by
      apply card_lt_card
      refine ⟨fun p hp => ?_, fun hh => ?_⟩
      · simp only [side, mem_filter, mem_erase] at hp ⊢; exact ⟨hp.1.2, hp.2⟩
      · have := hh (show i ∈ side cut S (cut i) by simp [side, hi])
        simp [side] at this
    simp [target, J, e1, e2]
  have q := hp.dotProduct_mulVec_nonneg (x - Pi.single J 1)
  have hs : Γᵀ = Γ := by simpa using hp.1.eq
  have a1 : x ⬝ᵥ Γ *ᵥ Pi.single J 1 = 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hx, dotProduct_single, ht, one_mul]
  have a2 : Pi.single J 1 ⬝ᵥ Γ *ᵥ x = 1 := by rw [hx, single_dotProduct, ht, one_mul]
  have a3 : Pi.single J 1 ⬝ᵥ Γ *ᵥ Pi.single J 1 = Γ J J := by simp [single_dotProduct]
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, a1, a2, a3] at q
  rw [hx] at q
  linarith [hd J]
/-- **The premises of `Bound` are met** at each `T` of `N` and each cut, by a sharing that meets the bound with equality. -/
theorem met (N T : ℕ) (cut : Fin N → Fin 2) (h1 : 1 ≤ T) (h2 : T ≤ N) :
    ∃ s : Sharing ℝ (EuclideanSpace ℝ (Sets N (T - 1))) N T, TwoBlock cut s ∧ Under s (least T cut) ∧ s.hidden = 1 := by
  obtain ⟨-, s, a, b, c⟩ := attained N T cut h1 h2
  refine ⟨s, a, c, le_antisymm ?_ b⟩
  have := bound N T cut _ s _ h1 h2 a c
  have l := one_le_least cut h1 h2
  by_contra h
  push Not at h
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h), mul_pos (sub_pos.2 h) (lt_of_lt_of_le one_pos l)]
/-- The least factor of all sharings (`LowerBounds/Looks`) is at most `F₂`. -/
theorem looks_le_least (N T : ℕ) (cut : Fin N → Fin 2) (h1 : 1 ≤ T) (h2 : T ≤ N) (S : LowerBounds.Looks.Sets N T) (i : Fin N) (hi : i ∈ S.1) :
    LowerBounds.Looks.factor S i ≤ least T cut := by
  obtain ⟨-, s, -, hh, hu⟩ := attained N T cut h1 h2
  let X : LowerBounds.Looks.Sharing (EuclideanSpace ℝ (LowerBounds.FewVectors.Sets N (T - 1))) N T :=
    { key := s.key
      view := fun U => ⨆ j ∈ U.1, s.held j
      value := s.part
      noise := fun _ _ => 0
      value_seen := fun S U i hS hU => (le_iSup₂_of_le (f := fun j (_ : j ∈ U.1) => s.held j) i hU le_rfl) (s.part_held S i hS)
      fresh_secrets := by simp
      fresh_looks := by simp }
  have e := LowerBounds.Looks.exact _ N T X S i hi (fun S' U => by simp [LowerBounds.Looks.Sharing.miss, X, s.sum_part])
  have hne : (univ : Finset (LowerBounds.Looks.Sets N (T - 1))).Nonempty := ⟨⟨S.1.erase i, by rw [card_erase_of_mem hi, S.2]⟩, mem_univ _⟩
  have m1 : (1 : ℝ) ≤ Finset.expect univ fun U => Metric.infDist X.key (X.view U) :=
    Finset.le_expect hne fun U _ => hh.trans (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Metric.infDist_nonneg⟩ U)
  have m2 : X.mean ≤ least T cut :=
    Finset.expect_le ⟨(S, i), by simpa using hi⟩ fun p hp => hu p.1 p.2 (by simpa using hp)
  have f0 : 0 ≤ LowerBounds.Looks.factor S i := by unfold LowerBounds.Looks.factor; positivity
  nlinarith [one_le_pow₀ (n := 2) m1]
/-- So `F₂` is at least 2.2103 at 17 of 25, under each cut. -/
theorem at_17_of_25 (cut : Fin 25 → Fin 2) : 2.2103 ≤ least 17 cut := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
  obtain ⟨i, hi⟩ : S.Nonempty := by rw [← card_pos]; omega
  exact (LowerBounds.Looks.factors.2 ⟨S, hS⟩ i hi).1.trans (looks_le_least 25 17 cut (by norm_num) (by norm_num) ⟨S, hS⟩ i hi)
/-- The premises of `Public` are met by sums that miss the key, at `r = 1` and `V = F₂`. -/
theorem public_met (N T : ℕ) (cut : Fin N → Fin 2) (h1 : 1 ≤ T) (h2 : T ≤ N) :
    ∃ (W : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Sets N (T - 1)) × ℝ))) (key : _) (held : Fin N → Submodule ℝ _) (part : Sets N T → Fin N → _),
    (∀ S, ∀ i ∈ S.1, part S i ∈ held i ⊔ W) ∧ (∀ S, key - ∑ i ∈ S.1, part S i ∈ W) ∧
    (∀ J : Sets N (T - 1), ∀ w ∈ (⨆ j ∈ J.1, held j) ⊔ W, 1 ≤ ‖key - w‖) ∧
    (∀ S S' : Sets N T, ∀ i ∈ S.1, side cut S.1 (cut i) = side cut S'.1 (cut i) → part S i - part S' i ∈ W) ∧
    (∀ S : Sets N T, ∀ i ∈ S.1, ‖part S i‖ ^ 2 ≤ least T cut) ∧ ∀ S, ∑ i ∈ S.1, part S i ≠ key := by
  obtain ⟨-, s, two, hh, hu⟩ := attained N T cut h1 h2
  let E := EuclideanSpace ℝ (Sets N (T - 1))
  let f : WithLp 2 (E × ℝ) →ₗ[ℝ] E := WithLp.fstₗ 2 ℝ E ℝ
  let g : WithLp 2 (E × ℝ) →ₗ[ℝ] ℝ := WithLp.sndₗ 2 ℝ E ℝ
  refine ⟨LinearMap.ker f, WithLp.toLp 2 (s.key, 1), fun i => (s.held i).comap f, fun S i => WithLp.toLp 2 (s.part S i, 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S i hi
    exact Submodule.mem_sup_left (by simpa [f] using s.part_held S i hi)
  · intro S
    rw [LinearMap.mem_ker, map_sub, map_sum]
    simp [f, s.sum_part]
  · intro J w hw
    have hw' : f w ∈ ⨆ j ∈ J.1, s.held j := by
      have : (⨆ j ∈ J.1, (s.held j).comap f) ⊔ LinearMap.ker f ≤ (⨆ j ∈ J.1, s.held j).comap f :=
        sup_le (iSup₂_le fun j hj => Submodule.comap_mono (le_iSup₂_of_le (f := fun j (_ : j ∈ J.1) => s.held j) j hj le_rfl)) (fun x hx => by
          rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]; exact Submodule.zero_mem _)
      exact this hw
    have a : 1 ≤ ‖s.key - f w‖ := by
      rw [← dist_eq_norm]
      exact hh.trans ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Metric.infDist_nonneg⟩ J).trans (Metric.infDist_le_dist_of_mem hw'))
    refine a.trans ?_
    have := WithLp.norm_fst_le (p := 2) E (WithLp.toLp 2 (s.key, (1 : ℝ)) - w)
    simpa [f] using this
  · intro S S' i hi e
    simp [two S S' i hi e]
  · intro S i hi
    have := hu S i hi
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simpa using this
  · intro S e
    have := congrArg g e
    rw [map_sum] at this
    simp [g] at this
/-- **Control: if coalitions do not see `W`, the bound of `Public` fails.** -/
theorem unseen (N T : ℕ) (cut : Fin N → Fin 2) (h1 : 1 ≤ T) (h2 : T ≤ N) : ∃ (W : Submodule ℝ ℝ) (key : ℝ) (held : Fin N → Submodule ℝ ℝ) (part : Sets N T → Fin N → ℝ),
    (∀ S, ∀ i ∈ S.1, part S i ∈ held i ⊔ W) ∧ (∀ S, key - ∑ i ∈ S.1, part S i ∈ W) ∧
    (∀ J : Sets N (T - 1), ∀ w ∈ (⨆ j ∈ J.1, held j), 1 ≤ ‖key - w‖) ∧
    (∀ S S' : Sets N T, ∀ i ∈ S.1, side cut S.1 (cut i) = side cut S'.1 (cut i) → part S i - part S' i ∈ W) ∧
    (∀ S : Sets N T, ∀ i ∈ S.1, ‖part S i‖ ^ 2 ≤ 0) ∧ ¬ least T cut * 1 ^ 2 ≤ 0 := by
  refine ⟨⊤, 1, fun _ => ⊥, fun _ _ => 0, by simp, by simp, ?_, by simp, by simp, ?_⟩
  · intro J w hw
    have : w = 0 := by simpa using hw
    simp [this]
  · have := one_le_least cut h1 h2
    linarith
/-- With one empty block every sharing is two-block. -/
theorem const_cut {N T : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : Sharing ℝ E N T) (b : Fin 2) :
    TwoBlock (fun _ => b) s := by
  intro S S' i _ h
  have : S = S' := Subtype.ext (by simpa [side] using h)
  rw [this]
/-- Pieces meet a linear relation: 2 of 3 on blocks of 2 and 1, for sets with sizes (2, 0) and (1, 1). -/
theorem pieces_tied {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : Sharing ℝ E 3 2) (piece : Fin 2 → Finset (Fin 3) → E)
    (h : OnPieces ![0, 0, 1] s piece) : piece 0 {0} + piece 0 {1} = piece 0 ∅ + piece 1 ∅ := by
  have h1 := s.sum_part ⟨{0, 1}, by decide⟩
  have h2 := s.sum_part ⟨{0, 2}, by decide⟩
  rw [Finset.sum_pair (by decide)] at h1 h2
  have a0 := h.2 ⟨{0, 1}, by decide⟩ 0 (by decide)
  have a1 := h.2 ⟨{0, 1}, by decide⟩ 1 (by decide)
  have b0 := h.2 ⟨{0, 2}, by decide⟩ 0 (by decide)
  have b2 := h.2 ⟨{0, 2}, by decide⟩ 2 (by decide)
  simp only at a0 a1 b0 b2
  rw [show Finset.filter _ _ = ({{1}} : Finset (Finset (Fin 3))) by decide, Finset.sum_singleton,
    show #(_ \ _ : Finset (Fin 3)) = 1 by decide] at a0
  rw [show Finset.filter _ _ = ({{0}} : Finset (Finset (Fin 3))) by decide, Finset.sum_singleton,
    show #(_ \ _ : Finset (Fin 3)) = 1 by decide] at a1
  rw [show Finset.filter _ _ = ({∅} : Finset (Finset (Fin 3))) by decide, Finset.sum_singleton,
    show #(_ \ _ : Finset (Fin 3)) = 1 by decide] at b0
  rw [show Finset.filter _ _ = ({∅} : Finset (Finset (Fin 3))) by decide, Finset.sum_singleton,
    show #(_ \ _ : Finset (Fin 3)) = 1 by decide] at b2
  simp at a0 a1 b0 b2
  rw [a0, a1] at h1
  rw [b0, b2] at h2
  rw [add_comm, h1, h2]

def inc : Matrix (Sets 5 2) (Fin 5) ℝ := fun J p => if p ∈ J.1 then 1 else 0
noncomputable def G : Matrix (Sets 5 2) (Sets 5 2) ℝ := (1 / 3 : ℝ) • (inc * incᴴ + 1)
def gz (J J' : Sets 5 2) : ℤ := #(J.1 ∩ J'.1) + if J = J' then 1 else 0
def xz (S : Sets 5 3) (i : Fin 5) (J : Sets 5 2) : ℤ := if J.1 = S.1.erase i then 20 else if i ∈ J.1 ∧ J.1 ⊆ S.1 then -7 else 2
def tz (S : Sets 5 3) (i : Fin 5) (J : Sets 5 2) : ℤ := if i ∉ J.1 then 6 / #(S.1 \ J.1) else 0

theorem G_eq (J J' : Sets 5 2) : G J J' = gz J J' / 3 := by
  have : ∑ p : Fin 5, (if p ∈ J.1 then (1 : ℝ) else 0) * (if p ∈ J'.1 then (1 : ℝ) else 0) = #(J.1 ∩ J'.1) := by
    simp only [ite_zero_mul_ite_zero, mul_one]
    simp only [← mem_inter]
    rw [Finset.sum_boole]
    congr 2
    ext p
    simp
  simp only [G, gz, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, inc, star_trivial, this, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem key1 : ∀ (S : Sets 5 3), ∀ i ∈ S.1, ∀ J : Sets 5 2, ∑ J', gz J J' * xz S i J' = 9 * tz S i J := by decide +kernel
theorem key2 : ∀ (S : Sets 5 3), ∀ i ∈ S.1, ∑ J, xz S i J * tz S i J = 148 := by decide +kernel
theorem key3 : ∀ (S : Sets 5 3) (J : Sets 5 2), #(S.1 \ J.1) = 1 ∨ #(S.1 \ J.1) = 2 ∨ #(S.1 \ J.1) = 3 := by decide +kernel

theorem t_eq (S : Sets 5 3) (i : Fin 5) (J : Sets 5 2) : target (fun _ => 0) S i J = tz S i J / 6 := by
  have hs : ∀ X : Finset (Fin 5), side (fun _ => 0) X 0 = X := fun X => by simp [side]
  simp only [target, tz, hs, S.2, J.2]
  by_cases h : i ∈ J.1
  · simp [h]
  · rcases key3 S J with e | e | e <;> simp [h, e] <;> norm_num

/-- With one block, 3 of 5 has a least value of at most 37/27, below 1.769. -/
theorem one_block : least 3 (fun _ : Fin 5 => 0) ≤ 37 / 27 := by
  refine csInf_le ⟨0, values_nonneg (by norm_num) (by norm_num)⟩ ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((posSemidef_self_mul_conjTranspose inc).add PosSemidef.one).smul (by norm_num)
  · intro J
    rw [G_eq]
    simp [gz, J.2]
  · intro σ _ J J'
    rw [G_eq, G_eq]
    have e : moved σ J = moved σ J' ↔ J = J' := by
      simp only [moved, Subtype.ext_iff, Finset.map_inj]
    simp only [gz, e]
    simp only [moved, ← Finset.map_inter, card_map]
  · intro S i hi
    refine ⟨fun J => xz S i J / 18, ?_, ?_⟩
    · funext J
      have := congrArg (fun z : ℤ => (z : ℝ)) (key1 S i hi J)
      push_cast at this
      rw [t_eq]
      simp only [mulVec, dotProduct, G_eq]
      have e : ∀ J', (gz J J' : ℝ) / 3 * (xz S i J' / 18) = (gz J J' * xz S i J') / 54 := fun J' => by ring
      simp only [e, ← Finset.sum_div]
      erw [this]
      ring
    · have := congrArg (fun z : ℤ => (z : ℝ)) (key2 S i hi)
      push_cast at this
      simp only [dotProduct, t_eq]
      have e : ∀ J, (xz S i J : ℝ) / 18 * (tz S i J / 6) = (xz S i J * tz S i J) / 108 := fun J' => by ring
      simp only [e, ← Finset.sum_div]
      erw [this]
      norm_num
/-- **Control: without the two-block condition the bound fails**, at 3 of 5 on blocks of 2 and 3. -/
theorem notTwoBlock : ∃ s : Sharing ℝ (EuclideanSpace ℝ (Sets 5 (3 - 1))) 5 3, Under s (37 / 27) ∧ 37 / 27 < least 3 ![0, 0, 1, 1, 1] * s.hidden ^ 2 := by
  obtain ⟨-, s, -, h1, h2⟩ := attained 5 3 (fun _ => 0) (by norm_num) (by norm_num)
  refine ⟨s, fun S i hi => (h2 S i hi).trans one_block, ?_⟩
  have := threeOfFive.1
  nlinarith [one_le_pow₀ (n := 2) h1]

end Glaze.BlockKeys.Witness
