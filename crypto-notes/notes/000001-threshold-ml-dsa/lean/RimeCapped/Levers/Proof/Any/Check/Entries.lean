import RimeCapped.Levers.Statement.Any.Bound
import RimeCapped.Proof.Early.Cells
/-! # A rest as a weighted sum of independent entries

The entries are the pieces and the noises of groups. -/
noncomputable section
namespace RimeCapped.Levers.Any.Check
open Classical Finset Real Common
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ}

abbrev Entry (G : Sharing) := PieceSet G ⊕ Group G
/-- The weight of an entry in the rest of i in S. -/
def weight (i : Party G) (S : Signers G) : Entry G → ℝ
  | .inl U => (if i ∉ U.1 then (1 / #(S.1 \ U.1) : ℝ) else 0) - ∑ X : Group G with i ∈ X.1 ∧ Disjoint U.1 X.1, G.weight #X.1 #(X.1 ∩ S.1)
  | .inr X => if i ∈ X.1 then -G.weight #X.1 #(X.1 ∩ S.1) else 0
/-- The variance of an entry, in units of σ². -/
def scaleOf : Entry G → ℝ | .inl _ => G.γ | .inr X => G.v #X.1
/-- The exact distribution of an entry. -/
def exact : Entry G → PMF Pair | .inl _ => exactPiece G | .inr X => exactNoise G #X.1
def keyOf (z : Entry G → Pair) : Key G := .of (fun U => z (.inl U)) fun X => z (.inr X)

theorem keys_eq (P : Entry G → PMF Pair) : keys (fun U => P (.inl U)) (fun X => P (.inr X)) = (Subgaussian.pi P).map keyOf := by
  rw [Subgaussian.pi_sum, keys, indep_eq_pi, indep_eq_pi, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- The map from integer vectors to real ones adds. -/
def realHom : Pair →+ Centre where
  toFun := real
  map_zero' := by ext i <;> simp [real]
  map_add' x y := by ext i <;> simp [real, add_div]

theorem rest_eq (z : Entry G → Pair) (i : Party G) (S : Signers G) : (keyOf z).rest i S = ∑ j, weight i S j • real (z j) := by
  have e (X : Group G) : real ((keyOf z).estimate X) = ∑ U : PieceSet G with Disjoint U.1 X.1, real (z (.inl U)) + real (z (.inr X)) :=
    (map_add realHom ..).trans (congrArg (· + _) (map_sum realHom ..))
  rw [Key.rest, Fintype.sum_sum_type]
  simp only [e, weight, smul_add, sum_add_distrib, sub_smul, sum_sub_distrib, ite_smul, zero_smul, neg_smul, sum_smul, smul_sum, sum_filter]
  rw [sub_add_eq_sub_sub, sub_eq_add_neg _ (∑ X : Group G, _), ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) (sum_congr rfl fun X _ => by split_ifs <;> simp)
  refine Eq.trans (sum_congr rfl fun X _ => ?_) sum_comm
  by_cases h : i ∈ X.1 <;> simp [h]

theorem restVar_eq (i : Party G) (S : Signers G) : restVar i S = ∑ j, weight i S j ^ 2 * scaleOf j := by
  rw [restVar, Fintype.sum_sum_type, mul_sum, sum_filter]
  exact congrArg₂ (· + ·) (sum_congr rfl fun U _ => mul_comm ..) (sum_congr rfl fun X _ => by simp only [weight, scaleOf]; split_ifs <;> simp)

/-- Each entry is at least as wide as σ. -/
theorem one_le_scaleOf (F : Fit G κ ℓ) (j : Entry G) : 1 ≤ scaleOf j := by
  obtain ⟨-, -, γ, h, -⟩ := F.widths
  have v := F.sizes.2.2
  have pos (k) (hk : k ∈ G.sizes) : (0 : ℝ) ≤ (holders G).choose k / G.v k := div_nonneg (Nat.cast_nonneg _) (v k hk).2.2.le
  rcases j with U | X
  · exact (div_le_one γ).1 ((le_add_of_nonneg_right (sum_nonneg pos)).trans h)
  · have c : (1 : ℝ) ≤ (holders G).choose #X.1 := by
      exact_mod_cast Nat.choose_pos ((v _ X.2).2.1.trans (Nat.le_succ _))
    exact c.trans ((div_le_one (v _ X.2).2.2).1 ((single_le_sum pos X.2).trans ((le_add_of_nonneg_left (by positivity)).trans h)))

theorem entry_le (F : Fit G κ ℓ) (i : Party G) (S : Signers G) (j : Entry G) : weight i S j ^ 2 * scaleOf j ≤ restVar i S :=
  (restVar_eq i S).symm ▸ single_le_sum (f := fun j => weight i S j ^ 2 * scaleOf j)
    (fun j _ => mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_scaleOf F j))) (mem_univ j)

theorem card_entry : Fintype.card (Entry G) ≤ 2 * 2 ^ G.N := by
  have e : Fintype.card (Finset (Party G)) = 2 ^ G.N := by rw [Fintype.card_finset, Fintype.card_fin]
  rw [Fintype.card_sum, two_mul, ← e]
  exact add_le_add (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)

/-- The pairs of a holder and a signer set that holds it. -/
def pairs (G : Sharing) : Finset (Party G × Signers G) := {x | x.1 ∉ G.C.1 ∧ x.1 ∈ x.2.1}

theorem card_pairs (F : Fit G κ ℓ) : #(pairs G) ≤ 2 ^ ℓ := by
  obtain ⟨T, N, -⟩ := F.sizes
  refine le_trans ?_ F.levels.1
  have h : #(G.C.1ᶜ) = holders G := by rw [card_compl, G.C.2, Fintype.card_fin, holders]; omega
  rw [← h, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun x hx => mem_compl.2 (mem_filter.1 hx).2.1) _ fun i _ => ?_
  rw [show G.N - 1 = #(univ.erase i) by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin], ← card_powersetCard]
  refine card_le_card_of_injOn (fun x => x.2.1.erase i) (fun x hx => ?_) fun x hx y hy e => ?_
  · obtain ⟨a, ex⟩ := mem_filter.1 hx
    exact mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), (card_erase_of_mem (ex ▸ (mem_filter.1 a).2.2)).trans (by rw [x.2.2])⟩
  · obtain ⟨a, ex⟩ := mem_filter.1 hx
    obtain ⟨b, ey⟩ := mem_filter.1 hy
    refine Prod.ext (ex.trans ey.symm) (Subtype.ext ?_)
    rw [← insert_erase (ex ▸ (mem_filter.1 a).2.2 : i ∈ x.2.1), ← insert_erase (ey ▸ (mem_filter.1 b).2.2 : i ∈ y.2.1)]
    exact congrArg _ e
end RimeCapped.Levers.Any.Check
