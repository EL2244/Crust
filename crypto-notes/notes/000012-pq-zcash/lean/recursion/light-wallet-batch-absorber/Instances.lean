import WalletProof
import UniformStrata

/-! The hypotheses of the wallet proof and of Theorem 8, met over GF(2^128) at the page's sizes. -/
open Finset Polynomial Classical

abbrev F128 := GaloisField 2 128
noncomputable instance : Fintype F128 := Fintype.ofFinite _
theorem card_F128 : Fintype.card F128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact ThreeRoundLeaf.field_instance

/-- n distinct points of the field -/
theorem points (L : Type) [Fintype L] (h : Fintype.card L ≤ 2 ^ 128) : ∃ pt : L → F128, Function.Injective pt :=
  let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (card_F128 ▸ h : _ ≤ Fintype.card F128)
  ⟨e, e.2⟩

namespace ThreeRoundLeaf
open GateProtocolRounds ColumnLeafSteps

/-- An input cell (false) and an output cell (true) for each gate. The 32 copies read the same cells. -/
abbrev GateCell := (Fin 10 × Fin 64) × Bool

/-- M0 in the first of 32 slots, M1 in the last, and 24 rows after M0 -/
def slot26 : Bool ⊕ Fin 24 ↪ Tm 5 :=
  ⟨fun r i => Nat.testBit (r.elim (fun b => if b then 31 else 0) fun k => k + 1) (4 - i), by decide⟩

/-- 26 rows in 32 slots, with 1,280 witness cells and 198 pads at distinct places. Every gate inverts its input, and one
glue equation ties an output of layer 0 to an input of layer 1. Under any masks and test rows, the rows whose cells are
all 1 are always accepted, and the zero rows are accepted with probability at most 2^-119. No one rule serves all valid rows. -/
theorem wallet_closed : ∃ (bs : Module.Basis (Tm 7) (ZMod 2) F128)
    (ρ : Rel F128 GateCell (Tm 7) (Fin 10) (Fin 64) (Fin 32) Unit Unit Unit)
    (Λ : Layout F128 (Fin 10) (Fin 64) (Fin 32) (Option (Fin 64) ⊕ Unit) Unit Unit (Fin 8) 7) (G : Λ.Good ρ bs) (U : Rule ρ Λ 7)
    (pos : GateCell ⊕ PadIx (Tm 7) (Fin 32) (Fin 8) 7 7 ↪ Fin 24 × Fin 64) (Pall : Finset F128) (hM : Pall.card = 512),
    (∀ w, ρ.Valid bs w ↔ (∀ g, w (g, true) = (w (g, false))⁻¹) ∧ w ((0, 0), true) * w ((1, 0), false) = 1) ∧
    (∀ b, slot26 (.inl b) = fun _ => b) ∧
    let H := wallet pos U bs G slot26 Pall hM 0 fun _ => True
    (∀ (M : Bool → F128[X]) (μ : Fin 4 → F128[X]), (∀ b, (M b).natDegree ≤ 115) → (∀ h, (μ h).natDegree ≤ 115) →
      (∃ b e, H.accept () (ColumnLeafIOP.cols (Sum.elim M fun _ => ∑ j : Fin 64, X ^ (52 + j : ℕ)) μ) b e = 1) ∧
      ∀ b e, H.accept () (ColumnLeafIOP.cols (Sum.elim M 0) μ) b e ≤ 1 / 2 ^ 119) ∧
    ∀ γ, ∃ f θ, (∀ r, (f r).natDegree ≤ 115) ∧ H.Rel () f ∧ ¬ H.chk () γ θ (∑ r, H.om () γ θ r • f r) := by
  obtain ⟨bs, h⟩ := benchmark_layout (Cell := GateCell) (A := Unit) (E := Unit) (T := Unit) (by simp)
  choose x q1 q2 l1 l2 hg using fun (g : Fin 10 × Fin 64) =>
    inversion_forms (Cell := GateCell) bs (.proj (g, false)) (.proj (g, true)) 0
  obtain ⟨a, ha⟩ := linear_is_form (Cell := GateCell) bs (.proj ((0, 0), true))
  obtain ⟨b, hb⟩ := linear_is_form (Cell := GateCell) bs (.proj ((1, 0), false))
  have ep : ∀ (w : GateCell → F128) (c : MvPolynomial Unit F128) φ,
      evP bs w (fun o => c * MvPolynomial.C (φ o)) = c * MvPolynomial.C (ev bs w φ) := fun w c φ => by
    simp only [evP, ev, ip, map_sum, map_mul, mul_sum, mul_assoc]
  let ρ : Rel F128 GateCell (Tm 7) (Fin 10) (Fin 64) (Fin 32) Unit Unit Unit :=
    ⟨fun g _ => x g, fun g _ => q1 g, fun g _ => q2 g, fun g _ => l1 g, fun g _ => l2 g, id,
      fun _ o => .X () * .C (a o), fun _ o => 1 * .C (b o), fun _ o => .X () * .C ((Pi.single none 1 : Form GateCell (Tm 7) _) o)⟩
  have gl : ∀ w e, ρ.glue bs w e = .X () * .C (w ((0, 0), true) * w ((1, 0), false) + 1) := fun w e => by
    have k : ev bs w (Pi.single none 1) = 1 := by simp [ev_split]
    simp only [Rel.glue, ρ, ep, ha, hb, k, id, filter_true, univ_unique,
      sum_singleton, LinearMap.proj_apply, map_add, map_mul]
    ring
  obtain ⟨Λ, G⟩ := h ρ fun w e => by
    rw [gl]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]; omega)
  have v : ∀ w, ρ.Valid bs w ↔ (∀ g, w (g, true) = (w (g, false))⁻¹) ∧ w ((0, 0), true) * w ((1, 0), false) = 1 := fun w => by
    refine and_congr ⟨fun h g => by simpa using (hg g w).1 (h 0 g), fun h j g => (hg g w).2 (by simpa using h g)⟩ ?_
    simp only [gl, mul_eq_zero, MvPolynomial.X_ne_zero, MvPolynomial.C_eq_zero, false_or, forall_const, CharTwo.add_eq_zero]
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le (α := GateCell ⊕ PadIx (Tm 7) (Fin 32) (Fin 8) 7 7)
    (β := Fin 24 × Fin 64) (by simp)
  obtain ⟨Pall, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset F128)) (n := 512) (by rw [card_univ, card_F128]; norm_num)
  have one : ∀ j, cells (∑ j : Fin 64, X ^ (52 + j : ℕ) : F128[X]) j = 1 := fun j => by
    simp [cells, coeff_X_pow, Fin.val_inj]
  have d1 : ∀ M : Bool → F128[X], (∀ b, (M b).natDegree ≤ 115) → ∀ r : Bool ⊕ Fin 24,
      (Sum.elim M (fun _ => ∑ j : Fin 64, X ^ (52 + j : ℕ)) r).natDegree ≤ 115 := by
    rintro M hm (r | r)
    · exact hm r
    · exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_X_pow_le _).trans (by omega)
  have yes : ∀ M : Bool → F128[X],
      ρ.Valid bs (wit pos fun r => cells (Sum.elim M (fun _ => ∑ j : Fin 64, X ^ (52 + j : ℕ)) r)) :=
    fun M => (v _).2 (by simp [wit, at', one])
  have no : ∀ M : Bool → F128[X], ¬ ρ.Valid bs (wit pos fun r => cells (Sum.elim M 0 r)) :=
    fun M hv => by simpa [wit, at', cells] using ((v _).1 hv).2
  refine ⟨bs, ρ, Λ, G, fullRule, pos, Pall, hM, v, by decide, fun M μ hm hμ => ⟨?_, fun b e => ?_⟩, fun γ => ?_⟩
  · obtain ⟨γ, k⟩ := wallet_complete pos fullRule bs G slot26 Pall hM 0 (fun _ => True) _ μ (d1 M hm) hμ (yes M)
    exact ⟨_, _, ColumnLeafIOP.accept_one _ fun c1 c2 c3 => k c1 c2 c3 trivial (funext fun i => i.elim0)⟩
  · refine wallet_sound pos fullRule bs G slot26 Pall hM 0 _ card_F128 (by simp) (by simp) (by norm_num) _ b e fun f hf hA => ?_
    rw [ColumnLeafIOP.Agrees.eq _ (by rintro (r | r); exacts [hm r, by simp]) hf hA]
    exact no M
  · by_contra hc
    obtain ⟨k1, k2⟩ := wallet_masks pos fullRule bs G slot26 Pall hM 0 fun _ => True
    have k := messages_needed (wallet pos fullRule bs G slot26 Pall hM 0 fun _ => True) () γ (.inl false)
      (fun f p => k1 f _ fun r => by simp) (k2 (by decide) γ)
      (fun f hf hr θ => by_contra fun hn => hc ⟨f, θ, hf, hr, hn⟩) _ (Sum.elim 0 0) (d1 0 (by simp))
      (by rintro (r | r) <;> simp) (yes 0) (no 0)
    have := k.trans (wallet_error pos fullRule bs G slot26 Pall hM 0 (fun _ => True) card_F128 (by simp) (by norm_num)).2
    norm_num at this
end ThreeRoundLeaf

namespace LeafLowerBound
/-- Theorem 8(a) at (N, k, t) = (512, 64, 52): the forgery passes with probability at least
(1 - 2^-128) C(115,52)/C(512,52), and no false claim passes with more than C(115,52)/C(512,52). -/
theorem any_closed : ∃ (pt : Fin 512 → F128) (M : LeafScheme (rsπ F128 52 64) (rsℓ 52 64 pt) (Fin 64 → F128)
      (powersetCard 52 (univ : Finset (Fin 512))) (degreeLT F128 (52 + 64))),
    M.Gen (1 / 2 ^ 128) ∧ (∀ τ, (M.T τ).card = 52) ∧
    ∃ δ, ∀ r v, ((Nat.choose 115 52 : ℝ) / Nat.choose 512 52) * (1 - 1 / 2 ^ 128) ≤ M.win δ r v ∧
      ((∀ o, v o ≠ M.om o (rsπ F128 52 64 (r o))) → M.win δ r v ≤ (Nat.choose 115 52 : ℝ) / Nat.choose 512 52) := by
  obtain ⟨pt, hpt⟩ := points (Fin 512) (by simp)
  obtain ⟨g, c, u⟩ := rs_tight 52 64 pt hpt (by simp)
  rw [card_F128, Nat.cast_pow, Nat.cast_ofNat] at g
  obtain ⟨δ, l⟩ := claim_forgery_any _ _ g 64 52 (by simp) (by norm_num) c
  simp only [Fintype.card_fin, Nat.reduceAdd, Nat.reduceSub, show min 512 115 = 115 from rfl] at l u
  exact ⟨pt, _, g, c, δ, fun r v => ⟨l r v, fun hv => (u r v hv).2 δ⟩⟩

section
variable {Sd Hd : Type} [Fintype Sd] [Fintype Hd] [DecidableEq Sd] [DecidableEq Hd] {pt : Sd ⊕ Hd → F128}
  (hpt : Function.Injective pt) (hS : Fintype.card Sd = 64) (hH : Fintype.card Hd = 320)

omit [DecidableEq Sd] [DecidableEq Hd] in
theorem opened (τ : strata Sd Hd 11 52) : τ.1.1.card = 11 ∧ τ.1.2.card = 52 :=
  ⟨(mem_powersetCard.1 (mem_product.1 τ.2).1).2, (mem_powersetCard.1 (mem_product.1 τ.2).2).2⟩

/-- rows of degree below 128 with 64 seeded and 320 hashed leaves, of which 11 and 52 are opened uniformly -/
noncomputable def seeded : LeafScheme (rsπ F128 64 64) (rsℓ 64 64 pt) (Fin 64 → F128) (strata Sd Hd 11 52)
    (degreeLT F128 (64 + 64)) :=
  inst _ _ (fun _ => 1 / (strata Sd Hd 11 52).card) (fun _ => by positivity)
    (by
      have : (strata Sd Hd 11 52).Nonempty :=
        .product (powersetCard_nonempty.2 (by simp [hS])) (powersetCard_nonempty.2 (by simp [hH]))
      simp [this.ne_empty])
    (fun τ => τ.1.1.disjSum τ.1.2) fun τ =>
      rs_priv 64 64 pt hpt _ (by rw [card_disjSum, (opened τ).1, (opened τ).2]; norm_num)

theorem seeded_opens : (∀ τ, ((seeded hpt hS hH).T τ).toLeft.card = 11) ∧
    ∀ τ, ((seeded hpt hS hH).T τ).toRight.card = 52 :=
  ⟨fun τ => (congrArg card toLeft_disjSum).trans (opened τ).1,
    fun τ => (congrArg card toRight_disjSum).trans (opened τ).2⟩

theorem seeded_count : ∀ x ≤ 64, Nat.choose 53 x * Nat.choose (min 320 (127 + x - 64)) 52 * 2 ^ 119 ≤
    Nat.choose 64 x * Nat.choose 320 52 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- whatever message the prover sends, a false claim passes with probability at most 2^-119 -/
theorem seeded_sound (r y : (Fin 64 → F128) → degreeLT F128 (64 + 64)) (v : (Fin 64 → F128) → F128)
    (hv : ∀ o, v o ≠ (seeded hpt hS hH).om o (rsπ F128 64 64 (r o))) :
    (∑ o, ∑ τ, if (seeded hpt hS hH).V o τ (v o) (fun l => rsℓ 64 64 pt l (r o)) (y o)
      then (seeded hpt hS hH).q o * (seeded hpt hS hH).p τ else 0) ≤ 1 / 2 ^ 119 := by
  set M := seeded hpt hS hH
  refine (sum_le_sum (g := fun o => M.q o * (1 / 2 ^ 119)) fun o _ => ?_).trans (by rw [← sum_mul, M.q1, one_mul])
  have q0 := M.q0 o
  by_cases hy : y o = r o
  · rw [sum_eq_zero fun τ _ => if_neg fun h => hv o (by rw [← hy]; exact h.1.symm)]
    positivity
  obtain ⟨x, hx, h⟩ := rs_upper pt hpt (r o).1 (y o).1 (fun e => hy (Subtype.ext e).symm) (64 + 64) 11 52
    (mem_degreeLT.1 (r o).2) (mem_degreeLT.1 (y o).2) (by omega) (by omega)
  simp only [hS, hH, Nat.reduceAdd, Nat.reduceSub] at hx h
  have p : ∀ {n k : ℕ}, k ≤ n → (0 : ℝ) < n.choose k := fun h => Nat.cast_pos.2 (Nat.choose_pos h)
  replace h := h.trans ((div_le_div_iff₀ (mul_pos (p hx) (p (by omega))) (by positivity : (0 : ℝ) < 2 ^ 119)).2
    (by rw [one_mul]; exact_mod_cast seeded_count x hx))
  rw [← sum_filter]
  change ∑ _τ ∈ _, M.q o * (1 / ((strata Sd Hd 11 52).card : ℝ)) ≤ _
  rw [sum_const, nsmul_eq_mul, mul_left_comm, mul_one_div]
  refine mul_le_mul_of_nonneg_left (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)) h) q0
  refine card_le_card_of_injOn (fun τ => τ.1) (fun τ hτ => ?_) Subtype.val_injective.injOn
  exact mem_coe.2 (mem_filter.2 ⟨τ.2, (mem_filter.1 (mem_coe.1 hτ)).2.2⟩)
end

/-- Theorem 8(b) at m = k = 64 and (n_h, t_s, t_h) = (320, 11, 52): the hypotheses hold together, the bound is
positive for every x ≤ 52, and no false claim passes with more than 2^-119. -/
theorem strata_closed : ∃ (pt : Fin 64 ⊕ Fin 320 → F128) (M : LeafScheme (rsπ F128 64 64) (rsℓ 64 64 pt)
      (Fin 64 → F128) (strata (Fin 64) (Fin 320) 11 52) (degreeLT F128 (64 + 64))),
    Seeded (rsπ F128 64 64) (rsℓ 64 64 pt) ∧ M.Gen (1 / 2 ^ 128) ∧ Module.finrank F128 (Fin 64 → F128) = 64 ∧
    (∀ τ, (M.T τ).toLeft.card = 11) ∧ (∀ τ, (M.T τ).toRight.card = 52) ∧
    (∀ x ≤ 52, 0 < bnd 64 320 64 11 52 x * (1 - 1 / 2 ^ 128) ∧
      ∃ δ, ∀ r v, bnd 64 320 64 11 52 x * (1 - 1 / 2 ^ 128) ≤ M.win δ r v) ∧
    ∀ δ r v, (∀ o, v o ≠ M.om o (rsπ F128 64 64 (r o))) → M.win δ r v ≤ 1 / 2 ^ 119 := by
  obtain ⟨pt, hpt⟩ := points (Fin 64 ⊕ Fin 320) (by simp)
  have s := rs_seeded 64 64 pt hpt (by simp)
  have hS := Fintype.card_fin 64
  have hH := Fintype.card_fin 320
  have g : (seeded hpt hS hH).Gen (1 / Fintype.card F128) := inst_gen _ _ _ _ _ _ _
  obtain ⟨l, r⟩ := seeded_opens hpt hS hH
  rw [card_F128, Nat.cast_pow, Nat.cast_ofNat] at g
  refine ⟨pt, _, s, g, by simp, l, r, fun x hx => ⟨mul_pos ?_ (by norm_num), ?_⟩,
    fun _ _ _ hv => seeded_sound hpt hS hH _ _ _ hv⟩
  · have p : ∀ {n k : ℕ}, k ≤ n → (0 : ℝ) < n.choose k := fun h => Nat.cast_pos.2 (Nat.choose_pos h)
    exact div_pos (mul_pos (p (by omega)) (p (by omega))) (mul_pos (p (by omega)) (p (by omega)))
  · have := claim_forgery s _ _ g 64 11 52 (by simp) (by norm_num) l r x
    rwa [Fintype.card_fin, Fintype.card_fin] at this
end LeafLowerBound
#print axioms ThreeRoundLeaf.wallet_closed
#print axioms LeafLowerBound.any_closed
#print axioms LeafLowerBound.strata_closed
