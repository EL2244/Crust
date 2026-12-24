import OracleSearch
/-! Lemma F2, and Theorem 4(a) once the proofs have fixed each party's value, pads and masks. -/
open Finset Counting
namespace TwoFlowBalance
set_option exponentiation.threshold 800

abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-! ## Lemma F2 -/
/-- Part (a), for any family of additive maps M such that M ω is uniform for each ω ≠ 0 -/
theorem binding {Ω : Type} [Finite Ω] (M : Ω → Bits 180 →+ Bits 768)
    (hM : ∀ ω ≠ 0, ∀ c, prob (fun m => M m ω = c) ≤ 1 / 2 ^ 768) (G : Bits 128 → Bits 192 → Bits 768) :
    prob (fun m => ∃ α s s' ω ω', ω ≠ ω' ∧ G s α + M m ω = G s' α + M m ω') ≤ 1 / 2 ^ 140 := by
  classical
  let S : Finset (Bits 192 × Bits 128 × Bits 128 × Bits 180) := univ ×ˢ univ ×ˢ univ ×ˢ univ.erase 0
  calc _ ≤ prob fun m => ∃ z ∈ S, M m z.2.2.2 = G z.2.2.1 z.1 - G z.2.1 z.1 := prob_mono fun m ⟨α, s, s', ω, ω', h, e⟩ =>
        ⟨(α, s, s', ω - ω'), by simp [S, sub_ne_zero.2 h], (map_sub ..).trans (sub_eq_sub_iff_add_eq_add.2 ((add_comm ..).trans e))⟩
    _ ≤ ∑ _z ∈ S, (1 / 2 ^ 768 : ℝ) := (prob_union _ _).trans (sum_le_sum fun z hz => by
        simp only [S, mem_product, mem_univ, true_and, mem_erase, and_true] at hz
        exact hM z.2.2.2 hz (G z.2.2.1 z.1 - G z.2.1 z.1))
    _ ≤ (2 ^ 192 * (2 ^ 128 * (2 ^ 128 * 2 ^ 180)) : ℕ) * (1 / 2 ^ 768 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; gcongr
        simp only [S, card_product, card_univ, Fintype.card_pi, ZMod.card, prod_const, Fintype.card_fin]
        gcongr; exact card_erase_le.trans (by simp)
    _ = _ := by norm_num

/-- a uniform matrix is such a family -/
theorem matrix_uniform (ω : Bits 180) (h : ω ≠ 0) (c : Bits 768) :
    prob (fun M : Matrix (Fin 768) (Fin 180) (ZMod 2) => M.mulVec ω = c) ≤ 1 / 2 ^ 768 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  let f : Bits 180 →ₗ[ZMod 2] ZMod 2 := (dotProductBilin (ZMod 2) (ZMod 2)).flip ω
  have hf : Function.Surjective f := fun y => ⟨Pi.single j (y / ω j), by simp [f, div_mul_cancel₀ y hj]⟩
  have := prob_rows f 768 c (c := 2) two_pos (by rw [LinearMap.range_eq_top.2 hf]; simp)
  exact (prob_mono fun M e i => congrFun e i).trans (by exact_mod_cast this)

/-- Part (a) for a uniform matrix -/
theorem binding_matrix (G : Bits 128 → Bits 192 → Bits 768) :
    prob (fun M : Matrix (Fin 768) (Fin 180) (ZMod 2) =>
      ∃ α s s' ω ω', ω ≠ ω' ∧ G s α + M.mulVec ω = G s' α + M.mulVec ω') ≤ 1 / 2 ^ 140 :=
  binding (fun M : Matrix (Fin 768) (Fin 180) (ZMod 2) => M.mulVecLin.toAddMonoidHom) matrix_uniform G

/-- Part (b) -/
theorem no_opening (M : Bits 180 → Bits 768) (G : Bits 128 → Bits 768) :
    prob (fun c => ∃ s ω, c = G s + M ω) ≤ 1 / 2 ^ 460 := by
  have : Nat.card {c // ∃ s ω, c = G s + M ω} ≤ Nat.card (Bits 128 × Bits 180) :=
    Nat.card_le_card_of_surjective (fun z => ⟨G z.1 + M z.2, _, _, rfl⟩) fun ⟨_, s, ω, e⟩ => ⟨(s, ω), Subtype.ext e.symm⟩
  simp only [Nat.card_prod, Nat.card_pi, Nat.card_zmod, prod_const, card_univ, Fintype.card_fin] at this
  rw [prob, Nat.card_pi]
  simp only [Nat.card_zmod, prod_const, card_univ, Fintype.card_fin]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.2 this) (by positivity)).trans (by norm_num)

/-! ## One edge, and the sum -/
section
variable {W F R : Type*} [AddCommGroup W] [Field F] [CharP F 2] [AddCommGroup R]

/-- the tag check in rearranged form -/
theorem tag_iff (ι : W →+ F) (p p' s : W) (ν ν' N x : F) :
    (ν + x * ι p) + (ν' + x * ι p') = N + x * ι s ↔ (ν + ν' + N) + x * ι (p + p' + s) = 0 := by
  have h2 : (2 : F) = 0 := CharP.ofNat_eq_zero F 2
  simp only [map_add]
  constructor
  · intro h; linear_combination h + (N + x * ι s) * h2
  · intro h; linear_combination h - (N + x * ι s) * h2

theorem add_self_W (ι : W →+ F) (hι : Function.Injective ι) (w : W) : w + w = 0 := by
  apply hι; rw [map_add, map_zero]; exact CharTwo.add_self_eq_zero _

/-- the unique bad challenge, a function of data fixed before x is drawn -/
noncomputable def bad (ι : W →+ F) (p p' s : W) (ν ν' N : F) : F := (ν + ν' + N) / ι (p + p' + s)

theorem one_bad_x (ι : W →+ F) (hι : Function.Injective ι) (p p' s : W) (ν ν' N x : F)
    (hs : s ≠ p + p') :
    (ν + x * ι p) + (ν' + x * ι p') = N + x * ι s ↔ x = bad ι p p' s ν ν' N := by
  have h2 : (2 : F) = 0 := CharP.ofNat_eq_zero F 2
  have hne : ι (p + p' + s) ≠ 0 := by
    intro h; apply hs
    have h0 : p + p' + s = 0 := hι (by rw [h, map_zero])
    have := add_self_W ι hι s
    rw [← this] at h0; exact (add_right_cancel h0).symm
  rw [tag_iff, bad, eq_div_iff hne]
  constructor
  · intro h; linear_combination h - (ν + ν' + N) * h2
  · intro h; linear_combination h + (ν + ν' + N) * h2

variable {k : ℕ}
/-- z_i = v_i + Σ_{j>i} p_ij − Σ_{j<i} (p_ij xor s_{ji}); edge {j<i} data is indexed (j,i). -/
def z (enc : W → R) (v : Fin k → R) (p s : Fin k → Fin k → W) (i : Fin k) : R :=
  v i + ∑ j with i < j, enc (p i j) - ∑ j with j < i, enc (p i j + s j i)

theorem sum_identity (hW : ∀ w : W, w + w = 0) (enc : W → R) (v : Fin k → R)
    (p s : Fin k → Fin k → W) (hs : ∀ i j, i < j → s i j = p i j + p j i) :
    ∑ i, z enc v p s i = ∑ i, v i := by
  have h : ∀ i : Fin k, ∑ j with j < i, enc (p i j + s j i) = ∑ j with j < i, enc (p j i) := by
    intro i; refine sum_congr rfl fun j hj => ?_
    rw [hs j i (by simpa using hj), add_comm (p j i), ← add_assoc, hW, zero_add]
  simp only [z, h, sum_sub_distrib, sum_add_distrib, sum_filter]
  rw [sum_comm (f := fun i j : Fin k => if j < i then enc (p j i) else 0)]
  simp

end

/-! ## Theorem 4(a) -/
/-- 𝔽 = GF(2^128) -/
abbrev 𝔽 := GaloisField 2 128
/-- a 64-bit word as an element of 𝔽, in the basis b -/
noncomputable def ι (b : Module.Basis (Fin 128) (ZMod 2) 𝔽) : Bits 64 →+ 𝔽 :=
  (b.equivFun.symm.toLinearMap ∘ₗ Function.ExtendByZero.linearMap (ZMod 2) (Fin.castLE (by norm_num))).toAddMonoidHom
/-- a 64-bit word as an integer modulo 2^64 -/
def int (p : Bits 64) : ZMod (2 ^ 64) := ∑ i, (p i).val * 2 ^ (i : ℕ)

theorem ι_injective (b) : Function.Injective (ι b) :=
  b.equivFun.symm.injective.comp (Function.extend_injective (Fin.castLE_injective _) _)

/-- the values, pads and masks of a roster of k parties, within the ranges of A.3 and F.3 -/
structure Roster where
  (k : ℕ) (v : Fin k → ℤ) (p : Fin k → Fin k → Bits 64) (ν : Fin k → Fin k → 𝔽)
  (size : k ≤ 2 ^ 12) (range : ∀ i, -2 ^ 51 ≤ v i ∧ v i < 2 ^ 51)

/-- the checks of Ver on the edges and on the sum, with y_ij = ν_ij + x p_ij and z_i as in step 2 of the answer -/
structure Checks (b) (r : Roster) (V : ℤ) (s : Fin r.k → Fin r.k → Bits 64) (N x : Fin r.k → Fin r.k → 𝔽) : Prop where
  edge : ∀ i j, i < j → (r.ν i j + x i j * ι b (r.p i j)) + (r.ν j i + x i j * ι b (r.p j i)) = N i j + x i j * ι b (s i j)
  total : ∑ i, z int (fun i => (r.v i : ZMod (2 ^ 64))) r.p s i = V

/-- those checks, and the range check on V -/
structure Accepts (b) (r : Roster) (V : ℤ) (s N x) : Prop extends Checks b r V s N x where
  range : -2 ^ 63 ≤ V ∧ V < 2 ^ 63

theorem Roster.sum_range (r : Roster) : -2 ^ 63 ≤ ∑ i, r.v i ∧ ∑ i, r.v i < 2 ^ 63 := by
  have h1 : _ ≤ ∑ i, r.v i := card_nsmul_le_sum univ _ _ fun i _ => (r.range i).1
  have h2 : ∑ i, r.v i ≤ _ := sum_le_card_nsmul univ _ (2 ^ 51 - 1) fun i _ => Int.le_sub_one_of_lt (r.range i).2
  have hk : (r.k : ℤ) ≤ 2 ^ 12 := by exact_mod_cast r.size
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  omega

/-- The deterministic part: a wrong total passes only if some edge has a false s and x is its one bad point. -/
theorem balance_core {b r V s N x} (h : Accepts b r V s N x) (hne : ∑ i, r.v i ≠ V) :
    ∃ i j, i < j ∧ s i j ≠ r.p i j + r.p j i ∧
      x i j = bad (ι b) (r.p i j) (r.p j i) (s i j) (r.ν i j) (r.ν j i) (N i j) := by
  by_contra hc
  have hs : ∀ i j, i < j → s i j = r.p i j + r.p j i := by
    intro i j hij; by_contra e
    exact hc ⟨i, j, hij, e, (one_bad_x _ (ι_injective b) _ _ _ _ _ _ _ e).1 (h.edge i j hij)⟩
  have ht := h.total
  rw [sum_identity (add_self_W _ (ι_injective b)) int _ _ s hs] at ht
  have h0 : ((∑ i, r.v i - V : ℤ) : ZMod (2 ^ 64)) = 0 := by push_cast; rw [ht, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hne (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h0 (by have := r.sum_range; have := h.range; rw [abs_lt]; omega)))

/-- an input (lab, i, j, s, N') of the oracle -/
abbrev Query {Lab : Type} (ros : Lab → Roster) := Σ l, Fin (ros l).k × Fin (ros l).k × Bits 64 × 𝔽
/-- a label with V and the pairs (s, N') -/
abbrev Close {Lab : Type} (ros : Lab → Roster) :=
  Σ l, ℤ × (Fin (ros l).k → Fin (ros l).k → Bits 64) × (Fin (ros l).k → Fin (ros l).k → 𝔽)

/-- Ver accepts a wrong total, with the challenges drawn from H -/
def Wins (b : Module.Basis (Fin 128) (ZMod 2) 𝔽) {Lab : Type} {ros : Lab → Roster} (H : Query ros → 𝔽) : Close ros → Prop
  | ⟨l, V, s, N⟩ => Accepts b (ros l) V s N (fun i j => H ⟨l, i, j, s i j, N i j⟩) ∧ ∑ i, (ros l).v i ≠ V

/-- The term Q 2^-128. Each label names one roster of at most K parties. The adversary makes q queries to a uniform H,
and Ver makes one for each edge. -/
theorem balance (b) {Lab : Type} [Finite Lab] (ros : Lab → Roster) {K q : ℕ} (hK : ∀ l, (ros l).k ≤ K)
    (A : Alg (Query ros) 𝔽 (Close ros) q) :
    prob (fun H => Wins b H (A.run H)) ≤ (q + K.choose 2) / 2 ^ 128 := by
  classical
  have := Fintype.ofFinite Lab
  have := Fintype.ofFinite 𝔽
  have hc : (Fintype.card 𝔽 : ℝ) = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 128 (by norm_num)]; norm_num
  rw [← hc]
  refine (prob_mono fun H h => ?_).trans (search (fun (y : Query ros) x => x = bad (ι b) ((ros y.1).p y.2.1 y.2.2.1)
      ((ros y.1).p y.2.2.1 y.2.1) y.2.2.2.1 ((ros y.1).ν y.2.1 y.2.2.1) ((ros y.1).ν y.2.2.1 y.2.1) y.2.2.2.2)
    (fun o : Close ros => ((univ ×ˢ univ).filter fun e => e.1 < e.2).image
      fun e => ⟨o.1, e.1, e.2, o.2.2.1 e.1 e.2, o.2.2.2 e.1 e.2⟩)
    (fun _ _ _ h h' => h.trans h'.symm) (fun o => ?_) A)
  · obtain ⟨i, j, hij, -, e⟩ := balance_core h.1 h.2
    exact ⟨_, mem_image.2 ⟨(i, j), by simpa using hij, rfl⟩, e⟩
  · refine card_image_le.trans ?_
    rw [card_product_filter_lt]; exact Nat.choose_le_choose 2 (by simpa using hK o.1)

instance : Finite Roster := by
  let f : Roster → Σ k : Fin (2 ^ 12 + 1), (Fin k → Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) × (Fin k → Fin k → Bits 64) × (Fin k → Fin k → 𝔽) :=
    fun r => ⟨⟨r.k, Nat.lt_succ_of_le r.size⟩, fun i => ⟨r.v i, r.range i⟩, r.p, r.ν⟩
  refine Finite.of_injective f ?_
  rintro ⟨k, v, p, ν, _, _⟩ ⟨k', v', p', ν', _, _⟩ e
  obtain rfl : k = k' := congrArg (·.1.1) e
  simp only [f, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at e
  obtain ⟨e, rfl, rfl⟩ := e
  obtain rfl : v = v' := funext fun i => congrArg Subtype.val (congrFun e i)
  rfl

/-- With the rosters themselves as labels, the adversary picks any roster as it goes. -/
theorem balance_any (b) {q : ℕ} (A : Alg (Query id) 𝔽 (Close id) q) :
    prob (fun H => Wins b H (A.run H)) ≤ (q + (2 ^ 12).choose 2) / 2 ^ 128 := balance b id (fun r => r.size) A

/-- An honest close is accepted at every challenge. -/
theorem honest (b) (r : Roster) (x) :
    Accepts b r (∑ i, r.v i) (fun i j => r.p i j + r.p j i) (fun i j => r.ν i j + r.ν j i) x :=
  ⟨⟨fun i j _ => by rw [map_add]; ring,
    by rw [sum_identity (add_self_W _ (ι_injective b)) int _ _ _ fun _ _ _ => rfl]; simp⟩, r.sum_range⟩

/-- Rosters of 2^12 parties reach both ends of the range of values. -/
theorem largest : ∀ v ∈ [-2 ^ 51, 2 ^ 51 - 1], ∃ r : Roster, r.k = 2 ^ 12 ∧ ∀ i, r.v i = v := fun v hv =>
  ⟨⟨2 ^ 12, fun _ => v, 0, 0, le_rfl, fun _ => by simp at hv; omega⟩, rfl, fun _ => rfl⟩

/-- Without the range check, an honest close also passes with 2^64 added to its total. -/
theorem range_needed (b) (r : Roster) (x) :
    Checks b r (∑ i, r.v i + 2 ^ 64) (fun i j => r.p i j + r.p j i) (fun i j => r.ν i j + r.ν j i) x :=
  ⟨(honest b r x).edge, by rw [(honest b r x).total, Int.cast_add,
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ 64) _).2 (by norm_num), add_zero]⟩

/-- two parties whose values, pads and masks are zero -/
noncomputable abbrev two : Roster := ⟨2, fun _ => 0, fun _ _ => 0, fun _ _ => 0, by norm_num, by norm_num⟩

/-- A challenge that is known before N' is chosen lets two parties with value 0 close at V = -1. -/
theorem known_challenge (b) (x : 𝔽) :
    Accepts b two (-1) (fun _ _ => Pi.single 0 1)
      (fun _ _ => x * ι b (Pi.single 0 1)) fun _ _ => x :=
  ⟨⟨fun i j _ => by simp [CharTwo.add_self_eq_zero], by
    simp [two, z, int, Fin.sum_univ_two, sum_filter, Pi.single_apply, apply_ite ZMod.val, filter_eq']; rfl⟩, by norm_num⟩

/-- So an adversary with no query wins the game of `balance` with probability 2^-128. -/
theorem guess (b) : ∃ o : Close fun _ : Unit => two, prob (fun H => Wins b H o) = 1 / 2 ^ 128 := by
  classical
  have := Fintype.ofFinite 𝔽
  have hc : (Fintype.card 𝔽 : ℝ) = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 128 (by norm_num)]; norm_num
  refine ⟨⟨(), -1, fun _ _ => Pi.single 0 1, fun _ _ => 0⟩, ?_⟩
  rw [← hc, ← prob_at (X := Query fun _ : Unit => two) ⟨(), 0, 1, Pi.single 0 1, 0⟩ 0]
  congr 1; ext H
  refine ⟨fun h => ?_, fun h => ⟨⟨⟨fun i j hij => ?_, (known_challenge b 0).total⟩, by norm_num⟩, by simp [two]⟩⟩
  · have := h.1.edge 0 1 (by decide)
    have h1 : ι b (Pi.single 0 1) ≠ 0 := by rw [Ne, map_eq_zero_iff _ (ι_injective b)]; simp
    simpa [two, h1] using this
  · obtain ⟨rfl, rfl⟩ := (show ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 by decide) i j hij
    simp [two, h]
end TwoFlowBalance
#print axioms TwoFlowBalance.binding
#print axioms TwoFlowBalance.binding_matrix
#print axioms TwoFlowBalance.no_opening
#print axioms TwoFlowBalance.balance_core
#print axioms TwoFlowBalance.balance
#print axioms TwoFlowBalance.balance_any
#print axioms TwoFlowBalance.honest
#print axioms TwoFlowBalance.largest
#print axioms TwoFlowBalance.guess
#print axioms TwoFlowBalance.known_challenge
#print axioms TwoFlowBalance.range_needed
