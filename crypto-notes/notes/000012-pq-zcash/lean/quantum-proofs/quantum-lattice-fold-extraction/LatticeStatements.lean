import LatticeFold.ShortResponses
import FoldStatements
import ViewStatements
import LatticeFold.ModuleForm
/-! An instance of the extraction theorem with a compressing lattice commitment. The protocol and its honest prover are
defined in LatticeFold/ShortResponses.lean. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

/-- Under any commitment and any digests, the computational hypotheses hold at no cost for a prover whose own outputs do
not collide: one valid message for each digest, and responses that differ by a submodule on which Com is injective. -/
theorem own_outputs_hard {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A K : Type} [Fintype A] [Fintype K] (wK : K → ℝ)
    (𝔯 : K → Run 𝕊 μ0 ε A) (S : K → Submodule 𝕊.Rg 𝕊.Zm)
    (hv : ∀ κ t d a a', (𝔯 κ).P.valid t d (((𝔯 κ).out a).2.1 t) → (𝔯 κ).P.valid t d (((𝔯 κ).out a').2.1 t) →
      ((𝔯 κ).out a).2.1 t = ((𝔯 κ).out a').2.1 t)
    (hS : ∀ κ a a', ((𝔯 κ).out a).2.2 - ((𝔯 κ).out a').2.2 ∈ S κ) (hc : ∀ κ, ∀ z ∈ S κ, (𝔯 κ).P.Com z = 0 → z = 0) :
    Hard wK 𝔯 0 0 0 0 0 := own_core wK 𝔯 S hv hS hc le_rfl le_rfl le_rfl le_rfl le_rfl

/-- The protocols latProto, one for each key, meet the hypothesis of the statements on the lattice instance. -/
theorem lattice_protocol {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q k m n t : ℕ} {c : Cyc R Rp p h f Q}
    {Ω Dg A K : Type} [Fintype Ω] [Nonempty Ω] [Fintype Dg] [Fintype A] {τ β : ℝ} (s : Seeds c Ω τ) (H L)
    (𝔯 : Keys (latSets (Rp := Rp) k n t Ω Dg) K m n t → Run ((latSets (Rp := Rp) k n t Ω Dg).lattice m n t) _ _ A)
    (hP : ∀ κ, (𝔯 κ).P = latProto s β H L κ.2) : Lattice (𝕊 := latSets (Rp := Rp) k n t Ω Dg) c 𝔯 0 τ β (rep c τ β) :=
  ⟨(openings_exist (𝕊 := latSets (Rp := Rp) 1 n t Unit Unit) c (0 : Idx m n t → R) τ β).1.choose_spec.1,
    fun κ _ => by rw [hP]; rfl, fun κ _ => by rw [hP]; rfl⟩

/-- The honest prover with no mask and columns whose coefficients are digits 0 and 1 makes one query, is always accepted and sends fixed messages, and
its responses differ by elements of the span S of its columns. The commitment is injective on S if the commitments to
the columns are linearly independent, and under every key if the columns vanish on the first block. -/
theorem lattice_honest {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q k m n t : ℕ} {c : Cyc R Rp p h f Q}
    {Ω Dg : Type} [Fintype Ω] [Nonempty Ω] [Fintype Dg] {τ β : ℝ} (s : Seeds c Ω τ) (H : _ → Dg)
    (L : Bool → (Idx m n t → Rp) →ₗ[Rp] Rp) (A) (d : Fin k → Idx m n t → Fin (2 * h) → Bool) (hL : ∀ b i, L b (c.cols d i) = 0)
    (hβ : ((m + (n + t) : ℕ) : ℝ) * (k * (k * ((2 * h) ^ 2 * τ))) ≤ β ^ 2) (τ0 β0 τ1 β1) :
    let w := c.cols d
    let 𝔯 := latRun s β H L A w τ0 β0 τ1 β1
    let S := Submodule.span Rp (Set.range fun i => w (some i))
    𝔯.𝒜.q = 1 ∧ 𝔯.w0 = 1 ∧ (∀ a a', (𝔯.out a).2.1 = (𝔯.out a').2.1) ∧ (∀ a a', (𝔯.out a).2.2 - (𝔯.out a').2.2 ∈ S) ∧
    (LinearIndependent Rp (fun i => Cyc.com A (w (some i))) ∨ (∀ i j l, d i (.inl j) l = false) →
      ∀ z ∈ S, Cyc.com A z = 0 → z = 0) :=
  ⟨rfl, lat_w0 _ _ _ _ _ _ hL (digits_short s d (by simpa using hβ)) .., fun _ _ => rfl, fun a a' => span_sub (c.cols d) _ _,
    fun hd => span_inj A _ (hd.imp_right fun h i j => by simp [Cyc.cols, Cyc.bits, h])⟩

/-- The relation of latProto bounds no norm. If the two claims hold for every vector whose first block vanishes, then
every message has a witness that is read off the message. -/
theorem lattice_witness_free {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q k m n t : ℕ} {c : Cyc R Rp p h f Q}
    {Ω Dg : Type} [Fintype Ω] [Nonempty Ω] [Fintype Dg] {τ β : ℝ} (s : Seeds c Ω τ) (H : _ → Dg)
    (L : Bool → (Idx m n t → Rp) →ₗ[Rp] Rp) (hL : ∀ b u, L b (Sum.elim 0 u) = 0) (A)
    (M : Option (Fin k) → Fin n ⊕ Fin t → Rp) : (latProto s β H L A).Wit () M fun i => Sum.elim 0 (M (some i)) :=
  fun i => ⟨by simp [Cyc.com, show (fun _ : Fin m => (0 : Rp)) = 0 from rfl], fun b => hL b _⟩

/-- The valid responses are short preimages under the coefficient matrix of [A | I], for every key: the hypothesis of
response_from_lwe. -/
theorem lattice_responses {p a k m n t : ℕ} [Fact p.Prime] {r : ZMod p} (h8 : p % 8 = 5) (hr : r ^ 2 = -1)
    [Fintype (Neg (ZMod p) (2 ^ a))] {Ω Dg : Type} [Fintype Ω] [Nonempty Ω] [Fintype Dg] {τ β : ℝ} (β0 : 0 ≤ β)
    (s : Seeds (twoSlots a h8 hr) Ω τ) (H : _ → Dg) (L) :
    ∃ ρ : Reading (Idx m n t → Neg (ZMod p) (2 ^ a)) ((Fin n ⊕ Fin t → Neg (ZMod p) (2 ^ a)) × (Fin k → Neg (ZMod p) (2 ^ a)))
        ((Fin n ⊕ Fin t) × Fin (2 * 2 ^ a)) (Fin m × Fin (2 * 2 ^ a) ⊕ (Fin n ⊕ Fin t) × Fin (2 * 2 ^ a)) p,
      ∀ A l z, (latProto s β H L A).validZ l z → ρ.Short (Matrix.fromCols (cmat A) 1) β l z := by
  set c := twoSlots a h8 hr
  have ex : ∀ z : Idx m n t → Neg (ZMod p) (2 ^ a), ∃ y, (fun j => c.red (y j)) = z ∧
      (ShortVec c β z → ∑ j, c.sq (Cyc.cen 0 y 0 j) ≤ 4 * β ^ 2) := fun z => by
    by_cases k : ShortVec c β z
    · exact k.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · choose g hg using c.surj
      exact ⟨fun j => g (z j), funext fun j => hg _, fun h => (k h).elim⟩
  choose y hy hs using ex
  have co : ∀ x i, (powers (ZMod p) (2 ^ a)).repr (c.red x) i = (c.b.repr x i : ZMod p) := fun x i => by
    have : c.red x = ∑ i, (c.b.repr x i : ZMod p) • powers (ZMod p) (2 ^ a) i := by
      conv_lhs => rw [← c.b.sum_repr x, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_zsmul, show c.b i = AdjoinRoot.root _ ^ (i : ℕ) from negBasis_eq (by positivity) i, map_pow,
        show c.red (AdjoinRoot.root _) = AdjoinRoot.root _ from AdjoinRoot.map_root _ _ _ (by simp), powers_eq,
        Int.cast_smul_eq_zsmul]
    rw [this, congrFun (Module.Basis.repr_sum_self _ _) i]
  refine ⟨⟨fun z => Sum.elim (fun x => c.b.repr (y z (.inl x.1)) x.2) fun x => c.b.repr (y z (.inr x.1)) x.2,
    fun z z' e => ?_, fun l => coef l.1, 0⟩, fun A l z v => ⟨?_, ?_⟩⟩
  · rw [← hy z, ← hy z']
    refine funext fun j => congrArg c.red (c.b.ext_elem fun i => ?_)
    cases j with
    | inl j => exact congrFun e (.inl (j, i))
    | inr j => exact congrFun e (.inr (j, i))
  · have e : ∀ j i, ((c.b.repr (y z j) i : ℤ) : ZMod p) = (powers (ZMod p) (2 ^ a)).repr (z j) i := fun j i => by
      rw [← co, congrFun (hy z) j]
    rw [show Reading.res _ z = Sum.elim (coef fun j => z (.inl j)) (coef fun j => z (.inr j)) from
      funext fun x => by cases x <;> exact e _ _, Matrix.fromCols_mulVec_sumElim, cmat_mulVec, Matrix.one_mulVec, ← coef_add]
    exact congrArg coef v.2
  · have := hs z v.1
    have two : ∀ j, c.sq (Cyc.cen 0 (y z) 0 j) = 4 * ∑ i, (c.b.repr (y z j) i : ℝ) ^ 2 := fun j => by
      simp only [Cyc.sq, Cyc.cen, zero_mul, sub_zero, two_mul, map_add, Finsupp.add_apply, Int.cast_add, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [two, ← mul_sum] at this
    rw [Fintype.sum_sum_type] at this
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left β0, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Reading.y, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs, Sum.elim_inl, Sum.elim_inr]
    linarith

section smaller
variable {Dg : Type} [Fintype Dg] (H : (Option (Fin 8) → Fin 35 ⊕ Fin 9 → Neg (ZMod p₀) (2 ^ 5)) → Dg)
  (L : Bool → (Idx 471 35 9 → Neg (ZMod p₀) (2 ^ 5)) →ₗ[Neg (ZMod p₀) (2 ^ 5)] Neg (ZMod p₀) (2 ^ 5))
  (A : Matrix (Fin 35 ⊕ Fin 9) (Fin 471) (Neg (ZMod p₀) (2 ^ 5)))

/-- The ring, the shape and the bounds of the smaller set, with eight columns and 3³² challenges. Under every key A some
commitment has two openings with different views. Whatever the function H that gives the digests, the extractor fails
with probability at most 2⁻²⁰ on every quantum prover with at most 8 queries whose own outputs do not collide. -/
theorem lattice_extracts :
    (∃ U o o', ring₀.Opens 0 88 8929000 A U o ∧ ring₀.Opens 0 88 8929000 A U o' ∧ ring₀.view o ≠ ring₀.view o') ∧
    ∀ {B : Type} [Fintype B] (𝔯 : Run ((latSets 8 35 9 (Fin 32 → Fin 3) Dg).lattice 471 35 9) _ _ B) (q : ℕ)
      (S : Submodule (Neg (ZMod p₀) (2 ^ 5)) (Idx 471 35 9 → Neg (ZMod p₀) (2 ^ 5))), q ≤ 8 → 𝔯.P = latProto lowSeeds 8929000 H L A →
      Tuned (fun _ : Unit => 𝔯) q (1 / 2 ^ 20 / (256 * (4 * (q + 1) * (q + 4)))) (1 / 2 ^ 20 / 768) (1 / 2 ^ 20 / (2560 * (8 : ℕ))) →
      (∀ t a a', H ((𝔯.out a).2.1 t) = H ((𝔯.out a').2.1 t) → (𝔯.out a).2.1 t = (𝔯.out a').2.1 t) →
      (∀ a a', (𝔯.out a).2.2 - (𝔯.out a').2.2 ∈ S) → (∀ z ∈ S, Cyc.com A z = 0 → z = 0) → 𝔯.fail ≤ 1 / 2 ^ 20 := by
  refine ⟨?_, fun 𝔯 q S hq hP t hv hS hc => ?_⟩
  · obtain ⟨z, h⟩ := ring₀.two_views (m := 471) (n := 35) (t := 9) (D := 16) (τ := 88) (β := 8929000)
      (by norm_num) (by norm_num) (by norm_num) (by
        rw [← pow_mul, ← pow_mul]
        exact (Nat.pow_lt_pow_left (show p₀ < 16 ^ 9 by norm_num) (by norm_num)).trans_le
          ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num)))) A
    exact ⟨_, _, _, h⟩
  have a : (q : ℝ) ≤ 8 := by exact_mod_cast hq
  have c : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have := extraction_four (wK := fun _ : Unit => 1) (fun _ => zero_le_one) (by simp) rfl ⟨by norm_num, by norm_num⟩
    (b := 1 / 2 ^ 20) (by norm_num) (by norm_num) rfl t ?_ ?_
    (own_core _ _ (fun _ => S) (fun _ t d a a' x y => hv t a a' (by rw [hP] at x y; exact x.trans y.symm)) (fun _ => hS)
      (fun _ => by rw [hP]; exact hc) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity))
  · simp only [mean, univ_unique, sum_singleton, one_mul] at this; linarith
  · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, Nat.cast_one, div_one, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast; nlinarith
  · have s : √(768 / (1 / 2 ^ 20)) ≤ 2 ^ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have s' : 1 ≤ √(768 / (1 / 2 ^ 20)) := Real.one_le_sqrt.2 (by norm_num)
    have l : Real.log (2 * √(768 / (1 / 2 ^ 20))) ≤ 12 :=
      (Real.log_le_log (y := 2 ^ 16) (by positivity) (by linarith)).trans (by
        rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9])
    have l0 : 0 ≤ Real.log (2 * √(768 / (1 / 2 ^ 20))) := Real.log_nonneg (by linarith)
    have u : √(4 * ((q : ℝ) + 1) * (q + 4) / (1 / 2 ^ 20)) ≤ 21 * 2 ^ 10 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩
    calc _ ≤ 16 * (16 * 12 * (21 * 2 ^ 10) + 2) ^ 2 * ∑ _ : Fin 3, (1 / Fintype.card (Fin 32 → Fin 3) : ℝ) := by gcongr
      _ ≤ 1 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num

/-- So at these parameters the honest prover is always accepted, and the extractor outputs the prover's own columns,
except with probability 2⁻²⁰. Columns that vanish on the first block can also be read off their commitments. -/
theorem honest_extracted (d : Fin 8 → Idx 471 35 9 → Fin (2 * 2 ^ 5) → Bool) (hL : ∀ b i, L b (ring₀.cols d i) = 0)
    (hA : LinearIndependent (Neg (ZMod p₀) (2 ^ 5)) (fun i => Cyc.com A (ring₀.cols d (some i))) ∨ ∀ i j l, d i (.inl j) l = false)
    {τ0 β0 τ1 β1} (t : Tuned (fun _ : Unit => latRun lowSeeds 8929000 H L A (ring₀.cols d) τ0 β0 τ1 β1) 1
      (1 / 2 ^ 20 / (256 * (4 * ((1 : ℕ) + 1) * ((1 : ℕ) + 4)))) (1 / 2 ^ 20 / 768) (1 / 2 ^ 20 / (2560 * (8 : ℕ)))) :
    let 𝔯 := latRun lowSeeds 8929000 H L A (ring₀.cols d) τ0 β0 τ1 β1
    𝔯.w0 = 1 ∧ 𝔯.fail ≤ 1 / 2 ^ 20 ∧
      1 - 1 / 2 ^ 20 ≤ ∑ a, ‖𝔯.extract a (fun i => ring₀.cols d (some i)) (𝔯.start 1)‖ ^ 2 := by
  obtain ⟨-, a, b, c, e⟩ := lattice_honest (β := 8929000) lowSeeds H L A d hL (by norm_num) τ0 β0 τ1 β1
  have f := (lattice_extracts H L A).2 _ 1 _ (by norm_num) rfl t (fun t x y _ => congrFun (b x y) t) c (e hA)
  refine ⟨a, f, le_trans (by rw [a]; linarith) (Run.found _ _ fun x W k ne => funext fun j => ?_)⟩
  have s := Run.extract_within _ c ne j
  obtain ⟨y, rfl⟩ := Run.extract_out _ ne
  refine sub_eq_zero.1 (e hA _ (Submodule.sub_mem _ s (Submodule.subset_span ⟨j, rfl⟩)) ?_)
  exact (map_sub (comMap A) _ _).trans (sub_eq_zero.2 (k j).1)

/-- The hypotheses of honest_extracted hold under almost all keys. Let the two claims be that the first two coordinates
vanish, and let the next eight coordinates of the columns form the identity matrix. Whatever the other digits, the
commitments are linearly independent under all keys but a share 2⁻¹²⁸. -/
theorem independent_keys (d : Fin 8 → Idx 471 35 9 → Fin (2 * 2 ^ 5) → Bool)
    (hd : ∀ i (j : Fin 471) l, (j : ℕ) < 10 → (d i (.inl j) l ↔ (j : ℕ) = i + 2 ∧ (l : ℕ) = 0)) :
    (∀ (b : Bool) i, ring₀.cols d i (.inl (if b then 1 else 0)) = 0) ∧
    unif (fun A => if LinearIndependent (Neg (ZMod p₀) (2 ^ 5)) fun i => Cyc.com A (ring₀.cols d (some i)) then 0 else 1)
      ≤ 1 / 2 ^ 128 := by
  have e : ∀ i (j : Fin 471), (j : ℕ) < 10 → ring₀.cols d (some i) (.inl j) = if (j : ℕ) = i + 2 then 1 else 0 := fun i j l => by
    simp only [Cyc.cols, Cyc.bits, Option.elim, hd i j _ l]
    split_ifs with k
    · rw [sum_eq_single ⟨0, by norm_num⟩ (fun x _ ne => if_neg fun z => ne (Fin.ext z.2)) (by simp), if_pos ⟨k, rfl⟩,
        show ring₀.b ⟨0, _⟩ = AdjoinRoot.root _ ^ 0 from negBasis_eq (by positivity) _, pow_zero, map_one]
    · simp [k]
  refine ⟨fun b i => ?_, ?_⟩
  · cases i with
    | none => rfl
    | some i => cases b <;> exact (e i _ (by decide)).trans (if_neg (by simp <;> omega))
  have li : LinearIndependent (Neg (ZMod p₀) (2 ^ 5)) fun (i : Fin 8) (j : Fin 471) => ring₀.cols d (some i) (.inl j) :=
    Fintype.linearIndependent_iff.2 fun a z i => by
      have := congrFun z ⟨i + 2, by omega⟩
      rw [Finset.sum_apply, sum_eq_single i (fun x _ ne => by
        rw [Pi.smul_apply, e x _ (by simp; omega), if_neg fun k => ne (Fin.ext (by simpa using k.symm)), smul_zero]) (by simp),
        Pi.smul_apply, e i _ (by simp; omega), if_pos rfl] at this
      simpa using this
  have ar : ∀ a b Q : ℕ, 2 ^ 128 ≤ Q → a * Q ^ (35 + 9) ≤ (Q ^ 2) ^ 8 * b → a * 2 ^ 128 ≤ b := fun a b Q Q1 k => by
    have Q0 : 0 < Q := lt_of_lt_of_le (by norm_num) Q1
    rw [show Q ^ (35 + 9) = Q ^ 28 * (Q ^ 2) ^ 8 by ring, ← mul_assoc, mul_comm ((Q ^ 2) ^ 8)] at k
    exact (Nat.mul_le_mul_left _ (Q1.trans (Nat.le_self_pow (by norm_num) Q))).trans
      (Nat.le_of_mul_le_mul_right k (by positivity))
  have k := ar _ _ _ (by norm_num) (dependent_le (c := ring₀) _ li)
  rw [unif, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num), one_mul]
  rw [sum_congr rfl fun A _ => (ite_not _ (1 : ℝ) 0).symm, sum_boole]
  exact_mod_cast k
end smaller
end LatticeFold
