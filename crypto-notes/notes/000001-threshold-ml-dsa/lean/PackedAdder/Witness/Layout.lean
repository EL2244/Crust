import PackedAdder.Statement
import Packed.Witness
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Witnesses and controls for step (E2)

*The premises can be met.* A sound layout exists at the example of proofs/nunatak-ot.md over `GF(2^17)`, with the
embedding of seven bits (`realLayout`), and at the transform's sizes of that file over `GF(2^15)`, with six bits
(`crateLayout`). Honest draws solve the equations of a gate, and their sums fit on each component
(`honestFits`). Other pasts fit no word (`misfit`), so both branches of the counts occur.

*Each condition is needed.* One condition of `Layout.Sound` is dropped at a time, at the sizes of the example or next to them, while the others hold: the basis
(`noBasis`), the embedding (`noEmbed`), `K ≥ P - 1`
(`fewSecrets`), at most `P` given columns (`moreColumns`), `2(K + P) - 1 ≤ M` (`noRoom`) and `P ≥ 1`
(`noRandomSymbols`). Two members with no edge between them keep a sum each (`noEdge`).
-/

namespace PackedAdder.Witness

open Polynomial Finset Packed PackedAdder

/-- An embedding from tables: `φ(e_i)` is a polynomial in `x` with the `d` coefficients `f i`, and
`φ'(x^m) = lm m`. A product of two such polynomials has at most `2d - 1 ≤ n` coefficients, so the
products of unit vectors decide all products. -/
theorem embedOf {F : Type} [Field F] [Algebra (ZMod 2) F] {n κ d : ℕ} (x : F)
    (bs : Module.Basis (Fin n) (ZMod 2) F) (hb : ∀ i, bs i = x ^ (i : ℕ)) (hd : 2 * d ≤ n + 1)
    (f : Fin κ → Fin d → ZMod 2) (lm : ℕ → Fin κ → ZMod 2)
    (h : ∀ i j t, ∑ a : Fin d, ∑ b : Fin d, f i a * f j b * lm (a + b) t
      = if i = t ∧ j = t then 1 else 0) :
    ∃ (φ : (Fin κ → ZMod 2) →+ F) (φ' : F →+ (Fin κ → ZMod 2)), ∀ u v, φ' (φ u * φ v) = u * v := by
  let e : Fin κ → F := fun i => ∑ a : Fin d, f i a • x ^ (a : ℕ)
  let ψ : F →ₗ[ZMod 2] (Fin κ → ZMod 2) := bs.constr (ZMod 2) fun m => lm m
  have hψ : ∀ a b : Fin d, ψ (x ^ (a : ℕ) * x ^ (b : ℕ)) = lm (a + b) := by
    intro a b
    have hlt : (a : ℕ) + b < n := by have := a.2; have := b.2; omega
    rw [← pow_add]
    have := bs.constr_basis (ZMod 2) (fun m => lm m) ⟨a + b, hlt⟩
    rwa [hb] at this
  have he : ∀ i j t, ψ (e i * e j) t = if i = t ∧ j = t then 1 else 0 := by
    intro i j t
    rw [← h]
    simp only [e, sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, hψ, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  refine ⟨(Fintype.linearCombination (ZMod 2) e).toAddMonoidHom, ψ.toAddMonoidHom, fun u v => ?_⟩
  funext t
  simp only [LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply, sum_mul_sum,
    smul_mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he,
    Pi.mul_apply]
  rw [sum_eq_single t, sum_eq_single t]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- If the powers of `x` are a basis over `GF(2)`, each element is the sum of just one set of them. -/
theorem basisOf {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ} (x : F)
    (bs : Module.Basis (Fin n) (ZMod 2) F) (hb : ∀ i, bs i = x ^ (i : ℕ)) (y : F) :
    ∃! s : Finset (Fin n), ∑ i ∈ s, x ^ (i : ℕ) = y := by
  have hrepr : ∀ (s : Finset (Fin n)) (j : Fin n),
      bs.repr (∑ i ∈ s, x ^ (i : ℕ)) j = if j ∈ s then 1 else 0 := by
    intro s j
    simp only [← hb, map_sum, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply]
    simp
  have h01 : ∀ z : ZMod 2, z = if z = 1 then 1 else 0 := by decide
  refine ⟨univ.filter fun j => bs.repr y j = 1, ?_, fun s hs => ?_⟩
  · apply bs.repr.injective
    ext j
    rw [hrepr]
    simp only [mem_filter, mem_univ, true_and]
    exact (h01 _).symm
  · ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [← hs, hrepr]
    by_cases hj : j ∈ s <;> simp [hj]

/-- `GF(2^n)` has an element whose first `n` powers are a basis over `GF(2)`. -/
theorem powerBasis (n : ℕ) (hn : n ≠ 0) : ∃ (x : GaloisField 2 n)
    (bs : Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n)), ∀ i, bs i = x ^ (i : ℕ) := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 n)
  have hd : pb.dim = n := by rw [← pb.finrank, GaloisField.finrank 2 hn]
  refine ⟨pb.gen, pb.basis.reindex (finCongr hd), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
  rfl

/-- `GF(2^n)` holds `K` secret points and `M` columns, all distinct, when `K + M ≤ 2^n`. -/
theorem packingOf (n K M P : ℕ) (hn : n ≠ 0) (h : K + M ≤ 2 ^ n) :
    Nonempty (Packing (GaloisField 2 n) K M P) := by
  have : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n hn
  have : Nonempty ((Fin K ⊕ Fin M) ↪ GaloisField 2 n) :=
    Function.Embedding.nonempty_of_card_le (by rw [hc]; simpa using h)
  obtain ⟨e⟩ := this
  refine ⟨⟨⟨fun j => e (.inr j), ?_⟩, fun i => e (.inl i), ?_, ?_⟩⟩
  · intro a b h
    exact Sum.inr_injective (e.injective h)
  · intro a b h
    exact Sum.inl_injective (e.injective h)
  · intro i j h
    exact Sum.inl_ne_inr (e.injective h)

/-- Bit `i` of the number `a`. -/
def bitOf (a i : ℕ) : ZMod 2 := if a.testBit i then 1 else 0

/-- The coefficients of `φ(e_i)` for seven bits, polynomials of degree at most 8. The bits are the
values at the places `0`, `1` and `∞`, and the values at `0` and `1` of the residues modulo `x^3 + x + 1`
and `x^3 + x^2 + 1`, which have degree at most 1. -/
def packs17 (i : Fin 7) (a : Fin 9) : ZMod 2 :=
  bitOf ([129, 254, 258, 184, 46, 58, 210].getD i 0) a

/-- `φ'(x^m)` for seven bits: the same seven values of `x^m`, read as a polynomial of degree at most 16. -/
def reads17 (m : ℕ) (t : Fin 7) : ZMod 2 :=
  bitOf ([123, 82, 82, 42, 98, 58, 10, 122, 82, 82, 42, 98, 58, 10, 122, 82, 86].getD m 0) t

/-- The coefficients of `φ(e_i)` for six bits, of degree at most 7: the place `∞` is left out. -/
def packs15 (i : Fin 6) (a : Fin 8) : ZMod 2 :=
  bitOf ([129, 254, 184, 46, 58, 210].getD i 0) a

/-- `φ'(x^m)` for six bits. -/
def reads15 (m : ℕ) (t : Fin 6) : ZMod 2 :=
  bitOf ([63, 42, 42, 22, 50, 30, 6, 62, 42, 42, 22, 50, 30, 6, 62].getD m 0) t

/-- The 49 products of unit vectors, for seven bits. -/
theorem products17 : ∀ i j t, ∑ a : Fin 9, ∑ b : Fin 9, packs17 i a * packs17 j b * reads17 (a + b) t
    = if i = t ∧ j = t then 1 else 0 := by decide +kernel

/-- The 36 products of unit vectors, for six bits. -/
theorem products15 : ∀ i j t, ∑ a : Fin 8, ∑ b : Fin 8, packs15 i a * packs15 j b * reads15 (a + b) t
    = if i = t ∧ j = t then 1 else 0 := by decide +kernel

/-- `GF(2^17)` has a layout with seven bits in an element, for all sizes with `K + M ≤ 2^17`. -/
theorem layoutOf17 (K M P : ℕ) (h : K + M ≤ 2 ^ 17) :
    ∃ L : Layout (GaloisField 2 17) 17 7 K M P, L.Embeds ∧ L.Basis := by
  obtain ⟨x, bs, hb⟩ := powerBasis 17 (by norm_num)
  obtain ⟨φ, φ', he⟩ := embedOf x bs hb (by norm_num) packs17 reads17 products17
  obtain ⟨Pk⟩ := packingOf 17 K M P (by norm_num) h
  exact ⟨⟨Pk, x, φ, φ'⟩, he, basisOf x bs hb⟩

/-- `GF(2^15)` has a layout with six bits in an element, for all sizes with `K + M ≤ 2^15`. -/
theorem layoutOf15 (K M P : ℕ) (h : K + M ≤ 2 ^ 15) :
    ∃ L : Layout (GaloisField 2 15) 15 6 K M P, L.Embeds ∧ L.Basis := by
  obtain ⟨x, bs, hb⟩ := powerBasis 15 (by norm_num)
  obtain ⟨φ, φ', he⟩ := embedOf x bs hb (by norm_num) packs15 reads15 products15
  obtain ⟨Pk⟩ := packingOf 15 K M P (by norm_num) h
  exact ⟨⟨Pk, x, φ, φ'⟩, he, basisOf x bs hb⟩

noncomputable instance fintype17 : Fintype (GaloisField 2 17) := Fintype.ofFinite _

theorem columnsOf (M j : ℕ) (h : j ≤ M) : ∃ J : Finset (Fin M), J.card = j := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M))) (n := j) (by simpa using h)
  exact ⟨J, hJ⟩

/-- **The example of proofs/nunatak-ot.md.** `K = 10,311`, `M = 25,000`, `P = 1,108` and `P` given columns over `GF(2^17)`. -/
theorem realLayout : ∃ (L : Layout (GaloisField 2 17) 17 7 10311 25000 1108)
    (J : Finset (Fin 25000)), J.card = 1108 ∧ L.Sound J := by
  obtain ⟨L, he, hb⟩ := layoutOf17 10311 25000 1108 (by norm_num)
  obtain ⟨J, hJ⟩ := columnsOf 25000 1108 (by norm_num)
  exact ⟨L, J, hJ, he, hb, by norm_num, by norm_num, by norm_num, hJ.le⟩

/-- **The transform's sizes of proofs/nunatak-ot.md, on the smaller field.** `K = 7,845`, `M = 24,576`, `P = 347` and `P` given columns over `GF(2^15)`. -/
theorem crateLayout : ∃ (L : Layout (GaloisField 2 15) 15 6 7845 24576 347)
    (J : Finset (Fin 24576)), J.card = 347 ∧ L.Sound J := by
  obtain ⟨L, he, hb⟩ := layoutOf15 7845 24576 347 (by norm_num)
  obtain ⟨J, hJ⟩ := columnsOf 24576 347 (by norm_num)
  exact ⟨L, J, hJ, he, hb, by norm_num, by norm_num, by norm_num, hJ.le⟩

section General

variable {F : Type} [Field F] {n κ K M P : ℕ} (L : Layout F n κ K M P)

theorem row_degree {d : ℕ} (c : Fin d → F) : (rowOf c).degree < d := degree_sum_fin_lt c

theorem first_degree (c : Pair F n K P) :
    (∑ i : Fin n, C (L.x ^ (i : ℕ)) * rowOf (c (.inl i))).degree < (K + P : ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  rw [← smul_eq_C_mul]
  exact lt_of_le_of_lt (degree_smul_le _ _) (row_degree _)

theorem mask_degree (hP : 0 < P) (c : Pair F n K P) :
    (L.R c).degree < (2 * (K + P) - 1 : ℕ) := by
  have h0 : (0 : F[X]).degree < (K + P : ℕ) := by rw [degree_zero]; exact WithBot.bot_lt_coe _
  have := Main.trueDegree F K P 0 0 0 0 _ _ _ L.zero hP h0 h0 h0 h0 (first_degree L c)
    (row_degree (c (.inr 0))) (row_degree (c (.inr 1))) L.toPacking.zero_natDegree.le
  simpa [Layout.R, Packing.mask] using this

theorem on_mask (J : Finset (Fin M)) (c : Pair F n K P) :
    L.on J (L.R c) = L.fixed (L.columns J c) := by
  funext j
  simp [Layout.on, Layout.R, Packing.mask, Layout.fixed, Layout.columns, eval_finsetSum]

theorem mask_secret (c : Pair F n K P) (k : Fin K) :
    (L.R c).eval (L.sec k)
      = (∑ i : Fin n, C (L.x ^ (i : ℕ)) * rowOf (c (.inl i))).eval (L.sec k) := by
  simp [Layout.R, Packing.mask, L.toPacking.zero_eval_sec]

theorem fixed_zero (J : Finset (Fin M)) : L.fixed (0 : Given F n J) = 0 := by
  funext j
  simp [Layout.fixed]

/-- Each pad stands twice in the sum over a component, so this sum is zero. -/
theorem padSum_component {V W : Type} [Fintype V] [AddCommMonoid W] (h2 : ∀ y : W, y + y = 0)
    {A B : Finset V} {π : V → V → W} (hπ : IsPads A B π) (Γ : (joins A B).ConnectedComponent) :
    ∑ h ∈ members Γ, padSum π h = 0 := by
  classical
  have hout : ∀ h ∈ members Γ, ∀ h' ∉ members Γ, π h h' + π h' h = 0 := by
    intro h hh h' hh'
    have hadj : ¬ (joins A B).Adj h h' := by
      intro ha
      apply hh'
      simp only [members, mem_filter, mem_univ, true_and,
        SimpleGraph.ConnectedComponent.mem_supp_iff] at hh ⊢
      rw [← hh]
      exact SimpleGraph.ConnectedComponent.sound ha.symm.reachable
    have hne : h ≠ h' := fun e => hh' (e ▸ hh)
    simp only [joins, SimpleGraph.fromRel_adj, not_and, not_or] at hadj
    have := hadj hne
    rw [hπ h h' (fun t => this.1 t.1 t.2.1), hπ h' h (fun t => this.2 t.1 t.2.1), add_zero]
  have : ∀ h ∈ members Γ, padSum π h = ∑ h' ∈ members Γ, (π h h' + π h' h) := by
    intro h hh
    exact (sum_subset (subset_univ _) fun h' _ hh' => hout h hh h' hh').symm
  rw [sum_congr rfl this]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun h h' => π h' h)]
  exact h2 _

end General

/-- **Honest draws fit.** Take any mask pairs, pads and words `b_h`, and the past that they give. They
solve its equations, and on each component the word `∑ (R_h + b_h)` fits. -/
theorem honestFits {F V : Type} [Field F] [CharP F 2] [Fintype V] {n κ K M P : ℕ}
    (L : Layout F n κ K M P) (hP : 0 < P) (J : Finset (Fin M)) (A B : Finset V)
    (c : V → Pair F n K P) (π : V → V → Fin M → F) (b : V → F[X]) (hc : ∀ h, L.IsPair (c h))
    (hπ : IsPads A B π) (hb : ∀ h, (b h).degree < (2 * (K + P) - 1 : ℕ)) :
    ∃ q : Past F V n K M P J, (∀ h, q.v h = L.columns J (c h)) ∧ q.b = b ∧
      (∀ h, q.a h = L.values (L.R (c h)) + padSum π h + L.values (b h)) ∧ q.Solves L A B (c, π) ∧
      ∀ Γ : (joins A B).ConnectedComponent,
        q.Fits L (members Γ) (∑ h ∈ members Γ, (L.R (c h) + b h)) := by
  have h2 : ∀ y : Fin M → F, y + y = 0 := fun y => funext fun j => CharTwo.add_self_eq_zero (y j)
  refine ⟨⟨fun h => L.columns J (c h), fun h => L.values (L.R (c h)) + padSum π h + L.values (b h),
    b, hb⟩, fun _ => rfl, rfl, fun _ => rfl, ⟨fun h => ⟨hc h, rfl⟩, hπ, fun h => ?_⟩, fun Γ => ⟨?_, ?_, ?_⟩⟩
  · show _ = L.values (L.R (c h)) + padSum π h + L.values (b h) + L.values (b h)
    rw [add_assoc (_ + _), h2, add_zero]
  · show _ = ∑ h ∈ members Γ, (L.values (L.R (c h)) + padSum π h + L.values (b h))
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, padSum_component h2 hπ, add_zero]
    funext j
    simp [Layout.values, eval_finsetSum]
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro h _
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (mask_degree L hP _) (hb h))
  · show _ = ∑ h ∈ members Γ, (L.fixed (L.columns J (c h)) + L.on J (b h))
    simp only [← on_mask]
    funext j
    simp [Layout.on, eval_finsetSum]

/-- The past in which all columns, vectors and words are zero. -/
noncomputable def zeroPast (F V : Type) [Field F] (n K M P : ℕ) (J : Finset (Fin M)) :
    Past F V n K M P J :=
  ⟨0, 0, 0, fun _ => by rw [Pi.zero_apply, degree_zero]; exact WithBot.bot_lt_coe _⟩

theorem zeroPast_fits {F V : Type} [Field F] {n κ K M P : ℕ} (L : Layout F n κ K M P)
    (J : Finset (Fin M)) (Γ : Finset V) (w : F[X]) (hw : w.degree < (2 * (K + P) - 1 : ℕ))
    (h0 : ∀ j, w.eval (L.pt j) = 0) : (zeroPast F V n K M P J).Fits L Γ w := by
  refine ⟨?_, hw, ?_⟩
  · funext j
    simp [Layout.values, zeroPast, h0]
  · funext j
    simp [Layout.on, zeroPast, h0, fixed_zero]

/-- With `a = 0` and `b = 0`, columns that fix a value other than zero fit no word. -/
theorem noFitOnColumns {F V : Type} [Field F] {n κ K M P : ℕ} (L : Layout F n κ K M P)
    (hn : 0 < n) (J : Finset (Fin M)) (hJ : J.Nonempty) (Γ : Finset V) (hΓ : Γ.Nonempty) :
    ∃ q : Past F V n K M P J, q.a = 0 ∧ q.b = 0 ∧ ∀ w, ¬ q.Fits L Γ w := by
  classical
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨h₀, hh₀⟩ := hΓ
  refine ⟨⟨fun h r _ => if h = h₀ ∧ r = .inl ⟨0, hn⟩ then 1 else 0, 0, 0,
    (zeroPast F V n K M P J).b_degree⟩, rfl, rfl, fun w hw => ?_⟩
  have h1 := congrFun hw.1 j
  have h2 := congrFun hw.2.2 ⟨j, hj⟩
  simp only [Layout.values, Pi.zero_apply, sum_const_zero] at h1
  simp only [Layout.on, h1, Finset.sum_apply, Pi.add_apply, Pi.zero_apply, eval_zero, add_zero,
    Layout.fixed] at h2
  rw [sum_eq_single h₀ (fun h _ hne => by simp [hne]) (fun h => absurd hh₀ h),
    sum_eq_single (⟨0, hn⟩ : Fin n) (fun i _ hne => by simp [hne]) (by simp)] at h2
  simp at h2

/-- If `M` is above the dimension of `C²`, a vector with one entry other than zero is no word. -/
theorem noFitOffCode {F V : Type} [Field F] {n κ K M P : ℕ} (L : Layout F n κ K M P)
    (hM : 2 * (K + P) - 1 < M) (J : Finset (Fin M)) (Γ : Finset V) (hΓ : Γ.Nonempty) :
    ∃ q : Past F V n K M P J, q.v = 0 ∧ q.b = 0 ∧ ∀ w, ¬ q.Fits L Γ w := by
  classical
  obtain ⟨h₀, hh₀⟩ := hΓ
  let j₀ : Fin M := ⟨0, by omega⟩
  refine ⟨⟨0, fun h j => if h = h₀ ∧ j = j₀ then 1 else 0, 0,
    (zeroPast F V n K M P J).b_degree⟩, rfl, rfl, fun w hw => ?_⟩
  have h1 : ∀ j, w.eval (L.pt j) = if j = j₀ then 1 else 0 := by
    intro j
    have := congrFun hw.1 j
    simp only [Layout.values, Finset.sum_apply] at this
    rw [this, sum_eq_single h₀ (fun h _ hne => by simp [hne]) (fun h => absurd hh₀ h)]
    simp
  have hne : w ≠ 0 := by
    intro e
    have := h1 j₀
    simp [e] at this
  have hd := Main.distance F M L.toColumns _ w 0 hw.2.1
    (by rw [degree_zero]; exact WithBot.bot_lt_coe _) hne
  have hs : diff L.toColumns w 0 = {j₀} := by
    ext j
    simp [diff, h1]
  rw [hs, card_singleton] at hd
  omega

/-- **Other pasts do not fit.** At the example of proofs/nunatak-ot.md, for each set of members that is not empty, some
past fits no word because of its columns, and some because its vectors add to no word of `C²`. -/
theorem misfit : ∃ (L : Layout (GaloisField 2 17) 17 7 10311 25000 1108) (J : Finset (Fin 25000)),
    J.card = 1108 ∧ L.Sound J ∧ ∀ (V : Type) (Γ : Finset V), Γ.Nonempty →
      (∃ q : Past (GaloisField 2 17) V 17 10311 25000 1108 J,
        q.a = 0 ∧ q.b = 0 ∧ ∀ w, ¬ q.Fits L Γ w) ∧
      ∃ q : Past (GaloisField 2 17) V 17 10311 25000 1108 J,
        q.v = 0 ∧ q.b = 0 ∧ ∀ w, ¬ q.Fits L Γ w := by
  obtain ⟨L, J, hJ, hS⟩ := realLayout
  exact ⟨L, J, hJ, hS, fun V Γ hΓ => ⟨noFitOnColumns L (by norm_num) J
    (card_pos.1 (by rw [hJ]; norm_num)) Γ hΓ, noFitOffCode L (by norm_num) J Γ hΓ⟩⟩

section Controls

variable {F : Type} [Field F] {n κ K M P : ℕ} (L : Layout F n κ K M P)

/-- The product of `X - p` over the points `p` of the columns `J`. -/
noncomputable def vanish (J : Finset (Fin M)) : F[X] := ∏ j ∈ J, (X - C (L.pt j))

theorem vanish_monic (J : Finset (Fin M)) : (vanish L J).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem vanish_natDegree (J : Finset (Fin M)) : (vanish L J).natDegree = J.card := by
  unfold vanish
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem vanish_pt (J : Finset (Fin M)) {j : Fin M} (hj : j ∈ J) : (vanish L J).eval (L.pt j) = 0 := by
  unfold vanish
  rw [eval_prod]
  exact prod_eq_zero hj (by simp)

theorem vanish_sec (J : Finset (Fin M)) (k : Fin K) : (vanish L J).eval (L.sec k) ≠ 0 := by
  unfold vanish
  rw [eval_prod, prod_ne_zero_iff]
  intro j _
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 (L.apart k j)

/-- A word of degree below `|J| + d` that is zero on `J` is the product over `J` times a word of degree
below `d`. -/
theorem factor (J : Finset (Fin M)) {d : ℕ} {r : F[X]} (hr : r.degree < (J.card + d : ℕ))
    (h0 : ∀ j ∈ J, r.eval (L.pt j) = 0) : ∃ g : F[X], g.degree < d ∧ r = vanish L J * g := by
  classical
  have hm := vanish_monic L J
  have hmod : r %ₘ vanish L J = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (J.image L.pt)
    · rw [card_image_of_injective _ L.pt_inj]
      have := degree_modByMonic_lt r hm
      rwa [degree_eq_natDegree hm.ne_zero, vanish_natDegree] at this
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      have h := congrArg (eval (L.pt j)) (modByMonic_add_div r (vanish L J))
      rw [eval_add, eval_mul, vanish_pt L J hj, zero_mul, add_zero] at h
      rw [h, h0 j hj]
  have hq : r = vanish L J * (r /ₘ vanish L J) := by
    have := modByMonic_add_div r (vanish L J)
    rw [hmod, zero_add] at this
    exact this.symm
  refine ⟨r /ₘ vanish L J, ?_, hq⟩
  by_cases hg : r /ₘ vanish L J = 0
  · rw [hg, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [hq, degree_mul, degree_eq_natDegree hm.ne_zero, vanish_natDegree,
      degree_eq_natDegree hg] at hr
    rw [degree_eq_natDegree hg]
    have : J.card + (r /ₘ vanish L J).natDegree < J.card + d := by exact_mod_cast hr
    exact_mod_cast (by omega : (r /ₘ vanish L J).natDegree < d)

/-- If the mask is uniform on its coset, some mask pair with zero columns gives each word of `𝒵`. -/
theorem reached [Fintype F] {J : Finset (Fin M)} (h : MaskCosetAt L J) {w : F[X]}
    (hw : w.degree < (2 * (K + P) - 1 : ℕ)) (h0 : ∀ j ∈ J, w.eval (L.pt j) = 0) :
    ∃ c, L.IsPair c ∧ (∀ r, ∀ j ∈ J, (rowOf (c r)).eval (L.pt j) = 0) ∧ L.R c = w := by
  obtain ⟨N, hN, h⟩ := h
  have hc := h 0 w
  rw [if_pos ⟨hw, by rw [fixed_zero]; funext j; exact h0 j j.2⟩] at hc
  obtain ⟨c, hc⟩ := card_pos.1 (hc ▸ hN)
  simp only [mem_filter, mem_univ, true_and] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  exact ⟨c, h1, fun r j hj => congrFun (congrFun h2 r) ⟨j, hj⟩, h3⟩

theorem first_zero {J : Finset (Fin M)} {c : Pair F n K P}
    (h : ∀ r, ∀ j ∈ J, (rowOf (c r)).eval (L.pt j) = 0) : ∀ j ∈ J,
    (∑ i : Fin n, C (L.x ^ (i : ℕ)) * rowOf (c (.inl i))).eval (L.pt j) = 0 := by
  intro j hj
  simp [eval_finsetSum, h _ j hj]

/-- With `x = 1` each secret of `R` is a bit. -/
theorem secretBit [CharP F 2] (hx : L.x = 1) {c : Pair F n K P} (hc : L.IsPair c) (k : Fin K) :
    (L.R c).eval (L.sec k) = 0 ∨ (L.R c).eval (L.sec k) = 1 := by
  rw [mask_secret]
  simp only [hx, one_pow, map_one, one_mul, eval_finsetSum]
  have hsq : (∑ i : Fin n, (rowOf (c (.inl i))).eval (L.sec k)) ^ 2
      = ∑ i : Fin n, (rowOf (c (.inl i))).eval (L.sec k) := by
    rw [sum_pow_char 2]
    refine sum_congr rfl fun i _ => ?_
    rcases hc i k with h | h <;> (unfold Packing.secrets at h; simp [h])
  have : (∑ i : Fin n, (rowOf (c (.inl i))).eval (L.sec k))
      * (∑ i : Fin n, (rowOf (c (.inl i))).eval (L.sec k) - 1) = 0 := by linear_combination hsq
  exact (mul_eq_zero.1 this).imp id sub_eq_zero.1

/-- With `x = 1` the mask misses each word of `𝒵` with a secret that is no bit. -/
theorem not_maskCoset_of_one [Fintype F] [CharP F 2] (hx : L.x = 1) (k : Fin K) {y : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) (J : Finset (Fin M)) (hJ : J.card < 2 * (K + P) - 1) : ¬ MaskCosetAt L J := by
  intro h
  obtain ⟨c, hc, -, hR⟩ := reached L h (w := C (y / (vanish L J).eval (L.sec k)) * vanish L J)
    (degLt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [vanish_natDegree]; exact hJ)))
    (fun j hj => by simp [vanish_pt L J hj])
  have := secretBit L hx hc k
  rw [hR, eval_mul, eval_C, div_mul_cancel₀ _ (vanish_sec L J k)] at this
  exact this.elim hy0 hy1

/-- If no mask pair gives the bits `u` at some secret point, the new mask bits of two joined members
are not uniform among the pairs with sum zero. -/
theorem not_newMasks_of_missed [Fintype F] (J : Finset (Fin M)) (k : Fin K) (u : Fin κ → ZMod 2)
    (hu : ∀ c, L.IsPair c → L.bits c k ≠ u) : ¬ NewMasksAt L J ({0} : Finset (Fin 2)) {1} := by
  rintro ⟨N, hN, h⟩
  have h0 : (0 : F[X]).degree < (2 * (K + P) - 1 : ℕ) := by
    rw [degree_zero]; exact WithBot.bot_lt_coe _
  have hc := h (zeroPast F (Fin 2) n K M P J) (fun _ => 0)
    (fun Γ => zeroPast_fits L J _ 0 h0 (by simp)) (fun _ _ => u)
  have hmem : ∀ Γ : (joins ({0} : Finset (Fin 2)) {1}).ConnectedComponent, members Γ = univ := by
    intro Γ
    have hadj : (joins ({0} : Finset (Fin 2)) {1}).Adj 0 1 := by simp [joins]
    have he := SimpleGraph.ConnectedComponent.sound hadj.reachable
    obtain ⟨a, rfl⟩ := Γ.exists_rep
    ext b
    simp only [members, mem_filter, mem_univ, true_and, iff_true]
    fin_cases a <;> fin_cases b
    · rfl
    · exact he.symm
    · exact he
    · rfl
  rw [if_pos] at hc
  · obtain ⟨d, hd⟩ := card_pos.1 (hc ▸ hN)
    simp only [mem_filter, mem_univ, true_and] at hd
    obtain ⟨h1, h2⟩ := hd
    exact hu (d.1 0) (h1.1 0).1 (congrFun (h2 0) k)
  · intro Γ k'
    rw [hmem]
    funext t
    simp [zeroPast, CharTwo.two_eq_zero]

/-- With `x = 1` the new mask bits at a secret point take two values at most. -/
theorem not_newMasks_of_one [Fintype F] [CharP F 2] (hx : L.x = 1) (k : Fin K) (hκ : 2 ≤ κ)
    (J : Finset (Fin M)) : ¬ NewMasksAt L J ({0} : Finset (Fin 2)) {1} := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : Fin κ → ZMod 2, u ∉ ({0, L.φ' 1} : Finset (Fin κ → ZMod 2)) := by
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({0, L.φ' 1} : Finset (Fin κ → ZMod 2))) (t := univ) (by
        refine lt_of_le_of_lt card_le_two ?_
        rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        calc 2 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ)
    exact ⟨u, hu⟩
  refine not_newMasks_of_missed L J k u fun c hc e => hu ?_
  rw [← e]
  rcases secretBit L hx hc k with h | h <;> simp [Layout.bits, h]

/-- With `φ' = 0` the new mask bits are zero. -/
theorem not_newMasks_of_zero [Fintype F] (hφ : L.φ' = 0) (k : Fin K) (hκ : 0 < κ)
    (J : Finset (Fin M)) : ¬ NewMasksAt L J ({0} : Finset (Fin 2)) {1} := by
  refine not_newMasks_of_missed L J k 1 fun c _ e => ?_
  have := congrFun e ⟨0, hκ⟩
  simp [Layout.bits, hφ] at this

/-- For `K ≤ P - 2` and `P` given columns, the mask misses `Z X^K` times the product over `J`. -/
theorem not_maskCoset_of_few [Fintype F] (hP : K + 2 ≤ P) (J : Finset (Fin M)) (hJ : J.card = P) :
    ¬ MaskCosetAt L J := by
  intro h
  have hZ := L.toPacking.zero_monic
  have hZd := L.toPacking.zero_natDegree
  have hV := vanish_monic L J
  obtain ⟨c, -, h0, hR⟩ := reached L h (w := vanish L J * (L.zero * X ^ K))
    (degLt (by
      rw [hV.natDegree_mul (hZ.mul (monic_X_pow K)), hZ.natDegree_mul (monic_X_pow K),
        vanish_natDegree, hZd, natDegree_X_pow]
      omega))
    (fun j hj => by simp [vanish_pt L J hj])
  have hd : K + P = J.card + K := by omega
  obtain ⟨g₀, hg₀, e₀⟩ := factor L J (d := K) (hd ▸ first_degree L c) (first_zero L h0)
  obtain ⟨g₁, hg₁, e₁⟩ := factor L J (d := K) (r := rowOf (c (.inr 0)))
    (by rw [← hd]; exact row_degree _) (h0 _)
  obtain ⟨g₂, -, e₂⟩ := factor L J (d := K) (r := rowOf (c (.inr 1)))
    (by rw [← hd]; exact row_degree _) (h0 _)
  unfold Layout.R Packing.mask at hR
  rw [e₀, e₁, e₂] at hR
  have h1 : g₀ = L.zero * (X ^ K - g₁ - X ^ (P - 1) * g₂) := by
    apply mul_left_cancel₀ hV.ne_zero
    linear_combination hR
  have h2 : g₀ = 0 := by
    apply eq_zero_of_dvd_of_degree_lt (Dvd.intro _ h1.symm)
    rwa [degree_eq_natDegree hZ.ne_zero, hZd]
  rw [h2] at h1
  have h3 := (mul_eq_zero.1 h1.symm).resolve_left hZ.ne_zero
  have h4 := congrArg (fun p => p.coeff K) h3
  simp only [coeff_sub, coeff_X_pow_self, coeff_X_pow_mul', coeff_zero,
    coeff_eq_zero_of_degree_lt hg₁] at h4
  rw [if_neg (by omega)] at h4
  simp at h4

/-- For `P + 1` given columns, the mask misses `X^(K-1)` times the product over `J`. -/
theorem not_maskCoset_of_more [Fintype F] (hK : 0 < K) (hP : 0 < P) (J : Finset (Fin M))
    (hJ : J.card = P + 1) : ¬ MaskCosetAt L J := by
  classical
  intro h
  have hV := vanish_monic L J
  obtain ⟨c, -, h0, hR⟩ := reached L h (w := vanish L J * X ^ (K - 1))
    (degLt (by
      rw [hV.natDegree_mul (monic_X_pow _), vanish_natDegree, natDegree_X_pow]
      omega))
    (fun j hj => by simp [vanish_pt L J hj])
  have hd : K + P = J.card + (K - 1) := by omega
  obtain ⟨g, hg, e⟩ := factor L J (d := K - 1) (hd ▸ first_degree L c) (first_zero L h0)
  have hz : X ^ (K - 1) - g = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (univ.image L.sec)
    · rw [card_image_of_injective _ L.sec_inj, card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ (hg.trans ?_))
      · rw [degree_X_pow]; exact_mod_cast (by omega : K - 1 < K)
      · exact_mod_cast (by omega : K - 1 < K)
    · intro z hz
      obtain ⟨k, -, rfl⟩ := mem_image.1 hz
      have h1 := mask_secret L c k
      rw [hR, e, eval_mul, eval_mul] at h1
      rw [eval_sub, mul_left_cancel₀ (vanish_sec L J k) h1, sub_self]
  rw [← sub_eq_zero.1 hz, degree_X_pow] at hg
  exact lt_irrefl _ hg

/-- For `M < 2(K + P) - 1` two words with different secrets have the same `M` values, so the sum of the
new mask bits has no single value. -/
theorem not_newMasks_of_short [Fintype F] (he : L.Embeds) (k : Fin K) (hκ : 0 < κ)
    (hM : M < 2 * (K + P) - 1) (J : Finset (Fin M)) :
    ¬ NewMasksAt L J (∅ : Finset Unit) ∅ := by
  rintro ⟨N, hN, h⟩
  have h0 : (0 : F[X]).degree < (2 * (K + P) - 1 : ℕ) := by
    rw [degree_zero]; exact WithBot.bot_lt_coe _
  let w : F[X] := C (L.φ 1 * L.φ 1 / (vanish L univ).eval (L.sec k)) * vanish L univ
  have hw : w.degree < (2 * (K + P) - 1 : ℕ) :=
    degLt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [vanish_natDegree]; simpa using hM))
  have h1 := h (zeroPast F Unit n K M P J) (fun _ => 0)
    (fun Γ => zeroPast_fits L J _ 0 h0 (by simp)) 0
  have h2 := h (zeroPast F Unit n K M P J) (fun _ => w)
    (fun Γ => zeroPast_fits L J _ w hw fun j => by simp [w, vanish_pt L univ (mem_univ j)]) 0
  rw [if_pos (fun Γ k' => by simp [zeroPast])] at h1
  rw [if_neg] at h2
  · omega
  · intro hall
    have := congrFun (hall ((joins (∅ : Finset Unit) ∅).connectedComponentMk ()) k) ⟨0, hκ⟩
    have hs : w.eval (L.sec k) = L.φ 1 * L.φ 1 := by
      simp only [w]
      rw [eval_mul, eval_C, div_mul_cancel₀ _ (vanish_sec L univ k)]
    simp [zeroPast, hs, he 1 1] at this

/-- For `P = 0` the free part `Z X^(K-1)` has degree `2K - 1`, so a mask can leave `C²`. -/
theorem not_maskCoset_of_none [Fintype F] (hK : 0 < K) (hP : P = 0) (J : Finset (Fin M)) :
    ¬ MaskCosetAt L J := by
  classical
  rintro ⟨N, -, h⟩
  have hX : (X ^ (K - 1) : F[X]).degree < (K + P : ℕ) := by
    rw [degree_X_pow]; exact_mod_cast (by omega : K - 1 < K + P)
  let c : Pair F n K P := fun r => if r = .inr 0 then fun m => (X ^ (K - 1) : F[X]).coeff m else 0
  have hz : rowOf (0 : Fin (K + P) → F) = 0 := by simp [rowOf]
  have hR : L.R c = L.zero * X ^ (K - 1) := by
    have e0 : rowOf (c (.inr 0)) = X ^ (K - 1) := by simp only [c, if_true]; exact rowOf_coeff hX
    have e1 : rowOf (c (.inr 1)) = 0 := by simp [c, hz]
    have e2 : ∀ i, rowOf (c (.inl i)) = 0 := fun i => by simp [c, hz]
    simp [Layout.R, Packing.mask, e0, e1, e2]
  have hc := h (L.columns J c) (L.R c)
  rw [if_neg, card_eq_zero, filter_eq_empty_iff] at hc
  · exact hc (mem_univ c) ⟨fun i k => Or.inl (by simp [Packing.secrets, c, hz]), rfl, rfl⟩
  · rintro ⟨hd, -⟩
    have hZ := L.toPacking.zero_monic
    rw [hR, degree_eq_natDegree (hZ.mul (monic_X_pow _)).ne_zero, hZ.natDegree_mul (monic_X_pow _),
      L.toPacking.zero_natDegree, natDegree_X_pow] at hd
    have : K + (K - 1) < 2 * (K + P) - 1 := by exact_mod_cast hd
    omega

/-- With no edge between two members, the zero past fixes the new mask bits of each at zero. -/
theorem bits_of_noEdge (hP : 0 < P) (hM : 2 * (K + P) - 1 ≤ M) (J : Finset (Fin M))
    (d : (Fin 2 → Pair F n K P) × (Fin 2 → Fin 2 → Fin M → F))
    (hd : (zeroPast F (Fin 2) n K M P J).Solves L univ ∅ d) (h : Fin 2) : L.bits (d.1 h) = 0 := by
  classical
  have hπ : d.2 = 0 := funext₂ fun a b => hd.2.1 a b (by simp)
  have hv := hd.2.2 h
  have hR : L.R (d.1 h) = 0 := by
    by_contra hne
    have hdist := Main.distance F M L.toColumns _ _ 0 (mask_degree L hP (d.1 h))
      (by rw [degree_zero]; exact WithBot.bot_lt_coe _) hne
    have hs : diff L.toColumns (L.R (d.1 h)) 0 = ∅ := by
      ext j
      have := congrFun hv j
      simp [hπ, padSum, zeroPast, Layout.values] at this
      simp [diff, this]
    rw [hs, card_empty] at hdist
    omega
  funext k
  simp [Layout.bits, hR]

/-- The zero draws solve the zero past. -/
theorem zero_solves {V : Type} [Fintype V] (J : Finset (Fin M)) (A B : Finset V) :
    (zeroPast F V n K M P J).Solves L A B 0 := by
  have hz : rowOf (0 : Fin (K + P) → F) = 0 := by simp [rowOf]
  refine ⟨fun h => ⟨fun i k => Or.inl ?_, ?_⟩, fun _ _ _ => rfl, fun h => ?_⟩
  · simp [Packing.secrets, hz]
  · funext r j
    simp [Layout.columns, Layout.on, hz, zeroPast]
  · funext j
    simp [Layout.values, Layout.R, Packing.mask, hz, padSum, zeroPast]

end Controls

/-- **Control: the basis.** At the example of proofs/nunatak-ot.md with `x = 1`, the mask is not uniform on its coset, and
the new mask bits of two joined members are not uniform. -/
theorem noBasis : ∃ (L : Layout (GaloisField 2 17) 17 7 10311 25000 1108) (J : Finset (Fin 25000)),
    L.x = 1 ∧ L.Embeds ∧ 1108 ≤ 10311 + 1 ∧ 2 * (10311 + 1108) - 1 ≤ 25000 ∧ J.card = 1108 ∧
      ¬ MaskCosetAt L J ∧ ¬ NewMasksAt L J ({0} : Finset (Fin 2)) {1} := by
  classical
  obtain ⟨L, J, hJ, hS⟩ := realLayout
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({0, 1} : Finset (GaloisField 2 17))) (t := univ) (by
      refine lt_of_le_of_lt card_le_two ?_
      rw [card_univ, ← Nat.card_eq_fintype_card, GaloisField.card 2 17 (by norm_num)]
      norm_num)
  simp only [mem_insert, mem_singleton, not_or] at hy
  exact ⟨{ L with x := 1 }, J, rfl, hS.embeds, by norm_num, by norm_num, hJ,
    not_maskCoset_of_one _ rfl ⟨0, by norm_num⟩ hy.1 hy.2 J (by rw [hJ]; norm_num),
    not_newMasks_of_one _ rfl ⟨0, by norm_num⟩ (by norm_num) J⟩

/-- **Control: the embedding.** At the example of proofs/nunatak-ot.md with `φ' = 0`, the new mask bits of two joined
members are not uniform. -/
theorem noEmbed : ∃ (L : Layout (GaloisField 2 17) 17 7 10311 25000 1108) (J : Finset (Fin 25000)),
    L.φ' = 0 ∧ L.Basis ∧ 1108 ≤ 10311 + 1 ∧ 2 * (10311 + 1108) - 1 ≤ 25000 ∧ J.card = 1108 ∧
      ¬ NewMasksAt L J ({0} : Finset (Fin 2)) {1} := by
  obtain ⟨L, J, hJ, hS⟩ := realLayout
  exact ⟨{ L with φ' := 0 }, J, rfl, hS.basis, by norm_num, by norm_num, hJ,
    not_newMasks_of_zero _ rfl ⟨0, by norm_num⟩ (by norm_num) J⟩

/-- **Control: `K ≥ P - 1`.** With `K = P - 2 = 1,106` the mask is not uniform on its coset. -/
theorem fewSecrets : ∃ (L : Layout (GaloisField 2 17) 17 7 1106 25000 1108)
    (J : Finset (Fin 25000)), L.Embeds ∧ L.Basis ∧ 2 * (1106 + 1108) - 1 ≤ 25000 ∧ J.card = 1108 ∧
      ¬ MaskCosetAt L J := by
  obtain ⟨L, he, hb⟩ := layoutOf17 1106 25000 1108 (by norm_num)
  obtain ⟨J, hJ⟩ := columnsOf 25000 1108 (by norm_num)
  exact ⟨L, J, he, hb, by norm_num, hJ, not_maskCoset_of_few L (by norm_num) J hJ⟩

/-- **Control: at most `P` given columns.** With `P + 1 = 1,109` columns the mask is not uniform on its
coset. -/
theorem moreColumns : ∃ (L : Layout (GaloisField 2 17) 17 7 10311 25000 1108)
    (J : Finset (Fin 25000)), L.Embeds ∧ L.Basis ∧ 1108 ≤ 10311 + 1 ∧
      2 * (10311 + 1108) - 1 ≤ 25000 ∧ J.card = 1108 + 1 ∧ ¬ MaskCosetAt L J := by
  obtain ⟨L, he, hb⟩ := layoutOf17 10311 25000 1108 (by norm_num)
  obtain ⟨J, hJ⟩ := columnsOf 25000 (1108 + 1) (by norm_num)
  exact ⟨L, J, he, hb, by norm_num, by norm_num, hJ,
    not_maskCoset_of_more L (by norm_num) (by norm_num) J hJ⟩

/-- **Control: `2(K + P) - 1 ≤ M`.** With `M = 2(K + P) - 2 = 22,836` the claim on the new mask bits
fails for one member. -/
theorem noRoom : ∃ (L : Layout (GaloisField 2 17) 17 7 10311 22836 1108) (J : Finset (Fin 22836)),
    L.Embeds ∧ L.Basis ∧ 1108 ≤ 10311 + 1 ∧ 2 * (10311 + 1108) - 2 = 22836 ∧ J.card = 1108 ∧
      ¬ NewMasksAt L J (∅ : Finset Unit) ∅ := by
  obtain ⟨L, he, hb⟩ := layoutOf17 10311 22836 1108 (by norm_num)
  obtain ⟨J, hJ⟩ := columnsOf 22836 1108 (by norm_num)
  exact ⟨L, J, he, hb, by norm_num, by norm_num, hJ,
    not_newMasks_of_short L he ⟨0, by norm_num⟩ (by norm_num) (by norm_num) J⟩

/-- **Control: `P ≥ 1`.** With `P = 0` and no given column the mask is not uniform on its coset. -/
theorem noRandomSymbols : ∃ L : Layout (GaloisField 2 17) 17 7 10311 25000 0,
    L.Embeds ∧ L.Basis ∧ 0 ≤ 10311 + 1 ∧ 2 * (10311 + 0) - 1 ≤ 25000 ∧ ¬ MaskCosetAt L ∅ := by
  obtain ⟨L, he, hb⟩ := layoutOf17 10311 25000 0 (by norm_num)
  exact ⟨L, he, hb, by norm_num, by norm_num, not_maskCoset_of_none L (by norm_num) rfl ∅⟩

/-- **Control: components.** At the example of proofs/nunatak-ot.md take two members that both own the first operand
and do not own the second, so that no edge joins them. Some draws solve the zero past, and all that do
give each member the bits zero. So the pair `(1, 1)`, with the same sum over both members as `(0, 0)`,
never comes: the sum is fixed on each component, and not only over all members. -/
theorem noEdge : ∃ (L : Layout (GaloisField 2 17) 17 7 10311 25000 1108) (J : Finset (Fin 25000))
    (q : Past (GaloisField 2 17) (Fin 2) 17 10311 25000 1108 J), J.card = 1108 ∧ L.Sound J ∧
      (∃ d, q.Solves L univ ∅ d) ∧ ∀ d, q.Solves L univ ∅ d → ∀ h, L.bits (d.1 h) = 0 := by
  obtain ⟨L, J, hJ, hS⟩ := realLayout
  exact ⟨L, J, zeroPast _ _ _ _ _ _ J, hJ, hS, ⟨0, zero_solves L J _ _⟩,
    bits_of_noEdge L hS.pos hS.room J⟩

end PackedAdder.Witness
