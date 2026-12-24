import Aggregate.Outer.Proof.Fields.Points
/-! # The fields E2 and E4, the embedding and the two parts

This module proves the facts of section 1 of specs/aggregate-proof-system.md about the fields E2 and E4. It shows that
both moduli are irreducible, that E2 has 2^128 elements and E4 has 2^256, and that `u` lies outside K and satisfies
u^2 + X u + 1 = 0. It defines the embedding `iotaHom`, which sends U to `u`, and checks Y^2 = emb(a) Y + emb(b). Each
element e of E4 is emb(z_0) + emb(z_1) Y in exactly one way, and the maps from e to z_0 and to z_1 are E2-linear
(`p0L`, `p1L`). The kernel computes products in E4 on tuples of four words, one word for each limb. -/

open Polynomial

namespace Aggregate.Iop.Fields

open Aggregate.Circuit (K64 xK fKn ev ev_xK ev_xor ev_map ev4 prod4 red4 fits4 ev4_prod4 ev4_red4 e256_irreducible card_K64 card_adjoinRoot)

theorem sum_limbs {g : K[X]} (hg : g.Monic) {n : ℕ} (hn : g.natDegree = n) (h0 : 0 < n)
    (z : AdjoinRoot g) : z = ∑ l ∈ Finset.range n,
      algebraMap K (AdjoinRoot g) ((AdjoinRoot.modByMonicHom hg z).coeff l) *
        AdjoinRoot.root g ^ l := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hne : g ≠ 1 := by rintro rfl; simp at hn; omega
  have hd : (p %ₘ g).natDegree < n := hn ▸ natDegree_modByMonic_lt p hg hne
  rw [AdjoinRoot.modByMonicHom_mk]
  simp only [← Algebra.smul_def]
  rw [← aeval_eq_sum_range' hd, AdjoinRoot.aeval_eq, ← AdjoinRoot.modByMonicHom_mk hg]
  exact (AdjoinRoot.mk_leftInverse hg _).symm

theorem mod2_natDegree : mod2.natDegree = 2 := by unfold mod2; compute_degree!
theorem mod4_natDegree : mod4.natDegree = 4 := by unfold mod4; compute_degree!

theorem limbs2 (z : E2) : z = algebraMap K E2 (limb2 z 0) + algebraMap K E2 (limb2 z 1) * U := by
  have := sum_limbs mod2_monic mod2_natDegree (by norm_num) z
  simpa [Finset.sum_range_succ, limb2, U] using this

theorem limbs4 (e : E4) : e = algebraMap K E4 (limb4 e 0) + algebraMap K E4 (limb4 e 1) * Y +
    algebraMap K E4 (limb4 e 2) * Y ^ 2 + algebraMap K E4 (limb4 e 3) * Y ^ 3 := by
  have := sum_limbs mod4_monic mod4_natDegree (by norm_num) e
  simpa [Finset.sum_range_succ, limb4, Y] using this

theorem limb4_one (c₀ c₁ c₂ c₃ : K) : limb4 (algebraMap K E4 c₀ + algebraMap K E4 c₁ * Y +
    algebraMap K E4 c₂ * Y ^ 2 + algebraMap K E4 c₃ * Y ^ 3) 1 = c₁ := by
  have h1 : algebraMap K E4 c₀ + algebraMap K E4 c₁ * Y + algebraMap K E4 c₂ * Y ^ 2 +
      algebraMap K E4 c₃ * Y ^ 3 =
      AdjoinRoot.mk mod4 (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3) := by
    simp [Y, AdjoinRoot.algebraMap_eq]
  have h2 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : K[X]).degree < mod4.degree := by
    rw [degree_eq_natDegree mod4_monic.ne_zero, mod4_natDegree]
    exact lt_of_le_of_lt (by compute_degree) (by norm_num : (3 : WithBot ℕ) < (4 : ℕ))
  rw [h1, limb4, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff mod4_monic).2 h2]
  simp [coeff_C]

theorem mod4_irreducible : Irreducible mod4 := by unfold mod4; exact e256_irreducible

instance : Fact (Irreducible mod4) := ⟨mod4_irreducible⟩

instance : CharP E4 2 := charP_of_injective_algebraMap (algebraMap K E4).injective 2

theorem card_E4 : Nat.card E4 = 2 ^ 256 := by
  rw [card_adjoinRoot _ mod4_monic.ne_zero, mod4_natDegree, card_K64, ← pow_mul]

/-- The image in E4 of the generator X of the base field K. It is the root of the modulus of K, viewed in E4. -/
noncomputable abbrev x4 : E4 := algebraMap K E4 xK

theorem x4_root : ev x4 fKn = 0 := by rw [← ev_map, ev_xK, map_zero]

theorem aeval_mod4 {L : Type} [CommRing L] [Algebra K L] (y : L) :
    aeval y mod4 = y ^ 4 + y ^ 3 + (algebraMap K L xK + 1) * y + 1 := by simp [mod4]

theorem Y_root : Y ^ 4 + Y ^ 3 + (x4 + 1) * Y + 1 = 0 := by
  have h : aeval Y mod4 = 0 := by rw [Y, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rwa [aeval_mod4] at h

theorem map_word {w : ℕ} (hw : w < 2 ^ 64) : algebraMap K E4 (word w) = ev x4 w := by
  rw [word_eq_ev hw, ev_map]

/-- An element of E4 given by its four limbs, as natural numbers, lowest limb first. Limb `i` is the coefficient of Y^i,
and each limb is meant to be a 64-bit word of K. -/
abbrev W4 : Type := ℕ × ℕ × ℕ × ℕ

/-- The limbwise XOR of two limb tuples. It computes the sum of the two elements of E4, since addition in a binary field
is XOR. -/
def xor4 (c d : W4) : W4 := (c.1 ^^^ d.1, c.2.1 ^^^ d.2.1, c.2.2.1 ^^^ d.2.2.1, c.2.2.2 ^^^ d.2.2.2)

/-- The product of two limb tuples, computed by `prod4` and then reduced by `red4`. It gives the product of the two
elements of E4 when the second tuple has limbs below 2^64. -/
def mul4 (c d : W4) : W4 := red4 (prod4 c d)

theorem ev4_xor4 (c d : W4) : ev4 x4 Y (xor4 c d) = ev4 x4 Y c + ev4 x4 Y d := by
  simp only [ev4, xor4, ev_xor]; ring

theorem ev4_mul4 (c d : W4) (hd : fits4 d) : ev4 x4 Y (mul4 c d) = ev4 x4 Y c * ev4 x4 Y d := by
  rw [mul4, ev4_red4 _ _ x4_root, ev4_prod4 _ _ Y_root _ _ hd]

/-- The four limbs of the element u of E4 that section 1 of specs/aggregate-proof-system.md fixes. The embedding of E2 in
E4 sends U to u. -/
def uW : W4 := (0x8e599c5a232d87bc, 0x2adec2f6fb57d3df, 0xaab608238858a420, 0xc034656ab987bbf2)

theorem u_eq : u = ev4 x4 Y uW := by
  rw [u, of4, map_word (by norm_num), map_word (by norm_num), map_word (by norm_num),
    map_word (by norm_num)]
  rfl

theorem u_words : xor4 (mul4 uW uW) (mul4 (2, 0, 0, 0) uW) = (1, 0, 0, 0) := by decide +kernel

theorem u_root : u ^ 2 + algebraMap K E4 xK * u + 1 = 0 := by
  have h := congrArg (ev4 x4 Y) u_words
  rw [ev4_xor4, ev4_mul4 _ _ (by decide +kernel), ev4_mul4 _ _ (by decide +kernel), ← u_eq] at h
  have h1 : ev4 x4 Y (2, 0, 0, 0) = x4 := by simp [ev4]
  have h2 : ev4 x4 Y (1, 0, 0, 0) = 1 := by simp [ev4]
  rw [h1, h2] at h
  rw [pow_two, h, CharTwo.add_self_eq_zero]

theorem u_not_word (k : K) : u ≠ algebraMap K E4 k := by
  intro h
  have h1 : limb4 u 1 = word 0x2adec2f6fb57d3df := limb4_one _ _ _ _
  have h2 : limb4 (algebraMap K E4 k) 1 = 0 := by simpa using limb4_one k 0 0 0
  rw [h, h2] at h1
  have h3 : word 0 = 0 := by simp [word]
  have := word_injOn (show 0 ∈ Set.Iio (2 ^ 64) by simp)
    (show 0x2adec2f6fb57d3df ∈ Set.Iio (2 ^ 64) by simp) (h3.trans h1)
  omega

theorem mod2_irreducible : Irreducible mod2 := by
  rw [mod2_monic.irreducible_iff_roots_eq_zero_of_degree_le_three mod2_natDegree.ge
    (by rw [mod2_natDegree]; norm_num), Multiset.eq_zero_iff_forall_notMem]
  intro c hc
  have hc' : c ^ 2 + xK * c + 1 = 0 := by
    simpa [mod2] using (mem_roots mod2_monic.ne_zero).1 hc
  have h4 := congrArg (algebraMap K E4) hc'
  simp only [map_add, map_mul, map_pow, map_one, map_zero] at h4
  have h2 : (2 : E4) = 0 := CharTwo.two_eq_zero
  have hprod : (u - algebraMap K E4 c) * (u - algebraMap K E4 (c + xK)) = 0 := by
    rw [map_add]
    linear_combination u_root + h4 -
      (algebraMap K E4 xK * u + algebraMap K E4 c * u + 1) * h2
  rcases mul_eq_zero.1 hprod with h | h
  · exact u_not_word _ (sub_eq_zero.1 h)
  · exact u_not_word _ (sub_eq_zero.1 h)

instance : Fact (Irreducible mod2) := ⟨mod2_irreducible⟩

instance : CharP E2 2 := charP_of_injective_algebraMap (algebraMap K E2).injective 2

theorem card_E2 : Nat.card E2 = 2 ^ 128 := by
  rw [card_adjoinRoot _ mod2_monic.ne_zero, mod2_natDegree, card_K64, ← pow_mul]

instance : Finite E2 := Nat.finite_of_card_ne_zero (by rw [card_E2]; positivity)

noncomputable instance : Fintype E2 := Fintype.ofFinite _

theorem fintypeCard_E2 : Fintype.card E2 = 2 ^ 128 := by rw [← Nat.card_eq_fintype_card, card_E2]

theorem fields : FieldsStmt :=
  ⟨mod2_irreducible, mod4_irreducible, card_E2, card_E4, inferInstance, inferInstance,
    sum_limbs mod2_monic mod2_natDegree (by norm_num),
    sum_limbs mod4_monic mod4_natDegree (by norm_num)⟩

theorem eval₂_u : mod2.eval₂ (algebraMap K E4) u = 0 := by
  simpa [mod2] using u_root

/-- The ring map from E2 to E4 that fixes K and sends U to the element `u` of E4. It is the embedding emb(z_0 + z_1 U) =
z_0 + z_1 u of section 1 of specs/aggregate-proof-system.md. -/
noncomputable def iotaHom : E2 →+* E4 := AdjoinRoot.lift (f := mod2) (algebraMap K E4) u eval₂_u

theorem iotaHom_word (k : K) : iotaHom (algebraMap K E2 k) = algebraMap K E4 k :=
  AdjoinRoot.lift_of eval₂_u

theorem iotaHom_U : iotaHom U = u := AdjoinRoot.lift_root eval₂_u

theorem iota_eq : iota = iotaHom := by
  funext z
  conv_rhs => rw [limbs2 z]
  rw [map_add, map_mul, iotaHom_word, iotaHom_word, iotaHom_U, iota]

/-- The limbs of emb(w0 + w1 U), the image in E4 of the element of E2 whose two limbs are `w₀` and `w₁`. It computes w0 +
w1 u on limbs with `xor4` and `mul4`. -/
def iotaW (w₀ w₁ : ℕ) : W4 := xor4 (w₀, 0, 0, 0) (mul4 (w₁, 0, 0, 0) uW)

theorem iota_of2 {w₀ w₁ : ℕ} (h₀ : w₀ < 2 ^ 64) (h₁ : w₁ < 2 ^ 64) :
    iotaHom (of2 w₀ w₁) = ev4 x4 Y (iotaW w₀ w₁) := by
  rw [of2, map_add, map_mul, iotaHom_word, iotaHom_word, iotaHom_U, iotaW, ev4_xor4,
    ev4_mul4 _ _ (by decide +kernel), ← u_eq, map_word h₀, map_word h₁]
  simp [ev4]

/-- The limbs in E4 of emb(a), where a is the element of E2 with limbs 18ef95c0b8a653e4 and 800000000000000d. It is the
coefficient of Y in Y^2 = emb(a) Y + emb(b). -/
def aW : W4 := iotaW 0x18ef95c0b8a653e4 0x800000000000000d
/-- The limbs in E4 of emb(b), where b is the element of E2 with limbs c5c2c5b07b6f896c and c034656ab987bbf2. It is the
constant term in Y^2 = emb(a) Y + emb(b). -/
def bW : W4 := iotaW 0xc5c2c5b07b6f896c 0xc034656ab987bbf2

theorem iota_a : iotaHom a = ev4 x4 Y aW := iota_of2 (by norm_num) (by norm_num)
theorem iota_b : iotaHom b = ev4 x4 Y bW := iota_of2 (by norm_num) (by norm_num)

theorem ab_words : xor4 (mul4 aW (0, 1, 0, 0)) bW = (0, 0, 1, 0) ∧
    mul4 aW bW = iotaW 0x39f6a163d13b42e7 0x4034656ab987bbfe ∧
    xor4 bW (mul4 aW aW) = iotaW 0x5d459aa5b0c6ad77 0x4034656ab987bbff ∧
    fits4 aW ∧ fits4 bW := by decide +kernel

theorem Y_sq : Y ^ 2 = iotaHom a * Y + iotaHom b := by
  have h := congrArg (ev4 x4 Y) ab_words.1
  rw [ev4_xor4, ev4_mul4 _ _ (by decide +kernel), ← iota_a, ← iota_b] at h
  simpa [ev4] using h.symm

theorem embed : EmbedStmt := by
  rw [EmbedStmt, iota_eq]
  exact ⟨u_root, fun z z' => ⟨map_add _ _ _, map_mul _ _ _⟩, iotaHom.injective, iotaHom_word, Y_sq⟩

theorem split_eq (e : E4) : e = iotaHom (p0 e) + iotaHom (p1 e) * Y := by
  simp only [p0, p1, map_add, map_mul, map_pow, iotaHom_word]
  linear_combination limbs4 e + (algebraMap K E4 (limb4 e 2) +
    algebraMap K E4 (limb4 e 3) * (Y + iotaHom a)) * Y_sq

theorem split_unique {e : E4} {z₀ z₁ : E2} (h : e = iotaHom z₀ + iotaHom z₁ * Y) :
    z₀ = p0 e ∧ z₁ = p1 e := by
  have hb : Function.Bijective fun z : E2 × E2 => iotaHom z.1 + iotaHom z.2 * Y :=
    (Nat.bijective_iff_surjective_and_card _).2
      ⟨fun e => ⟨(p0 e, p1 e), (split_eq e).symm⟩,
        by rw [Nat.card_prod, card_E2, card_E4, ← pow_add]⟩
  have := hb.1 (a₁ := (z₀, z₁)) (a₂ := (p0 e, p1 e)) (h.symm.trans (split_eq e))
  simpa using this

theorem parts_add (e e' : E4) : p0 (e + e') = p0 e + p0 e' ∧ p1 (e + e') = p1 e + p1 e' := by
  have := split_unique (e := e + e') (z₀ := p0 e + p0 e') (z₁ := p1 e + p1 e')
    (by rw [map_add, map_add]; linear_combination split_eq e + split_eq e')
  exact ⟨this.1.symm, this.2.symm⟩

theorem parts_mul (z : E2) (e : E4) :
    p0 (iotaHom z * e) = z * p0 e ∧ p1 (iotaHom z * e) = z * p1 e := by
  have := split_unique (e := iotaHom z * e) (z₀ := z * p0 e) (z₁ := z * p1 e)
    (by rw [map_mul, map_mul]; linear_combination iotaHom z * split_eq e)
  exact ⟨this.1.symm, this.2.symm⟩

theorem parts_eq_zero (e : E4) (h₀ : p0 e = 0) (h₁ : p1 e = 0) : e = 0 := by
  rw [split_eq e, h₀, h₁]; simp

theorem parts : PartsStmt := by
  rw [PartsStmt, iota_eq]
  refine ⟨split_eq, fun _ _ _ h => split_unique h, fun ρ e e' => ?_, fun ρ z e => ?_,
    parts_eq_zero, iotaHom.injective ?_, iotaHom.injective ?_⟩
  · rw [lam, lam, lam, (parts_add e e').1, (parts_add e e').2]; ring
  · rw [lam, lam, (parts_mul z e).1, (parts_mul z e).2]; ring
  · rw [map_mul, iota_a, iota_b, ← ev4_mul4 _ _ ab_words.2.2.2.2, ab_words.2.1,
      iota_of2 (by norm_num) (by norm_num)]
  · rw [map_add, map_pow, pow_two, iota_a, iota_b, ← ev4_mul4 _ _ ab_words.2.2.2.1, ← ev4_xor4,
      ab_words.2.2.1, iota_of2 (by norm_num) (by norm_num)]

theorem tower_all : WordsStmt ∧ FieldsStmt ∧ EmbedStmt ∧ PartsStmt ∧ PointsStmt :=
  ⟨words, fields, embed, parts, points⟩

noncomputable instance : Algebra E2 E4 := iotaHom.toAlgebra

instance : IsScalarTower K E2 E4 := IsScalarTower.of_algebraMap_eq fun k => (iotaHom_word k).symm

/-- The map `p0` as a linear map over E2. It sends an element e of E4 to its part z_0 in the unique decomposition e =
emb(z_0) + emb(z_1) Y. -/
noncomputable def p0L : E4 →ₗ[E2] E2 where
  toFun := p0
  map_add' e e' := (parts_add e e').1
  map_smul' z e := (parts_mul z e).1

/-- The map `p1` as a linear map over E2. It sends an element e of E4 to its part z_1, the coefficient of Y, in the unique
decomposition e = emb(z_0) + emb(z_1) Y. -/
noncomputable def p1L : E4 →ₗ[E2] E2 where
  toFun := p1
  map_add' e e' := (parts_add e e').2
  map_smul' z e := (parts_mul z e).2

theorem partsL_eq_zero (e : E4) : p0L e = 0 → p1L e = 0 → e = 0 := parts_eq_zero e

end Aggregate.Iop.Fields
