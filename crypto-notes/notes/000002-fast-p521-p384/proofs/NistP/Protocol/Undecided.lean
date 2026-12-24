import NistP.Protocol.RareDefs
import NistP.Protocol.UndecidedProb
import NistP.Protocol.SchnorrSecurity

/-!
# How often sums of two multiples need their complete sum

For routines that meet `Seldom2`, bounds on the chance that an honest input is left inconclusive. On bytes this is said without
a new notion: the model is given any function `slow` in place of the complete sum, and still returns the right answer.

Keys and nonces are independent and uniform among the non-zero scalars. The bounds average over the key: `q` uses of one
random key have `q` times the bound, and small keys are worse. For ECDSA the two scalars and `r` nearly determine the key, so
the bound needs a digest that is random and independent of key and nonce (`δ` bounds the chance of one residue), as one
from a random oracle on a new message is. Nothing is bounded for a fixed digest, and nonces by RFC 6979 are covered
only if HMAC is taken for a random oracle too. For plain `a G + b P` by lists of steps, an inconclusive point gives its
logarithm away, whatever the scalars are (`YieldsKey` in `NistP.Protocol.RareSteps`). A sender who chooses the key can make an input inconclusive. These are statements on the
models; hints of the method that can fail besides are not bounded here.
-/
namespace NistP.Vartime
open Finset Curve Shell Api ByteGame
open scoped BigOperators
variable {C : Curve} {f : C.S → C.S → C.Point → Fast C} {E N : ℕ}

theorem unit_ne (d : (C.S)ˣ) : (d : C.S) • C.G ≠ 0 := smul_ne_zero d.ne_zero C.G_ne_zero

theorem scalar_be (k : C.S) : C.scalar (beBytes C.bytes k.val) = k := by
  rw [scalar, beNat_beBytes (val_lt_bytes_S k), ZMod.natCast_zmod_val]

theorem card_S : (Fintype.card C.S : ℝ) = C.n := by rw [ZMod.card]

theorem pr_point_mem (S : Finset C.Point) : pr (fun d : (C.S)ˣ => (d : C.S) • C.G ∈ S) ≤ #S / (C.n - 1) := by
  refine (pr_mono (q := fun d : (C.S)ˣ => ∃ P ∈ S, (d : C.S) • C.G = P) fun d hd => ⟨_, hd, rfl⟩).trans
    ((pr_exists_finset_le S (γ := 1 / (C.n - 1)) fun P _ => ?_).trans_eq (mul_one_div ..))
  rw [← card_units]
  exact pr_le_of_unique fun x y hx hy => Units.ext ((Curve.smul_left_inj C.G_ne_zero).1 (hx.trans hy.symm))

/-- STATUS: For scalars `a`, `b` outside a set of at most `E` and a uniform finite point `P`, a routine that meets
`Seldom2` leaves `a G + b P` inconclusive with probability at most `N / (n - 1)`. -/
theorem Seldom2.point (H : Seldom2 f E N) : ∃ bad : Finset C.S, #bad ≤ E ∧ ∀ a ∉ bad, ∀ b ∉ bad,
    pr (fun d : (C.S)ˣ => (f a b ((d : C.S) • C.G)).2.2 = 0) ≤ N / (C.n - 1) := by
  classical
  obtain ⟨bad, h1, h2⟩ := H
  refine ⟨bad, h1, fun a ha b hb => ?_⟩
  obtain ⟨S, h3, h4⟩ := h2 a ha b hb
  exact (pr_mono fun d hd => by_contra fun e => h4 _ e (unit_ne d) hd).trans ((pr_point_mem S).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast h3) n_sub_one_pos.le))

theorem Seldom2.uniform (H : Seldom2 f E N) :
    pr (fun x : C.S × C.S × (C.S)ˣ => (f x.1 x.2.1 ((x.2.2 : C.S) • C.G)).2.2 = 0) ≤ (N + 2 * E) / (C.n - 1) := by
  obtain ⟨bad, h1, h2⟩ := H.point
  have hp := n_sub_one_pos (C := C)
  have hb : pr (fun a : C.S => a ∈ bad) ≤ E / (C.n - 1) := by
    refine (pr_le_of_subset (S := bad) fun _ => id).trans ?_
    rw [card_S]
    exact div_le_div₀ (by positivity) (by exact_mod_cast h1) hp (by linarith)
  refine (pr_mono (q := fun x => x.1 ∈ bad ∨ x.2.1 ∈ bad ∨
    (x.1 ∉ bad ∧ x.2.1 ∉ bad) ∧ (f x.1 x.2.1 ((x.2.2 : C.S) • C.G)).2.2 = 0) fun x hx => by tauto).trans
    ((pr_or_le _ _).trans ((add_le_add (pr_prod_le_of_left fun _ => hb) ((pr_or_le _ _).trans (add_le_add
      (pr_prod_le_of_right fun _ => pr_prod_le_of_left fun _ => hb)
      (pr_prod_le_of_right (γ := N / (C.n - 1)) fun a => pr_prod_le_of_right fun b => ?_)))).trans_eq (by ring)))
  by_cases h : a ∉ bad ∧ b ∉ bad
  · exact (pr_mono fun _ => And.right).trans (h2 a h.1 b h.2)
  · exact pr_le_of_false (fun _ e => h e.1) (by positivity)

private theorem withFallback_congr {a b : C.S} {P : C.Point} (h : (f a b P).2.2 ≠ 0)
    (slow slow' : C.S → C.S → C.Point → C.Point × Bool) :
    withFallback f slow a b P = withFallback f slow' a b P := by simp [withFallback, h]

open Classical in
private noncomputable def exact (a b : C.S) (P : C.Point) : C.Point × Bool := (a • C.G + b • P, a • C.G + b • P = 0)

private theorem exact_isMul2 : IsMul2 (exact (C := C)) := fun _ _ _ _ => ⟨by simp [exact], fun _ => rfl⟩

/-- STATUS: For uniform scalars and a uniform finite point, the model of `mul2` over a right routine that meets
`Seldom2` returns what is specified, whatever stands in for the complete sum, except with probability at most
`(N + 2 E) / (n - 1)`. -/
theorem mul2Vartime_seldom (hf : IsSum2 f) (H : Seldom2 f E N) :
    pr (fun x : C.S × C.S × (C.S)ˣ =>
      let a := beBytes C.bytes x.1.val
      let b := beBytes C.bytes x.2.1.val
      let P := C.encodeXY ((x.2.2 : C.S) • C.G)
      ∃ slow, mul2With (withFallback f slow) a b P ≠ Api.mul2 C.toParams a b P) ≤ (N + 2 * E) / (C.n - 1) := by
  refine (pr_mono fun x ⟨slow, hx⟩ => by_contra fun hz => hx ?_).trans H.uniform
  rw [← mul2With_eq (withFallback_isMul2 hf exact_isMul2)]
  simp only [mul2With, loadPoint, decodeXY_eq_some_iff.2 ⟨unit_ne x.2.2, rfl⟩, Option.getD_some, scalar_be,
    withFallback_congr hz slow exact]

/-! ## ECDSA -/

theorem r_unique {d k e r s d' e' r' s' : C.S} (h : C.EcdsaSigns d k e r s)
    (h' : C.EcdsaSigns d' k e' r' s') : r = r' := by
  obtain ⟨⟨x, y, a, e1⟩, -⟩ := h
  obtain ⟨⟨x', y', a', e1'⟩, -⟩ := h'
  rw [← e1, ← e1', (a.unique a').1]

theorem nonce_eq {d e r s : C.S} {k : (C.S)ˣ} (h : C.EcdsaSigns d k e r s) :
    (k : C.S) = e * s⁻¹ + r * s⁻¹ * d := by
  have h0 := h.2.2.2
  have : e + r * d = k * s := by rw [h.2.1]; field_simp
  field_simp
  linear_combination -this

private theorem ratio_sq : (C.n : ℝ) * (C.n / (C.n - 1)) / (C.n - 1) ≤ 2 := by
  have hp := n_sub_one_pos (C := C)
  have h4 : (4 : ℝ) ≤ C.n := by
    have h := C.n_lower
    have : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)
    exact_mod_cast this.trans h.le
  rw [div_le_iff₀ hp, ← mul_div_assoc, div_le_iff₀ hp]
  nlinarith

variable {D : Type} [Fintype D] {δ : ℝ}

open Classical in
/-- The signature's two scalars and the key are as good as independent if the digest is random. -/
theorem Seldom2.ecdsa (H : Seldom2 f E N) (φ : D → C.S) (hδ : ∀ e, pr (φ · = e) ≤ δ) :
    pr (fun x : D × (C.S)ˣ × (C.S)ˣ => ∃ r s, C.EcdsaSigns x.2.1 x.2.2 (φ x.1) r s ∧
      (f (φ x.1 * s⁻¹) (r * s⁻¹) ((x.2.1 : C.S) • C.G)).2.2 = 0) ≤ 2 * δ * (N + 2 * E) := by
  let p : C.S × (C.S)ˣ × (C.S)ˣ → Prop := fun x => ∃ r s, C.EcdsaSigns x.2.1 x.2.2 x.1 r s ∧
    (f (x.1 * s⁻¹) (r * s⁻¹) ((x.2.1 : C.S) • C.G)).2.2 = 0
  have h0 : 0 ≤ δ := (pr_nonneg _).trans (hδ 0)
  have hp := n_sub_one_pos (C := C)
  let F : C.S × (C.S)ˣ × (C.S)ˣ → C.S × C.S × (C.S)ˣ := fun x =>
    if h : p x then (x.1 * h.choose_spec.choose⁻¹, h.choose * h.choose_spec.choose⁻¹, x.2.1) else (0, 0, 1)
  have h1 := pr_le_of_injOn (p := p)
    (q := fun x : C.S × C.S × (C.S)ˣ => (f x.1 x.2.1 ((x.2.2 : C.S) • C.G)).2.2 = 0) F
    (fun x hx => by simp only [F, hx, dite_true]; exact hx.choose_spec.choose_spec.2) fun x y hx hy e => by
      simp only [F, hx, hy, dite_true, Prod.mk.injEq] at e
      have sx := hx.choose_spec.choose_spec.1
      have sy := hy.choose_spec.choose_spec.1
      generalize hx.choose_spec.choose = s at *
      generalize hy.choose_spec.choose = s' at *
      generalize hx.choose = r at *
      generalize hy.choose = r' at *
      obtain ⟨e1, d, k⟩ := x
      obtain ⟨e2, d', k'⟩ := y
      dsimp only at e sx sy
      obtain ⟨a, b, rfl⟩ := e
      obtain rfl : k = k' := Units.ext (by rw [nonce_eq sx, nonce_eq sy, a, b])
      obtain rfl := r_unique sx sy
      obtain rfl : s = s' := inv_injective (mul_left_cancel₀ sx.2.2.1 b)
      rw [mul_right_cancel₀ (inv_ne_zero sx.2.2.2) a]
  refine (pr_through_le φ hδ p).trans ?_
  simp only [Fintype.card_prod, Nat.cast_mul, card_S, card_units] at h1 ⊢
  have hn : (0 : ℝ) < C.n := by linarith
  rw [show (C.n : ℝ) * (C.n * (C.n - 1)) / (C.n * ((C.n - 1) * (C.n - 1))) = C.n / (C.n - 1) by field_simp] at h1
  calc δ * C.n * pr p ≤ δ * C.n * (C.n / (C.n - 1) * ((N + 2 * E) / (C.n - 1))) := by
        gcongr; exact h1.trans (by gcongr; exact H.uniform)
    _ = C.n * (C.n / (C.n - 1)) / (C.n - 1) * δ * (N + 2 * E) := by ring
    _ ≤ _ := by gcongr; exact ratio_sq

theorem sign_ok {d k : (C.S)ˣ} {e rs : Bytes} (h : Api.ecdsaSign C.toParams (beBytes C.bytes (d : C.S).val)
    (beBytes C.bytes (k : C.S).val) e = (.ok, rs)) : ∃ r s, C.EcdsaSigns d k (C.scalar e) r s ∧
      rs = beBytes C.bytes r.val ++ beBytes C.bytes s.val ∧
      Api.ecdsaVerify C.toParams rs (C.encodeXY ((d : C.S) • C.G)) e = .ok := by
  have range (x : (C.S)ˣ) : 0 < beNat (beBytes C.bytes (x : C.S).val) ∧
      beNat (beBytes C.bytes (x : C.S).val) < C.n := by
    rw [beNat_beBytes (val_lt_bytes_S _)]
    exact ⟨Nat.pos_of_ne_zero fun e => x.ne_zero ((ZMod.val_eq_zero _).1 e), ZMod.val_lt _⟩
  have hv := (api_sign_verify h).2
  rw [api_mulBase, scalar_be, result, ite_eq_right (unit_ne d)] at hv
  by_cases hs : ∃ r s, C.EcdsaSigns (C.scalar (beBytes C.bytes (d : C.S).val))
    (C.scalar (beBytes C.bytes (k : C.S).val)) (C.scalar e) r s
  · obtain ⟨r, s, hs⟩ := hs
    rw [api_ecdsaSign (range d) (range k) hs] at h
    rw [scalar_be, scalar_be] at hs
    exact ⟨r, s, hs, (Prod.mk.inj h).2.symm, hv⟩
  · rw [api_ecdsaSign_retry (range d) (range k) hs] at h
    cases h

theorem verifyWith_congr (sh : Shell C) {u u' : C.S → C.S → C.Point → C.Point × Bool} {r s : C.S}
    (hr : r ≠ 0) (hs : s ≠ 0) {Q : C.Point} (hQ : Q ≠ 0) (e : Bytes)
    (h : u (C.scalar e * s⁻¹) (r * s⁻¹) Q = u' (C.scalar e * s⁻¹) (r * s⁻¹) Q) :
    sh.ecdsaVerifyWith u (beBytes C.bytes r.val ++ beBytes C.bytes s.val) (C.encodeXY Q) e =
      sh.ecdsaVerifyWith u' (beBytes C.bytes r.val ++ beBytes C.bytes s.val) (C.encodeXY Q) e := by
  have load {x : C.S} (hx : x ≠ 0) : sh.loadStrict (beBytes C.bytes x.val) = (x, true) := by
    rw [loadStrict, scalar_be, beNat_beBytes (val_lt_bytes_S _),
      ite_eq_left ⟨Nat.pos_of_ne_zero fun e => hx ((ZMod.val_eq_zero _).1 e), ZMod.val_lt _⟩]
  simp only [ecdsaVerifyWith, List.take_left' (length_beBytes _ _), List.drop_left' (length_beBytes _ _), load hr,
    load hs, loadPoint, decodeXY_eq_some_iff.2 ⟨hQ, rfl⟩, Option.getD_some, sh.inv_eq s hs, h]

/-- STATUS: For a uniform key `d`, a uniform nonce `k` and an independent digest of which no residue modulo `n` has a
probability above `δ`, the model of the variable-time `ecdsaVerify` over a right routine that meets `Seldom2` accepts what
`ecdsa_sign` wrote, whatever stands in for the complete sum, except with probability at most
`2 δ (N + 2 E)`. -/
theorem ecdsaVerify_seldom (hf : IsSum2 f) (H : Seldom2 f E N) (sh : Shell C) (digest : D → Bytes)
    (hδ : ∀ e, pr (fun y => C.scalar (digest y) = e) ≤ δ) :
    pr (fun x : D × (C.S)ˣ × (C.S)ˣ => ∃ rs slow,
      Api.ecdsaSign C.toParams (beBytes C.bytes (x.2.1 : C.S).val) (beBytes C.bytes (x.2.2 : C.S).val)
        (digest x.1) = (.ok, rs) ∧
      sh.ecdsaVerifyWith (withFallback f slow) rs (C.encodeXY ((x.2.1 : C.S) • C.G)) (digest x.1) ≠ .ok) ≤
      2 * δ * (N + 2 * E) := by
  refine (pr_mono fun x ⟨rs, slow, h1, h2⟩ => ?_).trans (H.ecdsa _ hδ)
  obtain ⟨r, s, hs, rfl, hv⟩ := sign_ok h1
  refine ⟨r, s, hs, by_contra fun hz => h2 ?_⟩
  rw [verifyWith_congr sh hs.2.2.1 hs.2.2.2 (unit_ne _) _ (withFallback_congr hz slow sh.jacMul2),
    ecdsaVerifyVartime_eq hf sh (by simp [two_mul]), hv]

variable {g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C}

private theorem prepared_parts {P : C.Point} (hP : P ≠ 0) :
    (prepare C.toParams (C.encodeXY P)).take (2 * C.bytes) = C.encodeXY P ∧
    loadPoint C ((prepare C.toParams (C.encodeXY P)).drop (2 * C.bytes)) =
      ((2 : ℤ) ^ halfBits C.toParams • P, true) := by
  have hd := decodeXY_eq_some_iff.2 ⟨hP, rfl⟩
  have hk : C.scalar (beBytes C.bytes (2 ^ halfBits C.toParams)) = 2 ^ halfBits C.toParams := by
    rw [scalar, beNat_beBytes (halfBits_ok.2.trans_lt C.n_lt_bytes)]; simp
  have h0 : (2 : C.S) ^ halfBits C.toParams • P ≠ 0 := smul_ne_zero (pow_ne_zero _ C.two_ne_zero_S) hP
  refine ⟨List.take_left' (length_encodeXY P), ?_⟩
  rw [prepare, List.drop_left' (length_encodeXY P), api_mul _ hd, hk, result, ite_eq_right h0, loadPoint,
    decodeXY_eq_some_iff.2 ⟨h0, rfl⟩, ← intCast_smul]
  simp

/-- STATUS: Over a right routine for four multiples whose sum on a prepared point meets `Seldom2`, and whatever stands in for the
complete sum, the model of `mul2_prepared_vartime` is right on uniform scalars and points except with probability at most
`(N + 2 E) / (n - 1)`, and that of `ecdsa_verify_prepared` accepts what `ecdsa_sign` wrote, for a uniform key and nonce and an independent
digest of which no residue has a probability above `δ`, except with probability at most `2 δ (N + 2 E)`. -/
theorem prepared_seldom (hg : IsSum4 (halfBits C.toParams) g)
    (H : Seldom2 (preparedSum (halfBits C.toParams) g) E N) (digest : D → Bytes)
    (hδ : ∀ e, pr (fun y => C.scalar (digest y) = e) ≤ δ) :
    pr (fun x : C.S × C.S × (C.S)ˣ =>
      let a := beBytes C.bytes x.1.val
      let b := beBytes C.bytes x.2.1.val
      let P := C.encodeXY ((x.2.2 : C.S) • C.G)
      ∃ slow, mul2Prepared slow (halfBits C.toParams) g a b (prepare C.toParams P) ≠ Api.mul2 C.toParams a b P) ≤
      (N + 2 * E) / (C.n - 1) ∧
    ∀ sh : Shell C, pr (fun x : D × (C.S)ˣ × (C.S)ˣ => ∃ rs slow,
      Api.ecdsaSign C.toParams (beBytes C.bytes (x.2.1 : C.S).val) (beBytes C.bytes (x.2.2 : C.S).val)
        (digest x.1) = (.ok, rs) ∧
      ecdsaVerifyPrepared slow (halfBits C.toParams) g sh rs
        (prepare C.toParams (C.encodeXY ((x.2.1 : C.S) • C.G))) (digest x.1) ≠ .ok) ≤ 2 * δ * (N + 2 * E) := by
  have hf := preparedSum_isSum2 hg halfBits_ok.1 halfBits_ok.2
  refine ⟨le_trans (pr_mono fun x ⟨slow, hx⟩ => ⟨slow, fun e => hx ?_⟩) (mul2Vartime_seldom hf H),
    fun sh => le_trans (pr_mono fun x ⟨rs, slow, h1, h2⟩ => ⟨rs, slow, h1, fun e => h2 ?_⟩)
      (ecdsaVerify_seldom hf H sh digest hδ)⟩
  · rw [← e]
    simp only [mul2Prepared, prepared_parts (unit_ne x.2.2), ite_true]
    simp only [mul2With, loadPoint, decodeXY_eq_some_iff.2 ⟨unit_ne x.2.2, rfl⟩, Option.getD_some, withFallback,
      preparedSum]
  · rw [← e]
    simp only [ecdsaVerifyPrepared, prepared_parts (unit_ne x.2.1), ite_true]
    simp only [ecdsaVerifyWith, loadPoint, decodeXY_eq_some_iff.2 ⟨unit_ne x.2.1, rfl⟩, Option.getD_some,
      withFallback, preparedSum]

/-- STATUS: A uniform digest of `l` bytes gives through `digest_to_e` no residue with a probability above `1 / n + 2^-b`, where
`b` is the smaller of `8 l` and the length of `n` in bits. -/
theorem pr_digest_eq (l : ℕ) (e : C.S) : pr (fun y : Fin (256 ^ l) =>
    C.scalar (digestToE C.toParams (beBytes l y)) = e) ≤ 1 / C.n + 1 / 2 ^ min (8 * l) C.bits := by
  have := Curve.Schnorr.pr_natCast_eq (N := 2 ^ min (8 * l) C.bits) (n := C.n) (by positivity) e
  push_cast at this
  have hl : 2 ^ min (8 * l) C.bits * 2 ^ (8 * l - C.bits) = 256 ^ l := by
    rw [← pow_add, show 256 = 2 ^ 8 from rfl, ← pow_mul]; congr 1; omega
  rw [← pr_equiv (finProdFinEquiv.trans (finCongr hl))]
  refine pr_prod_le_of_left fun z => le_trans (pr_mono fun y hy => ?_) this
  obtain ⟨h1, h2⟩ := Exec.bits2int_spec C.toParams (beBytes l (finCongr hl (finProdFinEquiv (y, z))))
  rw [Equiv.trans_apply, digestToE, scalar, beNat_beBytes (h1.trans_le (by
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos C.bits_le)), h2,
    beNat_beBytes (Fin.is_lt _), length_beBytes, finCongr_apply_coe, finProdFinEquiv_apply_val,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt z.2, zero_add] at hy
  exact hy

theorem numbers {b k X : ℕ} (h1 : 4 * X * 2 ^ k ≤ C.n) (h2 : 4 * X * 2 ^ k ≤ 2 ^ b) :
    (X : ℝ) / (C.n - 1) ≤ 1 / 2 ^ k ∧ 2 * (1 / C.n + 1 / 2 ^ b : ℝ) * X ≤ 1 / 2 ^ k := by
  have hp := n_sub_one_pos (C := C)
  have h3 : (2 : ℝ) < C.n := by exact_mod_cast C.two_lt_n
  have a : (4 : ℝ) * X * 2 ^ k ≤ C.n := by exact_mod_cast h1
  have a' : (4 : ℝ) * X * 2 ^ k ≤ 2 ^ b := by exact_mod_cast h2
  have hX : (0 : ℝ) ≤ X * 2 ^ k := by positivity
  have c {N : ℝ} (hN : 0 < N) (h : 4 * X * 2 ^ k ≤ N) : 4 * X / N ≤ 1 / 2 ^ k := by
    rw [div_le_div_iff₀ hN (by positivity)]; linarith
  refine ⟨by rw [div_le_div_iff₀ hp (by positivity)]; linarith, ?_⟩
  have := add_le_add (c (by linarith) a) (c (by positivity) a')
  rw [show 2 * (1 / C.n + 1 / 2 ^ b : ℝ) * X = (4 * X / C.n + 4 * X / 2 ^ b) / 2 by ring]
  linarith

/-- STATUS: Over a right routine for `a G + b P` that meets `Seldom2`, the models of `mul2` (uniform scalars and point)
and `ecdsaVerify` (independent uniform key, nonce and digest of `l` bytes) need the complete sum with probability at
most `2^-k`, if `4 (N + 2 E) 2^k` is at most `n` and `2^b`, `b` the smaller of `8 l` and the length of `n`. -/
theorem rareTwo (hf : IsSum2 f) (H : Seldom2 f E N) {l k : ℕ} (h1 : 4 * (N + 2 * E) * 2 ^ k ≤ C.n)
    (h2 : 4 * (N + 2 * E) * 2 ^ k ≤ 2 ^ min (8 * l) C.bits) : RareTwo f l (1 / 2 ^ k) := by
  have := numbers h1 h2
  push_cast at this
  exact ⟨(mul2Vartime_seldom hf H).trans this.1,
    fun sh => (ecdsaVerify_seldom hf H sh _ (pr_digest_eq l)).trans this.2⟩

theorem rarePrepared (hg : IsSum4 (halfBits C.toParams) g) (H : Seldom2 (preparedSum (halfBits C.toParams) g) E N)
    {l k : ℕ} (h1 : 4 * (N + 2 * E) * 2 ^ k ≤ C.n) (h2 : 4 * (N + 2 * E) * 2 ^ k ≤ 2 ^ min (8 * l) C.bits) :
    RarePrepared g l (1 / 2 ^ k) := by
  have := numbers h1 h2
  push_cast at this
  exact ⟨(prepared_seldom hg H _ (pr_digest_eq l)).1.trans this.1,
    fun sh => ((prepared_seldom hg H _ (pr_digest_eq l)).2 sh).trans this.2⟩

/-- A routine that never decides is caught: some stand-in gives a wrong answer on every input. -/
example {l : ℕ} : ¬ RareTwo (fun (_ _ : C.S) (_ : C.Point) => ((0, 0, 0) : Fast C)) l (1 / 2) := by
  intro h
  refine absurd (le_trans (pr_mono (p := fun _ => True) fun x _ => ?_) h.1) (by simp [pr, ind]; norm_num)
  by_contra! hc
  have := (hc fun _ _ _ => (C.G, true)).trans (hc fun _ _ _ => (C.G, false)).symm
  simp [mul2With, withFallback, finish, loadPoint, pub, decodeXY_eq_some_iff.2 ⟨unit_ne x.2.2, rfl⟩] at this

example {l : ℕ} : ¬ RarePrepared (C := C) (fun _ _ _ _ _ _ _ => (0, 0, 0)) l (1 / 2) := by
  intro h
  refine absurd (le_trans (pr_mono (p := fun _ => True) fun x _ => ?_) h.1) (by simp [pr, ind]; norm_num)
  by_contra! hc
  have := (hc fun _ _ _ => (C.G, true)).trans (hc fun _ _ _ => (C.G, false)).symm
  simp only [mul2Prepared, pub, prepared_parts (unit_ne x.2.2), ite_true] at this
  simp [mul2With, withFallback, preparedSumWith, finish, loadPoint, decodeXY_eq_some_iff.2 ⟨unit_ne x.2.2, rfl⟩] at this

end NistP.Vartime
