import NistP.Protocol.Undecided
import NistP.Protocol.Lattice

/-!
# How often checks with half-size scalars need their complete sum

The bounds hold for every challenge that is fixed independently of key and nonce, as one from a random oracle is, and
whose proposal for the short pair is right and fits. There are two counts. `Seldom4` lists relations that depend on the
challenge alone, some `2^30 √n` of them; this size comes from the way of counting. `SeldomKey` fixes all scalars first and has
some `2^50` points, for proposals in lowest terms that are not tiny.

The proposal is a hypothesis. Euclid's algorithm meets it for all challenges but a few (`euclidHint_ok`,
`euclidHint_lowest`). The method's reduction is another routine, and no theorem here speaks of it. It works on top words; it
stalls at a large quotient (`NistP.Protocol.LargeQuotient` counts such challenges) and can return a number that is a bit longer than
Euclid's. Both are far more likely than anything bounded here.
-/
namespace NistP.Vartime
open Finset Curve Shell Api ByteGame
open scoped BigOperators
variable {C : Curve} {g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C} {D : Type} [Fintype D] {δ : ℝ}

variable {h M E N : ℕ} {dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop} {su : Hint → C.S → C.S → C.Point → C.Point → Setup C}
  {fits : Hint → Prop}

/-- For proposals that are right and fit, the numbers for the two points and the target depend on the proposal alone and
lie in `dom`. -/
def Fitted (su : Hint → C.S → C.S → C.Point → C.Point → Setup C) (fits : Hint → Prop)
    (dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop) : Prop :=
  ∀ x e, x.Good e → fits x → ∃ k₀ k₁ τ, dom k₀ k₁ τ ∧ (k₀ - τ.1 = -(x.sign * x.u) ∧ k₁ - τ.2.1 = -x.v) ∧
    ∀ s A R, (su x s e A R).good = true ∧ (su x s e A R).k₀ = k₀ ∧ (su x s e A R).k₁ = k₁ ∧
      (su x s e A R).target = τ.1 • A + τ.2.1 • R + τ.2.2 • C.G ∧ (su x s e A R).t = x.v * s + τ.2.2 ∧
      (su x s e A R).Sound s e A R

private theorem sign_cases (x : Hint) : x.sign = 1 ∨ x.sign = -1 := by unfold Hint.sign; split <;> simp

private theorem cast_lt {a l : ℕ} (h : a < 2 ^ l) : (a : ℤ) < 2 ^ l := by exact_mod_cast h

theorem plain_fitted (l : ℕ) : Fitted (C := C) plainSetup (·.Fits l) (plainDom l) := by
  intro x e hx ⟨h1, h2, h3⟩
  have := cast_lt h1
  have := cast_lt h2
  have := hx.1
  refine ⟨-(x.sign * x.u), -(x.v - 1), _, ⟨?_, ?_, ?_, rfl⟩, ⟨by ring, by ring⟩, fun s A R =>
    ⟨decide_eq_true hx, rfl, rfl, by simp [plainSetup], by simp [plainSetup], (setup_sound x s e A R).1 (decide_eq_true hx)⟩⟩
  · rcases sign_cases x with e | e <;> rw [e, abs_le] <;> omega
  · rw [abs_le]; omega
  · rcases sign_cases x with e | e <;> rw [e] <;> omega

theorem odd_fitted (l : ℕ) : Fitted (C := C) oddSetup (·.Fits l) (oddDom l) := by
  intro x e hx ⟨h1, h2, h3⟩
  have := cast_lt h1
  have := cast_lt h2
  have := hx.1
  have sound (s A R) (hg : (oddSetup x s e A R).good = true) := (setup_sound x s e A R).2 hg
  by_cases hu : x.u % 2 = 0
  · refine ⟨-(x.sign * (x.u + 1)), -x.v, (-x.sign, 0, 0), ⟨?_, ?_, ?_, by omega, ?_⟩, ⟨by ring, by ring⟩,
      fun s A R => ?_⟩
    · rcases sign_cases x with e | e <;> rw [e, abs_le] <;> omega
    · rw [abs_le]; omega
    · rcases sign_cases x with e | e <;> rw [e] <;> omega
    · rcases sign_cases x with e | e <;> simp [e]
    · have hg : (oddSetup x s e A R).good = true := by
        simp only [oddSetup, hu, ite_true]; exact decide_eq_true ⟨hx, by omega⟩
      refine ⟨hg, by simp [oddSetup, hu], by simp [oddSetup, hu], ?_, by simp [oddSetup, hu], sound s A R hg⟩
      simp only [oddSetup, hu, ite_true, Hint.sign]
      split <;> simp
  by_cases hv : x.v % 2 = 0
  · refine ⟨-(x.sign * x.u), -(x.v - 1), (0, 1, 0), ⟨?_, ?_, ?_, by omega, by simp⟩, ⟨by ring, by ring⟩,
      fun s A R => ?_⟩
    · rcases sign_cases x with e | e <;> rw [e, abs_le] <;> omega
    · rw [abs_le]; omega
    · rcases sign_cases x with e | e <;> rw [e] <;> omega
    · have hg : (oddSetup x s e A R).good = true := by
        simp only [oddSetup, hu, hv, ite_true, ite_false]; exact decide_eq_true hx
      exact ⟨hg, by simp [oddSetup, plainSetup, hu, hv], by simp [oddSetup, plainSetup, hu, hv],
        by simp [oddSetup, plainSetup, hu, hv], by simp [oddSetup, plainSetup, hu, hv], sound s A R hg⟩
  · refine ⟨-(x.sign * x.u), -x.v, (0, 0, 1), ⟨?_, ?_, ?_, by omega, by simp⟩, ⟨by ring, by ring⟩,
      fun s A R => ?_⟩
    · rcases sign_cases x with e | e <;> rw [e, abs_le] <;> omega
    · rw [abs_le]; omega
    · rcases sign_cases x with e | e <;> rw [e] <;> omega
    · have hg : (oddSetup x s e A R).good = true := by
        simp only [oddSetup, hu, hv, ite_false]; exact decide_eq_true hx
      exact ⟨hg, by simp [oddSetup, hu, hv], by simp [oddSetup, hu, hv], by simp [oddSetup, hu, hv],
        by simp [oddSetup, hu, hv], sound s A R hg⟩

theorem Fitted.lowest (hs : Fitted su fits dom) (w : ℕ) :
    Fitted su (fun x => fits x ∧ x.Lowest w) (lowestDom dom w) := by
  intro x e hx ⟨hf, h1, h2⟩
  obtain ⟨k₀, k₁, τ, hτ, ⟨a, b⟩, hs⟩ := hs x e hx hf
  refine ⟨k₀, k₁, τ, ⟨hτ, ?_, ?_⟩, ⟨a, b⟩, hs⟩ <;> rw [a, b]
  · have := Nat.isCoprime_iff_coprime.2 h1
    rcases sign_cases x with e | e <;> rw [e]
    exacts [by rw [one_mul]; exact this.neg_neg, by rw [neg_one_mul, neg_neg]; exact this.neg_right]
  · rcases sign_cases x with e | e <;> simp only [e, one_mul, neg_mul, abs_neg, Nat.abs_cast] <;> exact_mod_cast h2

/-- STATUS: Under `Seldom4`, with a set-up whose numbers and targets lie in its domain (`Fitted`), for a challenge whose proposal
is right and fits there are at most `M` relations, none trivial, such that a true equation on finite points is left inconclusive
only if one of them holds between the key, `R` and `G`. -/
theorem Seldom4.relations (H : Seldom4 h g dom M) (hs : Fitted su fits dom) {x : Hint} {e : C.S} (hx : x.Good e)
    (hf : fits x) : ∃ S : Finset (C.S × C.S × C.S), #S ≤ M ∧ 0 ∉ S ∧ ∀ s A R, A ≠ 0 → R ≠ 0 →
      s • C.G = R + e • A → halfEquation h g (su x s e A R) A R = none →
      ∃ r ∈ S, r.1 • A + r.2.1 • R + r.2.2 • C.G = 0 := by
  obtain ⟨k₀, k₁, τ, hτ, -, hs⟩ := hs x e hx hf
  obtain ⟨S, h1, h2, h3⟩ := H k₀ k₁ τ hτ
  refine ⟨S, h1, h2, fun s A R hA hR he hz => ?_⟩
  obtain ⟨a, b, c, d, -, -, -, sound⟩ := hs s A R
  refine h3 (su x s e A R).t A R hA hR (by rw [← b, ← c, ← d]; exact sound.2 he) ?_
  simp only [halfEquation, a, b, c] at hz
  split at hz
  · assumption
  · cases hz

/-- For every right proposal that fits, the set-up is sound, and an honest equation is left inconclusive with probability at
most `M / (n - 1)`. -/
def SeldomHonest (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C)
    (su : Hint → C.S → C.S → C.Point → C.Point → Setup C) (fits : Hint → Prop) (M : ℕ) : Prop :=
  ∀ x e, x.Good e → fits x → (∀ s A R, (su x s e A R).Sound s e A R) ∧
    pr (fun y : (C.S)ˣ × (C.S)ˣ => halfEquation h g (su x (y.2 + e * y.1) e ((y.1 : C.S) • C.G) ((y.2 : C.S) • C.G))
      ((y.1 : C.S) • C.G) ((y.2 : C.S) • C.G) = none) ≤ M / (C.n - 1)

theorem Seldom4.honest (H : Seldom4 h g dom M) (hs : Fitted su fits dom) : SeldomHonest h g su fits M := by
  intro x e hx hf
  obtain ⟨S, h1, h2, h3⟩ := H.relations hs hx hf
  obtain ⟨_, _, _, -, -, hs⟩ := hs x e hx hf
  refine ⟨fun s A R => (hs s A R).2.2.2.2.2, (pr_mono fun y hy => ?_).trans ((pr_pair_any S h2).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast h1) n_sub_one_pos.le))⟩
  obtain ⟨r, hr, e⟩ := h3 _ _ _ (unit_ne y.1) (unit_ne y.2) (by module) hy
  exact ⟨r, hr, ((smul_eq_zero_iff _ C.G).1 (by rw [← e]; module)).resolve_right C.G_ne_zero⟩

theorem SeldomKey.honest (H : SeldomKey h g dom E N) (hs : Fitted su fits dom) :
    SeldomHonest h g su fits (2 * (N + E)) := by
  classical
  intro x e hx hf
  obtain ⟨k₀, k₁, τ, hτ, -, hs⟩ := hs x e hx hf
  obtain ⟨bad, h1, h2⟩ := H k₀ k₁ τ hτ
  choose! S h3 h4 using h2
  refine ⟨fun s A R => (hs s A R).2.2.2.2.2, ?_⟩
  have hv : (x.v : C.S) ≠ 0 := (natCast_S_ne_zero_iff hx.2.1).2 hx.1
  have hp := n_sub_one_pos (C := C)
  have h2n : (2 : ℝ) < C.n := by exact_mod_cast C.two_lt_n
  refine (pr_le_of_injOn (q := fun z : C.S × (C.S)ˣ => z.1 ∈ bad ∨ z.1 ∉ bad ∧ (z.2 : C.S) • C.G ∈ S z.1)
    (fun y => (x.v * (y.2 + e * y.1) + τ.2.2, y.1)) (fun y hy => ?_) fun y y' _ _ he => ?_).trans ?_
  · refine (em _).imp_right fun hb => ⟨hb, by_contra fun hS => ?_⟩
    obtain ⟨a, b, c, d, t, -, -, sound⟩ := hs (y.2 + e * y.1) ((y.1 : C.S) • C.G) ((y.2 : C.S) • C.G)
    refine h4 _ hb _ hS _ (unit_ne y.1) (unit_ne y.2) (by rw [← t, ← b, ← c, ← d]; exact sound.2 (by module)) ?_
    simp only [halfEquation, a, b, c, t] at hy
    split at hy
    · assumption
    · cases hy
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    refine Prod.ext e2 (Units.ext ?_)
    rw [e2] at e1
    exact add_right_cancel (mul_left_cancel₀ hv (add_right_cancel e1))
  have a : pr (fun z : C.S × (C.S)ˣ => z.1 ∈ bad) ≤ E / (C.n - 1) := pr_prod_le_of_left fun _ => by
    refine (pr_le_of_subset (S := bad) fun _ => id).trans ?_
    rw [card_S]
    exact div_le_div₀ (by positivity) (by exact_mod_cast h1) hp (by linarith)
  have b : pr (fun z : C.S × (C.S)ˣ => z.1 ∉ bad ∧ (z.2 : C.S) • C.G ∈ S z.1) ≤ N / (C.n - 1) :=
    pr_prod_le_of_right fun t => by
      by_cases ht : t ∈ bad
      · exact pr_le_of_false (fun _ e => e.1 ht) (by positivity)
      exact (pr_mono fun _ => And.right).trans ((pr_point_mem (S t)).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.2 (h3 t ht)) hp.le))
  simp only [Fintype.card_prod, Nat.cast_mul, card_S, card_units]
  calc _ ≤ 2 * (E / (C.n - 1) + N / (C.n - 1) : ℝ) :=
        mul_le_mul (by rw [mul_div_mul_right _ _ hp.ne', div_le_iff₀ hp]; linarith)
          ((pr_or_le _ _).trans (add_le_add a b)) (pr_nonneg _) two_pos.le
    _ = _ := by push_cast; ring

private theorem decided {x : Hint} {s e : C.S} {A R : C.Point} (hg : IsSum4 h g) (H : SeldomHonest h g su fits M)
    (hx : x.Good e) (hf : fits x) (hA : A ≠ 0) (hR : R ≠ 0) (he : s • C.G = R + e • A)
    (hz : halfEquation h g (su x s e A R) A R ≠ none) : halfEquation h g (su x s e A R) A R = some true := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hz
  rw [hb, (halfEquation_sound hg hA hR (fun _ => (H x e hx hf).1 s A R) hb).2 he]

theorem schnorrCheck_seldom (hg : IsSum4 h g) (H : SeldomHonest h g su fits M)
    (hint : C.S → Hint) (e : Bytes) (hx : (hint (C.scalar e)).Good (C.scalar e)) (hf : fits (hint (C.scalar e))) :
    pr (fun y : (C.S)ˣ × (C.S)ˣ => ∃ slow, schnorrCheck slow h g (fun s e => su (hint e) s e)
      (some ((y.1 : C.S) • C.G)) (beBytes C.bytes (y.2 + C.scalar e * y.1 : C.S).val) e
      (C.encodeC ((y.2 : C.S) • C.G)) ≠ .ok) ≤ M / (C.n - 1) := by
  refine (pr_mono fun y ⟨slow, hy⟩ => by_contra fun hz => hy ?_).trans (H _ _ hx hf).2
  have := decided hg H hx hf (unit_ne y.1) (unit_ne y.2) (by module) hz
  simp only [schnorrCheck, decodeC_eq_some_iff.2 ⟨unit_ne y.2, rfl⟩, halfCheck, scalar_be, this,
    beNat_beBytes (val_lt_bytes_S _), ZMod.val_lt, Option.getD_some, and_self, ite_true]

open Classical in
/-- With a random digest the number `-r / s` of a signature is as good as independent of key and nonce. -/
theorem pr_challenge (φ : D → C.S) (hδ : ∀ e, pr (φ · = e) ≤ δ) (q : C.S × (C.S)ˣ × (C.S)ˣ → Prop) :
    pr (fun x : D × (C.S)ˣ × (C.S)ˣ => ∃ r s, C.EcdsaSigns x.2.1 x.2.2 (φ x.1) r s ∧ q (-(r * s⁻¹), x.2)) ≤
      δ * C.n * pr q := by
  let p : C.S × (C.S)ˣ × (C.S)ˣ → Prop := fun x => ∃ r s, C.EcdsaSigns x.2.1 x.2.2 x.1 r s ∧ q (-(r * s⁻¹), x.2)
  have h1 := pr_le_of_injOn (p := p) (q := q)
    (fun x => if h : p x then (-(h.choose * h.choose_spec.choose⁻¹), x.2) else (0, 1, 1))
    (fun x hx => by simp only [hx, dite_true]; exact hx.choose_spec.choose_spec.2) fun x y hx hy e => by
      simp only [hx, hy, dite_true, Prod.mk.injEq, neg_inj] at e
      have sx := hx.choose_spec.choose_spec.1
      have sy := hy.choose_spec.choose_spec.1
      generalize hx.choose_spec.choose = s at *
      generalize hy.choose_spec.choose = s' at *
      generalize hx.choose = r at *
      generalize hy.choose = r' at *
      obtain ⟨e1, d, k⟩ := x
      obtain ⟨e2, y⟩ := y
      dsimp only at e sx sy
      obtain ⟨b, rfl⟩ := e
      obtain rfl := r_unique sx sy
      obtain rfl : s = s' := inv_injective (mul_left_cancel₀ sx.2.2.1 b)
      rw [mul_right_cancel₀ (inv_ne_zero sx.2.2.2) (add_right_cancel ((nonce_eq sx).symm.trans (nonce_eq sy)))]
  rw [div_self (by exact_mod_cast Fintype.card_pos.ne'), one_mul] at h1
  have h0 : 0 ≤ δ := (pr_nonneg _).trans (hδ 0)
  refine (pr_through_le φ hδ p).trans ?_
  rw [card_S]
  gcongr

private theorem ecdsaVerifyEven_guess (hg : IsSum4 h g) (H : SeldomHonest h g su fits M)
    (hint : C.S → Hint) (sh : Shell C) (digest : D → Bytes)
    (hδ : ∀ e, pr (fun y => C.scalar (digest y) = e) ≤ δ) :
    pr (fun x : D × (C.S)ˣ × (C.S)ˣ => ∃ rs slow,
      Api.ecdsaSign C.toParams (beBytes C.bytes (x.2.1 : C.S).val) (beBytes C.bytes (x.2.2 : C.S).val)
        (digest x.1) = (.ok, rs) ∧ C.decodeC (2 :: rs.take C.bytes) = some ((x.2.2 : C.S) • C.G) ∧
      (let c := -(C.scalar (rs.take C.bytes) * (C.scalar (rs.drop C.bytes))⁻¹)
       (hint c).Good c ∧ fits (hint c)) ∧
      sh.ecdsaVerifyWith (guessEven slow h g (fun s e => su (hint e) s e) (rs.take C.bytes)) rs
        (C.encodeXY ((x.2.1 : C.S) • C.G)) (digest x.1) ≠ .ok) ≤ 2 * δ * M := by
  let q : C.S × (C.S)ˣ × (C.S)ˣ → Prop := fun x => ((hint x.1).Good x.1 ∧ fits (hint x.1)) ∧
    halfEquation h g (su (hint x.1) (x.2.2 + x.1 * x.2.1) x.1 ((x.2.1 : C.S) • C.G) ((x.2.2 : C.S) • C.G))
      ((x.2.1 : C.S) • C.G) ((x.2.2 : C.S) • C.G) = none
  have h0 : 0 ≤ δ := (pr_nonneg _).trans (hδ 0)
  have hp := n_sub_one_pos (C := C)
  have hq : pr q ≤ M / (C.n - 1) := pr_prod_le_of_right fun c => by
    by_cases hc : (hint c).Good c ∧ fits (hint c)
    · exact (pr_mono fun _ => And.right).trans (H _ _ hc.1 hc.2).2
    · exact pr_le_of_false (fun _ e => hc e.1) (by positivity)
  refine le_trans (pr_mono ?_) (le_trans (pr_challenge _ hδ q) ?_)
  · rintro x ⟨rs, slow, h1, h2, h3, h4⟩
    obtain ⟨r, s, hs', rfl, hv⟩ := sign_ok h1
    rw [List.take_left' (length_beBytes _ _)] at h2 h3 h4
    rw [List.drop_left' (length_beBytes _ _), scalar_be, scalar_be] at h3
    have hk := nonce_eq hs'
    have hu : (x.2.2 : C.S) + -(r * s⁻¹) * x.2.1 = C.scalar (digest x.1) * s⁻¹ := by rw [hk]; ring
    refine ⟨r, s, hs', h3, by_contra fun hz => h4 ?_⟩
    have := decided hg H h3.1 h3.2 (unit_ne x.2.1) (unit_ne x.2.2) (by module) hz
    rw [hu] at this
    rw [verifyWith_congr sh (u' := sh.jacMul2) hs'.2.2.1 hs'.2.2.2 (unit_ne _) _ ?_,
      sh.ecdsaVerifyWith_eq sh.jacMul2_isMul2 (by simp [two_mul]), hv]
    have e : (C.scalar (digest x.1) * s⁻¹) • C.G + (r * s⁻¹) • (x.2.1 : C.S) • C.G = (x.2.2 : C.S) • C.G := by
      rw [hk]; module
    obtain ⟨j1, j2⟩ := sh.jacMul2_isMul2 (C.scalar (digest x.1) * s⁻¹) (r * s⁻¹) _ (unit_ne x.2.1)
    rw [e] at j1 j2
    simp only [guessEven, h2, this, ite_true]
    exact Prod.ext (j2 (unit_ne _)).symm (by simpa [unit_ne x.2.2] using j1.symm)
  · have h4 : (2 : ℝ) < C.n := by exact_mod_cast C.two_lt_n
    calc δ * C.n * pr q ≤ δ * C.n * (M / (C.n - 1)) := by gcongr
      _ = C.n / (C.n - 1) * δ * M := by ring
      _ ≤ _ := by gcongr; rw [div_le_iff₀ hp]; linarith

private theorem pr_abscissa_large : pr (fun k : (C.S)ˣ => C.n ≤ C.xNat ((k : C.S) • C.G)) ≤
    2 * (C.p - C.n : ℕ) / (C.n - 1) := by
  classical
  refine (pr_mono (q := fun k : (C.S)ˣ => ∃ y ∈ ({2, 3} : Finset UInt8) ×ˢ Ico C.n C.p,
    C.encodeC ((k : C.S) • C.G) = y.1 :: beBytes C.bytes y.2) fun k hk => ?_).trans
    ((pr_exists_finset_le _ (γ := 1 / (C.n - 1)) fun y _ => ?_).trans ?_)
  · obtain ⟨x, y, a⟩ := exists_isAff (unit_ne k)
    rw [xNat_of_isAff a] at hk
    refine ⟨(_, x.val), mem_product.2 ⟨?_, mem_Ico.2 ⟨hk, ZMod.val_lt x⟩⟩, encodeC_of_isAff a⟩
    show (if y.val % 2 = 1 then (3 : UInt8) else 2) ∈ _
    split <;> simp
  · rw [← card_units]
    exact pr_le_of_unique fun a b ha hb =>
      Units.ext ((Curve.smul_left_inj C.G_ne_zero).1 (encodeC_injective (ha.trans hb.symm)))
  · rw [mul_one_div, card_product, Nat.card_Ico, card_pair (by decide)]
    push_cast; exact le_rfl

private theorem guess_right {d k : (C.S)ˣ} {e rs : Bytes} (h : Api.ecdsaSign C.toParams
    (beBytes C.bytes (d : C.S).val) (beBytes C.bytes (k : C.S).val) e = (.ok, rs))
    (h2 : (C.encodeC ((k : C.S) • C.G)).head? = some 2) (hx : C.xNat ((k : C.S) • C.G) < C.n) :
    C.decodeC (2 :: rs.take C.bytes) = some ((k : C.S) • C.G) := by
  obtain ⟨r, s, ⟨⟨x, y, a, e1⟩, -⟩, rfl, -⟩ := sign_ok h
  rw [xNat_of_isAff a] at hx
  rw [encodeC_of_isAff a, List.head?_cons, Option.some.injEq] at h2
  rw [List.take_left' (length_beBytes _ _), decodeC_eq_some_iff, encodeC_of_isAff a, h2, ← e1, ZMod.val_cast_of_lt hx]
  exact ⟨unit_ne k, rfl⟩

private theorem even_neg {k : (C.S)ˣ} (h : (C.encodeC ((k : C.S) • C.G)).head? ≠ some 2) :
    (C.encodeC (((-k : (C.S)ˣ) : C.S) • C.G)).head? = some 2 ∧
      C.xNat (((-k : (C.S)ˣ) : C.S) • C.G) = C.xNat ((k : C.S) • C.G) := by
  obtain ⟨x, y, a⟩ := exists_isAff (unit_ne k)
  have e : ((-k : (C.S)ˣ) : C.S) • C.G = -((k : C.S) • C.G) := by rw [Units.val_neg]; module
  rw [e, xNat_of_isAff a, xNat_of_isAff a.neg, encodeC_of_isAff a.neg]
  rw [encodeC_of_isAff a] at h
  refine ⟨?_, rfl⟩
  have hp := C.p_mod_four
  have hy := ZMod.val_lt y
  have h1 : y.val % 2 = 1 := by by_contra hc; simp [hc] at h
  have : (-y).val = C.p - y.val := by
    rw [ZMod.neg_val, ite_eq_right]; rintro rfl; simp at h1
  rw [this, ite_eq_right (by omega)]; rfl

theorem ecdsaVerifyEven_seldom (hg : IsSum4 h g) (H : SeldomHonest h g su fits M)
    (hint : C.S → Hint) (sh : Shell C) {l : ℕ} (hδ : ∀ e, pr (fun y : Fin (256 ^ l) =>
      C.scalar (digestToE C.toParams (beBytes l y)) = e) ≤ δ) :
    pr (fun x : Signing C l => ∃ rs slow, x.even.Gives rs ∧
      (let c := -(C.scalar (rs.take C.bytes) * (C.scalar (rs.drop C.bytes))⁻¹)
       (hint c).Good c ∧ fits (hint c)) ∧
      sh.ecdsaVerifyWith (guessEven slow h g (fun s e => su (hint e) s e) (rs.take C.bytes)) rs
        (C.encodeXY (pub x.2.1)) x.e ≠ .ok) ≤ 2 * δ * (2 * M) + 2 * (C.p - C.n : ℕ) / (C.n - 1) := by
  have h1 := ecdsaVerifyEven_guess hg H hint sh _ hδ
  generalize hE : (fun x : Fin (256 ^ l) × (C.S)ˣ × (C.S)ˣ => _) = ev at h1
  have h2 := (pr_equiv ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.neg _))) ev).trans_le h1
  have h3 : pr (fun x : Signing C l => C.n ≤ C.xNat ((x.2.2 : C.S) • C.G)) ≤ _ :=
    pr_prod_le_of_right fun _ => pr_prod_le_of_right fun _ => pr_abscissa_large
  refine le_trans (pr_mono ?_) (((pr_or_le _ _).trans (add_le_add h3 ((pr_or_le _ _).trans
    (add_le_add h1 h2)))).trans_eq (by ring))
  rintro x ⟨rs, slow, a, b, c⟩
  refine or_iff_not_imp_left.2 fun hx => ?_
  subst hE
  unfold Signing.even at a
  split at a <;> rename_i h2
  · exact .inl ⟨rs, slow, a, guess_right a h2 (not_le.1 hx), b, c⟩
  · exact .inr ⟨rs, slow, a, guess_right a (even_neg h2).1 ((even_neg h2).2 ▸ not_le.1 hx), b, c⟩

/-! ## Numbers -/

theorem rareSchnorr (hg : IsSum4 (halfBits C.toParams) g) (H : SeldomHonest (halfBits C.toParams) g su fits M) {k : ℕ}
    (h1 : 4 * M * 2 ^ k ≤ C.n) : RareSchnorr g su fits (1 / 2 ^ k) := fun hint e hx hf =>
  (schnorrCheck_seldom hg H hint e hx hf).trans
    (numbers (b := C.bits) h1 (h1.trans (C.n_lt_p.trans C.p_upper).le)).1

theorem rareEven (hg : IsSum4 (halfBits C.toParams) g) (H : SeldomHonest (halfBits C.toParams) g su fits M) {l k : ℕ}
    (h1 : 4 * (2 * M) * 2 ^ (k + 1) ≤ C.n) (h2 : 4 * (2 * M) * 2 ^ (k + 1) ≤ 2 ^ min (8 * l) C.bits)
    (h3 : 4 * (2 * (C.p - C.n)) * 2 ^ (k + 1) ≤ C.n) : RareEven g su fits l (1 / 2 ^ k) := by
  intro sh hint
  have a := (numbers h1 h2).2
  have b := (numbers (b := C.bits) h3 (h3.trans (C.n_lt_p.trans C.p_upper).le)).1
  rw [Nat.cast_mul, Nat.cast_ofNat] at a b
  refine (ecdsaVerifyEven_seldom hg H hint sh (pr_digest_eq l)).trans ((add_le_add a b).trans_eq ?_)
  rw [pow_succ]; field_simp; norm_num

private theorem pr_challenge_mem (e : C.S) (k : (C.S)ˣ) (W : Finset C.S) :
    pr (fun d : (C.S)ˣ => ∃ c ∈ W, ∃ r s, C.EcdsaSigns d k e r s ∧ -(r * s⁻¹) = c) ≤ #W / (C.n - 1) := by
  refine (pr_exists_finset_le W (γ := 1 / (C.n - 1)) fun c _ => ?_).trans_eq (mul_one_div ..)
  rw [← card_units]
  refine pr_le_of_unique fun d d' ⟨r, s, h, hc⟩ ⟨r', s', h', hc'⟩ => Units.ext ?_
  obtain rfl := r_unique h h'
  obtain rfl : s = s' := inv_injective (mul_left_cancel₀ h.2.2.1 (neg_injective (hc.trans hc'.symm)))
  exact mul_left_cancel₀ (mul_ne_zero h.2.2.1 (inv_ne_zero h.2.2.2))
    (add_left_cancel ((nonce_eq h).symm.trans (nonce_eq h')))

/-- STATUS: If the proposal is right and fits for all numbers outside `W`, then under `RareEven` with `ε` the model of
`ecdsaVerifyEven` needs the complete sum, for a signer who makes the y-coordinate even, with probability at most
`ε + #W / (n - 1)`. -/
theorem RareEven.total {l : ℕ} {ε : ℝ} (H : RareEven g su fits l ε) (sh : Shell C) (hint : C.S → Hint)
    (W : Finset C.S) (hW : ∀ c ∉ W, (hint c).Good c ∧ fits (hint c)) :
    pr (fun x : Signing C l => ∃ rs slow, x.even.Gives rs ∧
      sh.ecdsaVerifyWith (guessEven slow (halfBits C.toParams) g (fun s e => su (hint e) s e) (rs.take C.bytes)) rs
        (C.encodeXY (pub x.2.1)) x.e ≠ .ok) ≤ ε + #W / (C.n - 1) := by
  classical
  let even := fun k : (C.S)ˣ => if (C.encodeC (pub k)).head? = some 2 then k else -k
  have h1 : pr (fun x : Signing C l => ∃ c ∈ W, ∃ r s, C.EcdsaSigns x.2.1 (even x.2.2) (C.scalar x.e) r s ∧
      -(r * s⁻¹) = c) ≤ #W / (C.n - 1) :=
    pr_prod_le_of_right fun y => pr_prod_le_of_left fun k =>
      pr_challenge_mem (C.scalar (digestToE C.toParams (beBytes l y))) (even k) W
  refine le_trans (pr_mono ?_) ((pr_or_le _ _).trans (add_le_add (H sh hint) h1))
  rintro x ⟨rs, slow, a, b⟩
  refine or_iff_not_imp_left.2 fun hx => ?_
  have hc : -(C.scalar (rs.take C.bytes) * (C.scalar (rs.drop C.bytes))⁻¹) ∈ W :=
    by_contra fun hc => hx ⟨rs, slow, a, hW _ hc, b⟩
  unfold Signing.even at a
  split at a <;> rename_i h2 <;> obtain ⟨r, s, hs, rfl, -⟩ := sign_ok a <;>
    rw [List.take_left' (length_beBytes _ _), List.drop_left' (length_beBytes _ _), scalar_be, scalar_be] at hc <;>
    exact ⟨_, hc, r, s, by simp only [even, h2, ite_true, ite_false]; exact hs, rfl⟩

/-! ## Euclid's proposal -/

/-- Euclid's algorithm on `n` and `e`, stopped at the first remainder below `2^l`. -/
def euclidHint (l : ℕ) (e : C.S) : Hint :=
  let p := shortPair C.n e.val (2 ^ l - 1)
  ⟨p.1.natAbs, p.2.toNat, p.1 < 0⟩

/-- STATUS: Stopped at half the length of `n`, rounded up, Euclid's algorithm proposes for every challenge a pair that
passes the check, has both numbers below 2 to that power, and has no common factor. -/
theorem euclidHint_ok (e : C.S) :
    let x := euclidHint ((C.bits + 1) / 2) e
    x.Good e ∧ x.Fits ((C.bits + 1) / 2) ∧ x.u.Coprime x.v := by
  set l := (C.bits + 1) / 2 with hl
  have hb := C.bits_large
  have hn' : C.n < 2 ^ l * 2 ^ l := by
    rw [← pow_add]; exact (C.n_lt_p.trans C.p_upper).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hB : 2 ^ l < C.n := (Nat.pow_le_pow_right two_pos (by omega)).trans_lt C.n_lower
  have hpos : 0 < 2 ^ l := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := shortPair_spec (ZMod.val_lt e) (show 2 ^ l - 1 < C.n by omega)
  have h5 := (reducedBasis_spec (ZMod.val_lt e) (show 2 ^ l - 1 < C.n by omega)).2.2.2.2
  have par : ((shortPair C.n e.val (2 ^ l - 1)).1.gcd
      (shortPair C.n e.val (2 ^ l - 1)).2 : ℤ) ∣ C.n := by
    simp only [shortPair]
    generalize reducedBasis C.n e.val (2 ^ l - 1) = r at h5
    rw [← h5, dvd_abs]
    split <;> simp only [Int.gcd_neg, Int.neg_gcd] <;>
      exact dvd_sub ((Int.gcd_dvd_right ..).mul_left _) ((Int.gcd_dvd_left ..).mul_right _)
  unfold euclidHint
  generalize shortPair C.n e.val (2 ^ l - 1) = p at *
  obtain ⟨u, v⟩ := p
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le h3.le
  simp only [Hint.Good, Hint.Fits, Hint.sign, Int.toNat_natCast] at *
  have hu : u.natAbs < 2 ^ l := by rw [Int.abs_eq_natAbs] at h2; omega
  have hv : v < 2 ^ l := by
    rw [show ((2 ^ l - 1 : ℕ) : ℤ) + 1 = (2 ^ l : ℕ) by omega] at h4
    have : v * 2 ^ l ≤ C.n := by exact_mod_cast h4
    exact Nat.lt_of_mul_lt_mul_right (this.trans_lt hn')
  have co : u.natAbs.Coprime v := by
    rcases (Nat.dvd_prime C.n_prime).1 (Int.natCast_dvd_natCast.1 par) with h | h
    · exact h
    · have := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_right u.natAbs v : C.n ∣ v)
      omega
  refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨hu, hv, by_contra fun hc => ?_⟩, co⟩
  swap
  · have := Nat.eq_one_of_dvd_coprimes co (show 2 ∣ _ by omega) (show 2 ∣ _ by omega)
    omega
  have := (ZMod.intCast_eq_intCast_iff _ _ _).2 h1
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  rw [this]
  congr 1
  split <;> rename_i hh <;> simp only [decide_eq_true_eq] at hh <;> omega

/-- STATUS: A right proposal has both numbers below `2^w` for at most `2^(2 w + 1)` challenges. -/
theorem exists_tiny (w : ℕ) : ∃ W : Finset C.S, #W ≤ 2 ^ (2 * w + 1) ∧
    ∀ e ∉ W, ∀ x : Hint, x.Good e → 2 ^ w ≤ x.u ∨ 2 ^ w ≤ x.v := by
  classical
  refine ⟨(({1, -1} : Finset ℤ) ×ˢ range (2 ^ w) ×ˢ range (2 ^ w)).image fun y =>
    (y.2.2 : C.S)⁻¹ * (y.1 * y.2.1 : ℤ), card_image_le.trans (by simp; ring_nf; rfl), fun e he x hx => ?_⟩
  by_contra! hc
  refine he (mem_image.2 ⟨(x.sign, x.u, x.v), by simpa [hc] using sign_cases x, ?_⟩)
  rw [← hx.2.2.2, inv_mul_cancel_left₀ ((natCast_S_ne_zero_iff hx.2.1).2 hx.1)]

theorem euclidHint_lowest {b : ℕ} (hb : (C.bits + 1) / 2 ≤ b) (w : ℕ) : ∃ W : Finset C.S, #W ≤ 2 ^ (2 * w + 1) ∧
    ∀ e ∉ W, let x := euclidHint ((C.bits + 1) / 2) e; x.Good e ∧ x.Fits b ∧ x.Lowest w := by
  obtain ⟨W, h1, h2⟩ := exists_tiny (C := C) w
  refine ⟨W, h1, fun e he => ?_⟩
  obtain ⟨a, f, c⟩ := euclidHint_ok e
  have := Nat.pow_le_pow_right two_pos hb
  exact ⟨a, ⟨f.1.trans_le this, f.2.1.trans_le this, f.2.2⟩, c, h2 e he _ a⟩

/-- A routine that never decides is caught. -/
example : ¬ RareSchnorr (C := C) (fun _ _ _ _ _ _ _ => (0, 0, 0)) plainSetup (·.Fits ((C.bits + 1) / 2)) (1 / 2) := by
  intro h
  have := h (euclidHint ((C.bits + 1) / 2)) [] (euclidHint_ok _).1 (euclidHint_ok _).2.1
  refine absurd (le_trans (pr_mono (p := fun _ => True) fun x _ => ⟨fun _ _ _ => (C.G, true), ?_⟩) this)
    (by simp [pr, ind]; norm_num)
  simp [schnorrCheck, halfCheck, halfEquation, pub, decodeC_eq_some_iff.2 ⟨unit_ne x.2, rfl⟩]

example : ¬ RareSchnorr (C := C) (fun _ _ _ _ _ _ _ => (0, 0, 0)) plainSetup
    (fun x => x.Fits ((C.bits + 1) / 2) ∧ x.Lowest 16) (1 / 2) := by
  intro h
  obtain ⟨W, h1, h2⟩ := euclidHint_lowest (C := C) le_rfl 16
  obtain ⟨e, -, he⟩ := exists_mem_notMem_of_card_lt_card (s := W) (t := univ) (by
    rw [card_univ, ZMod.card]
    exact (h1.trans (Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega))).trans_lt C.n_lower)
  have hs : C.scalar (num e) = e := scalar_be e
  have := h (euclidHint ((C.bits + 1) / 2)) (num e) (by rw [hs]; exact (h2 e he).1) (by rw [hs]; exact (h2 e he).2)
  refine absurd (le_trans (pr_mono (p := fun _ => True) fun x _ => ⟨fun _ _ _ => (C.G, true), ?_⟩) this)
    (by simp [pr, ind]; norm_num)
  simp [schnorrCheck, halfCheck, halfEquation, pub, decodeC_eq_some_iff.2 ⟨unit_ne x.2, rfl⟩]

end NistP.Vartime
