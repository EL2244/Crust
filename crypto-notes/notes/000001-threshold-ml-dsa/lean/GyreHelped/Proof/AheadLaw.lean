import GyreHelped.Proof.AheadDraw
/-! # Ahead: conditioning, and the product with the law of the hidden values

Three steps of the proof of Ahead that do not read the circuit. A map of a uniform draw, given a test on its value, is the
map of a uniform draw from the draws that pass. Some draw gives a lane that is not void when both rules keep candidates
once all have passed. And the law of the hidden values is uniform on a box, so a joint law that vanishes off the box and
is flat on it, for each value of its first part, is the product of its first part with the law of the hidden values. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators ENNReal

/-- A map of a uniform draw, given a test on its value that some draw passes, is the map of a uniform draw from the draws
that pass. -/
theorem given_map_unif {X Y : Type} [Fintype X] [Nonempty X] (F : X → Y) (E : Y → Prop) (h : ∃ x, E (F x))
    [inst : Fintype {x // E (F x)}] [Nonempty {x // E (F x)}] :
    given ((unif X).map F) E = (unif {x // E (F x)}).map (F ∘ Subtype.val) := by
  obtain ⟨x0, h0⟩ := h
  obtain rfl : inst = @Subtype.fintype X (fun x => E (F x)) (fun _ => Classical.propDecidable _) _ :=
    Subsingleton.elim _ _
  have key := given_bind (unif X) (fun x => PMF.pure (F x)) E (fun x => E (F x))
    (fun a y hy => by rw [PMF.support_pure, Set.mem_singleton_iff] at hy; rw [hy])
    ⟨x0, PMF.mem_support_uniformOfFintype x0, h0⟩
  rw [show (unif X).map F = (unif X).bind fun x => PMF.pure (F x) from rfl, key, Handoff.given_unif_eq, PMF.bind_map]
  rfl

/-- If both rules keep candidates once all have passed, some draw gives a lane that is not void: take each coin of a bit to
be minus the named square root of one. Then every bit is zero, and every candidate passes its range test. -/
theorem body_nonvoid (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
    (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (hρ : ρ.Good)
    (hX : (pickX fun _ => true).isSome) (hR : (pickR fun _ => true).isSome) :
    ∃ z, (body ρ ω A pickX pickR forms z).2.2 = true := by
  let pw1 : Powers := (fun _ => 1, fun _ => 1)
  have hβ : ∀ p, ρ.sq pw1 p ^ 2 = 1 := fun p => hρ.1 pw1 p one_ne_zero IsSquare.one
  have h0 : ∀ p, ρ.sq pw1 p ≠ 0 := fun p e => by
    have := hβ p
    rw [e, zero_pow two_ne_zero] at this
    exact zero_ne_one this
  have two : (2 : Fq) ≠ 0 := fun e => by
    have := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast e)
    norm_num [q] at this
  let z : Draw := (fun p => Units.mk0 (-ρ.sq pw1 p) (neg_ne_zero.2 (h0 p)), 1, 1, 1, 1)
  have hpw : pwOf z = pw1 := by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · show (-ρ.sq pw1 p) ^ 2 = 1
      rw [neg_sq, hβ]
    · show ((1 : Fqˣ) : Fq) ^ 3 = 1
      rw [Units.val_one, one_pow]
  have hbit : ∀ p, bitOf ρ z p = false := by
    intro p
    rw [bitOf, hpw, decide_eq_false_iff_not]
    show ¬ (-ρ.sq pw1 p = ρ.sq pw1 p)
    intro e
    have h2 : (2 : Fq) * ρ.sq pw1 p = 0 := by linear_combination -e
    exact h0 p ((mul_eq_zero.1 h2).resolve_left two)
  have hv (b : Fin 23 → Bool) (hb : ∀ i, b i = false) : value b < q := by simp [value, hb, q]
  have hx : vxOf ρ z = fun _ => true := funext fun i => decide_eq_true (hv _ fun _ => hbit _)
  have hr : vrOf ρ z = fun _ => true := funext fun k => decide_eq_true (hv _ fun _ => hbit _)
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hX
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hR
  refine ⟨z, ?_⟩
  rw [body, hx, hr, hf, hg]
  rfl

/-- A joint law that vanishes off the image of a one-to-one map and is flat on it, for each value of its first part, is the
product of its first part with the uniform law on that image. -/
theorem prod_of_flat_on {O H Z : Type} [Fintype Z] [Nonempty Z] (emb : Z → H) (inj : Injective emb) (μ : PMF (O × H))
    (h0 : ∀ o h, h ∉ Set.range emb → μ (o, h) = 0) (hflat : ∀ o z z', μ (o, emb z) = μ (o, emb z')) :
    μ = (μ.map Prod.fst).bind fun o => ((unif Z).map emb).map (o, ·) := by
  ext ⟨o, h⟩
  have pt : ∀ o', ((unif Z).map emb).map (o', ·) (o, h) = if o' = o then (unif Z).map emb h else 0 := by
    intro o'
    rw [PMF.map_apply]
    split_ifs with e
    · rw [tsum_eq_single h, if_pos (by rw [e])]
      intro h' hh'
      exact if_neg fun e' => hh' (Prod.ext_iff.1 e').2.symm
    · exact ENNReal.tsum_eq_zero.2 fun h' => if_neg fun e' => e (Prod.ext_iff.1 e').1.symm
  rw [PMF.bind_apply, tsum_eq_single o fun o' ho' => by rw [pt, if_neg ho', mul_zero], pt, if_pos rfl]
  by_cases hh : h ∈ Set.range emb
  · obtain ⟨z, rfl⟩ := hh
    have marg : μ.map Prod.fst o = Fintype.card Z * μ (o, emb z) := by
      rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single o fun o' ho' =>
        ENNReal.tsum_eq_zero.2 fun h' => if_neg fun e => ho' e.symm]
      simp only [if_true]
      rw [← inj.tsum_eq (f := fun h' => μ (o, h')) fun h' hh' => by_contra fun c => hh' (h0 o h' c), tsum_fintype,
        Finset.sum_congr rfl fun z' _ => hflat o z' z, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have law : (unif Z).map emb (emb z) = (Fintype.card Z : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single z fun z' hz' => if_neg fun e => hz' (inj e).symm, if_pos rfl,
        PMF.uniformOfFintype_apply]
    rw [marg, law, mul_comm (Fintype.card Z : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
  · have law : (unif Z).map emb h = 0 := by
      rw [PMF.map_apply]
      exact ENNReal.tsum_eq_zero.2 fun z => if_neg fun e => hh ⟨z, e.symm⟩
    rw [h0 o h hh, law, mul_zero]

/-- The hidden values from their indices: `ξ`, the places of `m` in `[-292, 283]` and of `-m'` in `[-8, 9]`, and `u`. -/
def hidEmb : Vec 5 Fq × Vec 5 (Fin 576) × Vec 6 (Fin 18) × Vec 6 (ZMod 16) → Hid := fun v =>
  (v.1, ((fun i => -292 + ((v.2.1 i : ℕ) : ℤ)), (fun k => -8 + ((v.2.2.1 k : ℕ) : ℤ))), v.2.2.2)

theorem hidEmb_injective : Injective hidEmb := by
  rintro ⟨x, a, b, u⟩ ⟨x', a', b', u'⟩ e
  simp only [hidEmb, Prod.mk.injEq] at e
  obtain ⟨rfl, ⟨ha, hb⟩, rfl⟩ := e
  have ea : a = a' := funext fun i => Fin.ext (by have := congrFun ha i; omega)
  have eb : b = b' := funext fun k => Fin.ext (by have := congrFun hb k; omega)
  rw [ea, eb]

/-- The image of the indices is the box of the hidden values. -/
theorem mem_range_hidEmb (h : Hid) : h ∈ Set.range hidEmb ↔
    (∀ i, -292 ≤ h.2.1.1 i ∧ h.2.1.1 i ≤ 283) ∧ ∀ k, -8 ≤ h.2.1.2 k ∧ h.2.1.2 k ≤ 9 := by
  constructor
  · rintro ⟨⟨x, a, b, u⟩, rfl⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have := (a i).2
      simp only [hidEmb]
      omega
    · have := (b k).2
      simp only [hidEmb]
      omega
  · rintro ⟨h1, h2⟩
    obtain ⟨x, ⟨m, n⟩, u⟩ := h
    refine ⟨(x, fun i => ⟨(m i + 292).toNat, by have := h1 i; simp only at this; omega⟩,
      fun k => ⟨(n k + 8).toNat, by have := h2 k; simp only at this; omega⟩, u), ?_⟩
    simp only [hidEmb, Prod.mk.injEq, true_and, and_true]
    refine ⟨funext fun i => ?_, funext fun k => ?_⟩
    · have := h1 i
      simp only at this
      omega
    · have := h2 k
      simp only at this
      omega

/-- The law of the hidden values is the uniform law on their box. -/
theorem hidLaw_eq : (do let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (xi, e, u)) =
    (unif (Vec 5 Fq × Vec 5 (Fin 576) × Vec 6 (Fin 18) × Vec 6 (ZMod 16))).map hidEmb := by
  simp only [unif_prod, PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun xi => ?_)
  show PMF.bind (PMF.bind (PMF.map _ (unif (Vec 5 (Fin 576)))) fun a => PMF.bind (PMF.map _ (unif (Vec 6 (Fin 18))))
    fun b => PMF.pure (a, b)) _ = _
  simp only [PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_))
  show PMF.bind _ _ = PMF.bind _ _
  exact congrArg (PMF.bind _) (funext fun u => rfl)

/-- A joint law of a value and the hidden values that vanishes off their box and is flat on it, for each value of its first
part, is the product of its first part with the law of the hidden values. -/
theorem prod_of_flat {O : Type} (μ : PMF (O × Hid)) (h0 : ∀ o h, h ∉ Set.range hidEmb → μ (o, h) = 0)
    (hflat : ∀ o h h', h ∈ Set.range hidEmb → h' ∈ Set.range hidEmb → μ (o, h) = μ (o, h')) :
    μ = (μ.map Prod.fst).bind fun o => (do
      let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u))) := by
  have e (o : O) : (do let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u))) =
      ((unif (Vec 5 Fq × Vec 5 (Fin 576) × Vec 6 (Fin 18) × Vec 6 (ZMod 16))).map hidEmb).map (o, ·) := by
    rw [← hidLaw_eq]
    show _ = PMF.map _ (PMF.bind _ fun xi => PMF.bind _ fun e => PMF.bind _ fun u => PMF.pure (xi, e, u))
    simp only [PMF.map_bind, PMF.pure_map]
    rfl
  simp only [e]
  exact prod_of_flat_on hidEmb hidEmb_injective μ h0 fun o z z' => hflat o _ _ ⟨z, rfl⟩ ⟨z', rfl⟩

/-- The mass of a pair under a law given that its flag is set: the mass of the pair with the flag set, over the chance of
the flag. -/
theorem given_flag_apply {O H : Type} (p : PMF (O × H × Bool)) (hp : ∃ y ∈ {y : O × H × Bool | y.2.2 = true}, y ∈ p.support)
    (o : O) (h : H) : ((given p (·.2.2 = true)).map fun y => (y.1, y.2.1)) (o, h) =
      p (o, h, true) * (∑' y, {y : O × H × Bool | y.2.2 = true}.indicator p y)⁻¹ := by
  rw [given, dif_pos hp, PMF.map_apply, tsum_eq_single (o, h, true), if_pos rfl, PMF.filter_apply,
    Set.indicator_of_mem (by rfl)]
  rintro ⟨o', h', b⟩ ne
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    cases b
    · rw [PMF.filter_apply, Set.indicator_of_notMem (by simp), zero_mul]
    · exact absurd rfl ne
  · rfl

/-- A map of a uniform draw to a value, hidden values and a flag. Suppose that some draw sets the flag, that the hidden values
lie in their box when the flag is set, and that for each value and any two points of the box a bijection of the draws moves
the draws that give the first point onto those that give the second. Then, given the flag, the value and the hidden values
are independent, and the hidden values have their law. -/
theorem product_of_moves {X O : Type} [Fintype X] [Nonempty X] (F : X → O × Hid × Bool) (hne : ∃ x, (F x).2.2 = true)
    (hbox : ∀ x, (F x).2.2 = true → (F x).2.1 ∈ Set.range hidEmb)
    (hmove : ∀ o h h', h ∈ Set.range hidEmb → h' ∈ Set.range hidEmb →
      ∃ e : X ≃ X, ∀ x, F x = (o, h, true) ↔ F (e x) = (o, h', true)) :
    (given ((unif X).map F) (·.2.2 = true)).map (fun o => (o.1, o.2.1)) =
      ((given ((unif X).map F) (·.2.2 = true)).map (·.1)).bind fun o => (do
        let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u))) := by
  obtain ⟨x0, hx0⟩ := hne
  have hp : ∃ y ∈ {y : O × Hid × Bool | y.2.2 = true}, y ∈ ((unif X).map F).support :=
    ⟨F x0, hx0, (PMF.mem_support_map_iff _ _ _).2 ⟨x0, PMF.mem_support_uniformOfFintype x0, rfl⟩⟩
  have key := prod_of_flat ((given ((unif X).map F) (·.2.2 = true)).map fun o => (o.1, o.2.1))
    (fun o h hh => by
      have z : (unif X).map F (o, h, true) = 0 := by
        rw [PMF.map_apply]
        exact ENNReal.tsum_eq_zero.2 fun x => if_neg fun e => hh (by
          have := hbox x (by rw [← e])
          rwa [← e] at this)
      rw [given_flag_apply _ hp, z, zero_mul])
    (fun o h h' hh hh' => by
      obtain ⟨e, he⟩ := hmove o h h' hh hh'
      rw [given_flag_apply _ hp, given_flag_apply _ hp, map_unif_fiber F _ _ e he])
  rw [PMF.map_comp] at key
  exact key

/-- **Ahead from moves of the draws.** The claim holds for a lane whose hidden values lie in their box when it is not void,
and for which, for each opening and any two points of the box, a bijection of the draws moves the draws that give the first
point onto those that give the second. -/
theorem lane_of_moves (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
    (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (hρ : ρ.Good)
    (hX : (pickX fun _ => true).isSome) (hR : (pickR fun _ => true).isSome)
    (hbox : ∀ z, (body ρ ω A pickX pickR forms z).2.2 = true → (body ρ ω A pickX pickR forms z).2.1 ∈ Set.range hidEmb)
    (hmove : ∀ o h h', h ∈ Set.range hidEmb → h' ∈ Set.range hidEmb → ∃ e : Draw ≃ Draw, ∀ z,
      body ρ ω A pickX pickR forms z = (o, h, true) ↔ body ρ ω A pickX pickR forms (e z) = (o, h', true)) :
    let l := given (lane ρ ω A pickX pickR forms) (·.2.2 = true)
    l.map (fun o => (o.1, o.2.1)) = (l.map (·.1)).bind fun o => (do
      let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u))) := by
  intro l
  simp only [l, lane_eq]
  exact product_of_moves _ (body_nonvoid ρ ω A pickX pickR forms hρ hX hR) hbox hmove

end GyreHelped.Ahead
