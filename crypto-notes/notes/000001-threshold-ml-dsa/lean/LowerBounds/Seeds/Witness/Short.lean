import LowerBounds.Seeds.Main
/-! # Witnesses and controls for low degree, pins and the late vote -/
noncomputable section
namespace LowerBounds.Seeds.Witness
open Finset Module
open scoped Classical

/-! ## Low degree: the powers of one rational number -/

/-- Round `v` releases the `v`-th power of the state, up to round `m`. -/
def powers (m v : ℕ) : Set (MvPolynomial (Fin 1) ℚ) := {p | v < m ∧ p = MvPolynomial.X 0 ^ v}

theorem powers_new (m v : ℕ) (hv : v < m) : ¬ Old (powers m) v := by
  let φ : ℕ → ((Fin 1 → ℚ) →* ℚ) := fun u => (powMonoidHom u).comp (Pi.evalMonoidHom (fun _ => ℚ) 0)
  have hφ : Function.Injective φ := fun a b h => by
    have := DFunLike.congr_fun h fun _ => 2
    simp only [φ, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, powMonoidHom_apply] at this
    exact pow_right_injective₀ (by norm_num) (by norm_num) this
  have hli := (linearIndependent_monoidHom (Fin 1 → ℚ) ℚ).comp φ hφ
  intro h
  refine hli.notMem_span_image (s := {u | u < v}) (x := v) (by simp) (Submodule.span_mono ?_ (by
    have := h (MvPolynomial.X 0 ^ v) ⟨hv, rfl⟩
    simp only [map_pow, MvPolynomial.eval_X] at this
    exact this))
  rintro g ⟨u, hu, p, ⟨-, rfl⟩, rfl⟩
  exact ⟨u, hu, by funext s; simp [φ]⟩

/-- **The bound is met, and it needs the bound on the degree.** With one element of state, the powers
`1, s, .., s^D` give `D + 1 = C(1 + D, D)` rounds that are not old. With no bound on the degree they never run out. -/
theorem low_degree_tight (D : ℕ) : (∀ v, ∀ p ∈ powers (D + 1) v, p.totalDegree ≤ D) ∧
    ((range (D + 1)).filter fun v => ¬ Old (powers (D + 1)) v).card = (1 + D).choose D := by
  refine ⟨?_, by rw [filter_true_of_mem fun v hv => powers_new _ v (mem_range.1 hv)]; simp [add_comm]⟩
  rintro v p ⟨hv, rfl⟩
  rw [MvPolynomial.totalDegree_X_pow]; omega

/-! ## Pins: four parties, quorums of three, one corrupt -/

/-- The point of party `i`. -/
def pt (i : Fin 4) : ℚ := (i : ℕ) + 1
theorem pt_ne {a b : Fin 4} (h : a ≠ b) : pt b - pt a ≠ 0 := by
  simp only [pt, add_sub_add_right_eq_sub, sub_ne_zero, ne_eq, Nat.cast_inj]
  exact fun e => h (Fin.ext e).symm
theorem pt_pos (a : Fin 4) : pt a ≠ 0 := by unfold pt; positivity

/-- The value of some world that meets `p`, if there is one. -/
def pickVal {W : Type} (val : W → ℚ) (p : W → Prop) : Option ℚ := if h : ∃ w, p w then some (val h.choose) else none

/-- Shamir sharing with no public data: a world is a list of coefficients, and the combiner returns the value of a
world that fits the shares, if there is one. -/
def shamir {W : Type} (share : W → Fin 4 → ℚ) (val : W → ℚ) : Sharing 4 W Unit ℚ ℚ where
  pub _ := ()
  share := share
  val := val
  comb _ S x := pickVal val fun w => ∀ i ∈ S, x i = share w i
  reads _ S x y h := congrArg (pickVal val) (funext fun w => propext (forall₂_congr fun i hi => by rw [h i hi]))

theorem shamir_sound {W : Type} (share : W → Fin 4 → ℚ) (val : W → ℚ) (r : ℕ) (h : (shamir share val).Fixed r)
    (w : W) (S A : Finset (Fin 4)) (hA : A ⊆ S) (hr : r ≤ A.card) (x : Fin 4 → ℚ) (hx : ∀ i ∈ A, x i = share w i) (y : ℚ)
    (hy : (shamir share val).comb () S x = some y) : y = val w := by
  simp only [shamir, pickVal] at hy
  split_ifs at hy with hw
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq hr
  exact (Option.some.inj hy).symm.trans (h _ w B hc rfl fun i hi =>
    (hw.choose_spec i (hA (hB hi))).symm.trans (hx i (hB hi)))

theorem shamir_correct {W : Type} (share : W → Fin 4 → ℚ) (val : W → ℚ) (r : ℕ) (hr : r ≤ 3)
    (h : (shamir share val).Fixed r) : (shamir share val).Correct 3 := by
  intro w S hS
  have hw : ∃ w', ∀ i ∈ S, share w i = share w' i := ⟨w, fun _ _ => rfl⟩
  have e : (shamir share val).comb () S (share w) = some (val hw.choose) := dif_pos hw
  exact e.trans (congrArg some (shamir_sound share val r h w S S subset_rfl (by omega) _ (fun _ _ => rfl) _ e))

/-- Sharing of degree one. -/
def line : Sharing 4 (ℚ × ℚ) Unit ℚ ℚ := shamir (fun w i => w.1 + w.2 * pt i) (·.1)
/-- Sharing of degree two. -/
def curve : Sharing 4 (ℚ × ℚ × ℚ) Unit ℚ ℚ := shamir (fun w i => w.1 + w.2.1 * pt i + w.2.2 * pt i ^ 2) (·.1)

/-- **Witness.** Sharing of degree `f = 1` with a check that three shares lie on a line is correct and unique. Two
shares fix the value, as the theorem says, and one share does not. -/
theorem pins_witness : line.Correct 3 ∧ line.Unique 3 1 ∧ line.Fixed 2 ∧ ¬ line.Fixed 1 := by
  have hF : line.Fixed 2 := by
    intro w w' A hA _ h
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hA
    have h1 : w.1 + w.2 * pt a = w'.1 + w'.2 * pt a := h a (by simp)
    have h2 : w.1 + w.2 * pt b = w'.1 + w'.2 * pt b := h b (by simp)
    exact mul_right_cancel₀ (pt_ne hab) (show w.1 * _ = w'.1 * _ by linear_combination pt b * h1 - pt a * h2)
  refine ⟨shamir_correct _ _ 2 (by norm_num) hF, fun w S F x y hS hf hx hy =>
    shamir_sound _ _ 2 hF w S (S \ F) sdiff_subset (by have := le_card_sdiff F S; omega) x hx y hy, hF, fun h => ?_⟩
  have := h (0, 0) (1, -1) {0} rfl rfl (by simp [line, shamir, pt])
  simp [line, shamir] at this

/-- **Control.** Sharing of degree two is correct, and two shares do not fix its value. So it is not unique. -/
theorem pins_control : curve.Correct 3 ∧ ¬ curve.Fixed 2 := by
  refine ⟨shamir_correct _ _ 3 le_rfl ?_, fun h => ?_⟩
  · intro w w' A hA _ h
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hA
    have h1 : w.1 + w.2.1 * pt a + w.2.2 * pt a ^ 2 = w'.1 + w'.2.1 * pt a + w'.2.2 * pt a ^ 2 := h a (by simp)
    have h2 : w.1 + w.2.1 * pt b + w.2.2 * pt b ^ 2 = w'.1 + w'.2.1 * pt b + w'.2.2 * pt b ^ 2 := h b (by simp)
    have h3 : w.1 + w.2.1 * pt c + w.2.2 * pt c ^ 2 = w'.1 + w'.2.1 * pt c + w'.2.2 * pt c ^ 2 := h c (by simp)
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pt_ne hab) (pt_ne hac)) (pt_ne hbc))
      (show w.1 * _ = w'.1 * _ by
        linear_combination (pt b * pt c * (pt c - pt b)) * h1 - (pt a * pt c * (pt c - pt a)) * h2 +
          (pt a * pt b * (pt b - pt a)) * h3)
  · have := h (0, 0, 0) (2, -3, 1) {0, 1} rfl rfl (by simp [curve, shamir, pt]; norm_num)
    simp [curve, shamir] at this

/-! ## A late vote: two helpers hold points on a line through the late party's share -/

/-- A coordinate of the coins: three coefficients of a polynomial of degree two, and one slope. -/
abbrev co (k : Fin 4) : Dual ℚ (Fin 4 → ℚ) := LinearMap.proj k
/-- The share of party `i`. -/
def sh (i : Fin 4) : Dual ℚ (Fin 4 → ℚ) := co 0 + pt i • co 1 + pt i ^ 2 • co 2
/-- The point that helper `i` holds for the late party 3. -/
def help (i : Fin 4) : Dual ℚ (Fin 4 → ℚ) := sh 3 + pt i • co 3

/-- Parties 0 and 1 are helpers. Party 3 knows its share and the slope, and votes with the values `last`. -/
def helped (last : Set (Dual ℚ (Fin 4 → ℚ))) (h : last ⊆ {sh 3, co 3}) : Linear 4 ℚ (Fin 4 → ℚ) where
  pub := ⊥
  known i := Submodule.span ℚ (if i = 3 then {sh 3, co 3} else if i = 2 then {sh 2} else {sh i, help i})
  vote i := Submodule.span ℚ (if i = 3 then last else {sh i})
  vote_le i := Submodule.span_mono (by split_ifs with h1 h2 <;> simp [*])
  seed := co 0

theorem helped_hides (last) (h) : (helped last h).Hides 3 1 := by
  intro C R hC hR hmem
  obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.1 hC
  obtain ⟨b, hb⟩ := card_le_one_iff_subset_singleton.1 hR
  let d : Fin 4 → ℚ := ![pt a * pt b, -(pt a + pt b), 1, -((pt 3 - pt a) * (pt 3 - pt b)) / pt a]
  have hs : ∀ i, sh i d = (pt i - pt a) * (pt i - pt b) := fun i => by simp [sh, d]; ring
  have hh : help a d = 0 := by
    have := pt_pos a
    simp only [help, LinearMap.add_apply, hs, LinearMap.smul_apply]; simp [d]; field_simp; ring
  have h3 : ∀ i, (i = a ∨ i = b) → i = 3 → co 3 d = 0 := by rintro i (rfl | rfl) rfl <;> simp [d]
  have hz : ∀ i, (i = a ∨ i = b) → sh i d = 0 := by rintro i (rfl | rfl) <;> simp [hs]
  have : (helped last h).pub ⊔ (⨆ i ∈ C, (helped last h).known i) ⊔ ⨆ i ∈ R, (helped last h).vote i ≤
      LinearMap.ker (Dual.eval ℚ _ d) := by
    refine sup_le (sup_le bot_le (iSup₂_le fun i hi => Submodule.span_le.2 fun p hp => ?_))
      (iSup₂_le fun i hi => Submodule.span_le.2 fun p hp => ?_)
    · obtain rfl := mem_singleton.1 (ha hi)
      change p d = 0
      split_ifs at hp with h1 h2
      · rcases hp with rfl | rfl
        exacts [h1 ▸ hz i (.inl rfl), h3 i (.inl rfl) h1]
      · obtain rfl := hp; exact h2 ▸ hz i (.inl rfl)
      · rcases hp with rfl | rfl
        exacts [hz i (.inl rfl), hh]
    · obtain rfl := mem_singleton.1 (hb hi)
      change p d = 0
      split_ifs at hp with h1
      · rcases h hp with rfl | rfl
        exacts [h1 ▸ hz i (.inr rfl), h3 i (.inr rfl) h1]
      · obtain rfl := hp; exact hz i (.inr rfl)
  have h0 : co 0 d = 0 := this hmem
  exact mul_ne_zero (pt_pos a) (pt_pos b) (by simpa [d] using h0)

theorem helped_opens (last) (h) (h3 : sh 3 ∈ last) (pins : Set (Dual ℚ (Fin 4 → ℚ)))
    (hp : ∀ d, (∀ p ∈ pins, p d = 0) → sh 3 d = 0) : (helped last h).OpensSoundly 3 3 pins := by
  intro T hT hc
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
  have ha : a ≠ 3 := fun e => hT (by simp [e])
  have hb : b ≠ 3 := fun e => hT (by simp [e])
  have m : ∀ i ∈ ({a, b} : Finset (Fin 4)), i ≠ 3 → sh i ∈ ⨆ i ∈ ({a, b} : Finset (Fin 4)), (helped last h).vote i :=
    fun i hi h3 => (le_iSup₂_of_le (f := fun i (_ : i ∈ ({a, b} : Finset (Fin 4))) => (helped last h).vote i) i hi le_rfl)
      (Submodule.subset_span (by simp [h3]))
  refine ⟨0, zero_mem _, (pt b * pt 3 / ((pt b - pt a) * (pt 3 - pt a))) • sh a +
      (-(pt a * pt 3) / ((pt b - pt a) * (pt 3 - pt b))) • sh b,
    add_mem (Submodule.smul_mem _ _ (m a (by simp) ha)) (Submodule.smul_mem _ _ (m b (by simp) hb)),
    (pt a * pt b / ((pt 3 - pt a) * (pt 3 - pt b))) • sh 3,
    Submodule.smul_mem _ _ (Submodule.subset_span (by simpa using h3)), ?_, fun d _ hd => by simp [hp d hd]⟩
  have := pt_ne hab; have := pt_ne ha; have := pt_ne hb
  refine LinearMap.ext fun d => ?_
  simp [helped, sh]
  field_simp
  ring

/-- **Witness.** At `N = 4`, `q = 3`, `f = 1` the late party votes with its share and the slope, the two helpers'
points are the pins, all premises hold, and the vote holds exactly `f + 1 = 2` values. -/
theorem late_vote_witness : let X := helped {sh 3, co 3} subset_rfl
    X.Hides 3 1 ∧ X.Pins 3 {help 0, help 1} ∧ X.OpensSoundly 3 3 {help 0, help 1} ∧ finrank ℚ (X.vote 3) = 2 := by
  intro X
  have h2 : X.Pins 3 {help 0, help 1} := by
    have hv : ∀ i, help i ∈ X.pub ⊔ X.vote 3 := fun i => Submodule.mem_sup_right
      (add_mem (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    rintro p (rfl | rfl)
    · exact ⟨hv 0, 0, by decide, Submodule.subset_span (by simp)⟩
    · exact ⟨hv 1, 1, by decide, Submodule.subset_span (by simp)⟩
  have h3 : X.OpensSoundly 3 3 {help 0, help 1} := helped_opens _ _ (by simp) _ fun d hd => by
    have a := hd (help 0) (by simp); have b := hd (help 1) (by simp)
    simp [help, pt] at a b
    linarith
  refine ⟨helped_hides _ _, h2, h3, le_antisymm ?_ (late_vote 4 3 1 ℚ _ X 3 _ (by norm_num) (by norm_num)
    (helped_hides _ _) h2 h3)⟩
  have : X.vote 3 = Submodule.span ℚ (({sh 3, co 3} : Finset _) : Set (Dual ℚ (Fin 4 → ℚ))) := by simp [X, helped]
  rw [this]
  exact (finrank_span_finset_le_card _).trans card_le_two

/-- **Control.** If the party was awake and pinned its own share, one value is enough. -/
theorem late_vote_control : let X := helped {sh 3} (by simp)
    X.Hides 3 1 ∧ X.OpensSoundly 3 3 {sh 3} ∧ sh 3 ∈ X.vote 3 ∧ finrank ℚ (X.vote 3) ≤ 1 := by
  intro X
  refine ⟨helped_hides _ _, helped_opens _ _ (Set.mem_singleton _) _ fun d hd => hd _ (Set.mem_singleton _), ?_, ?_⟩
  all_goals rw [show X.vote 3 = Submodule.span ℚ {sh 3} by simp only [X, helped, if_true]]
  · exact Submodule.mem_span_singleton_self _
  · by_cases h : sh 3 = 0
    · rw [h, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton h).le

/-- Degree two at 3 of 4, with one public pin of the value (the identity stands for an injective hash). -/
def onePin : Sharing 4 (ℚ × ℚ × ℚ) ℚ ℚ ℚ where
  pub w := w.1
  share w i := w.1 + w.2.1 * pt i + w.2.2 * pt i ^ 2
  val w := w.1
  comb p S x := if curve.comb () S x = some p then some p else none
  reads p S x y h := by rw [curve.reads () S x y h]

/-- **Control.** One pin of the value makes it unique and binds no share, since votes are not judged alone. -/
theorem alone_control : onePin.Correct 3 ∧ onePin.Unique 3 1 ∧
    ∀ i, ∃ w w', onePin.pub w = onePin.pub w' ∧ onePin.share w i ≠ onePin.share w' i := by
  refine ⟨fun w S hS => if_pos (pins_control.1 w S hS), fun w S F x y _ _ _ h => ?_,
    fun i => ⟨(0, 0, 0), (0, 1, 0), rfl, by simpa [onePin] using (pt_pos i).symm⟩⟩
  simp only [onePin] at h ⊢
  split_ifs at h
  exact (Option.some.inj h).symm

end LowerBounds.Seeds.Witness
