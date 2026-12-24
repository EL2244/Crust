import Digest.Family.Proof.Decode
import Digest.Family.Proof.Members
import Digest.Proof.Short

/-!
# Worlds of the ring members are narrow

Call the load of an error, at a place u, the sum of the sizes of its coefficients, each weighed by the range of the
digit that it meets. If every error of the table has a load of at most t at every place, then every set within the
limit passes the test, whoever picks it. Markov's inequality on r^load bounds the chance of one large load, and a
union runs over addresses and places. The secret is taken at its worst. With the weights 13, 8 and 2 in units of 64
the mean load is 37,075, and t is 79,425 for the ring form and 57,770 for its shown part.
-/

namespace Digest.Family

open Finset Matrix

/-! ## A part of uniform coins is uniform -/

section Fair

variable {Ω B C : Type} [Fintype Ω] [Fintype B] [Fintype C]

/-- Sums through π are sums over C, in proportion. -/
def Fair (π : Ω → C) : Prop := ∀ F : C → ℚ, (∑ z, F (π z)) * Fintype.card C = Fintype.card Ω * ∑ c, F c

theorem Fair.snd : Fair (Prod.snd : B × C → C) := fun F => by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  ring

theorem Fair.apply {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) : Fair fun f : ι → C => f i := fun F => by
  rw [Fintype.card_congr (Equiv.funSplitAt i C), ← (Equiv.funSplitAt i C).symm.sum_comp]
  simp only [Equiv.funSplitAt_symm_apply, dite_true, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, ← mul_sum, Nat.cast_mul]
  ring

theorem Fair.comp [Nonempty B] {π : Ω → B} {π' : B → C} (h : Fair π) (h' : Fair π') : Fair fun z => π' (π z) :=
  fun F => mul_right_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := B))) <| by
    rw [mul_right_comm, h fun b => F (π' b), mul_assoc, h' F]
    ring

/-- Markov's inequality on r^f. -/
theorem Fair.markov {π : Ω → C} (h : Fair π) (f : C → ℕ) (t : ℕ) {r : ℚ} (hr : 1 ≤ r) :
    #{z | t ≤ f (π z)} * r ^ t * Fintype.card C ≤ Fintype.card Ω * ∑ c, r ^ f c := by
  rw [← h fun c => r ^ f c, ← nsmul_eq_mul, ← sum_const]
  refine mul_le_mul_of_nonneg_right ((sum_le_sum fun z hz => pow_le_pow_right₀ hr (mem_filter.1 hz).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)) (by positivity)

end Fair

variable {p : Params} {A : Type} [Fintype A] [DecidableEq A]

/-- The sizes of the coefficients of e, each weighed by the bound that it meets in entry (a, g) at the place u. -/
def load (w : ℕ → ℕ) (e : Coins p p.ηE) (a : Fin p.width) (g : Fin p.cols) (u : Fin p.n) : ℕ :=
  ∑ v, w (p.bound a g v) * (small p e (u - v)).natAbs

/-- The sum of x^|y| over the coins of one draw y. -/
def moment (η : ℕ) (x : ℚ) : ℚ :=
  ∑ b : Fin η → Bool × Bool, x ^ (∑ i, (((b i).1.toNat : ℤ) - (b i).2.toNat)).natAbs

theorem sum_load (w : ℕ → ℕ) (r : ℚ) (a : Fin p.width) (g : Fin p.cols) (u : Fin p.n) :
    ∑ e, r ^ load w e a g u = ∏ v, moment p.ηE (r ^ w (p.bound a g v)) := by
  have each : ∀ e : Coins p p.ηE, r ^ load w e a g u = ∏ x,
      (r ^ w (p.bound a g (u - x))) ^ (∑ i, (((e x i).1.toNat : ℤ) - (e x i).2.toNat)).natAbs := fun e => by
    rw [load, ← prod_pow_eq_pow_sum, ← (Equiv.subLeft u).prod_comp]
    refine prod_congr rfl fun x _ => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, small, Poly.of_apply, pow_mul]
  simp only [each]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x (b : Fin p.ηE → Bool × Bool) =>
    (r ^ w (p.bound a g (u - x))) ^ (∑ i, (((b i).1.toNat : ℤ) - (b i).2.toNat)).natAbs,
    ← (Equiv.subLeft u).prod_comp]
  refine prod_congr rfl fun v _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, moment]

/-- The coins of a world. -/
abbrev WorldCoins (p : Params) (A : Type) :=
  (Fin p.width → Secret p) × (A → Fin p.width → (Fin p.rank → RP p) × (Fin p.width → Coins p p.ηE))

theorem fair_error (α : A) (r a : Fin p.width) : Fair fun z : WorldCoins p A => (z.2 α a).2 r :=
  (((Fair.snd.comp (Fair.apply α)).comp (Fair.apply a)).comp Fair.snd).comp (Fair.apply r)

omit [Fintype A] in
/-- Small loads make a world narrow. -/
theorem narrow_of_loads {w : ℕ → ℕ} {h t : ℕ} (hh : ∀ a g v, half (p.bound a g v) ≤ w (p.bound a g v) * h)
    (slack : 2 * (p.limit * (p.width * (t * h)) + p.rank * p.n * p.ηK * half p.ρ + half p.ρ') < p.Λ)
    (z : WorldCoins p A) (hz : ∀ α r a g u, load w ((z.2 α a).2 r) a g u ≤ t) :
    Narrow p (.of fun r t => small p (z.1 r t)) fun α =>
      stack p (fun c => (z.2 α c).1) fun r c => lwe p (z.1 r) (z.2 α c).1 ((z.2 α c).2 r) := by
  intro j s hj hs
  refine ⟨hj, fun i => .of fun r c => small p ((z.2 i c).2 r), fun i hi => ?_, fun c g u _ => ?_⟩
  · ext1 r c
    simp only [shift, Equiv.coe_addRight, Pi.add_apply, Pi.single_apply, stack, red, lwe,
      toRows₂_apply, toRows₁_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply]
    split_ifs <;> simp only [fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, add_zero]
  · have one : ∀ i a, ∑ v, |small p ((z.2 i a).2 c) (u - v)| * (half (p.bound a g v) : ℤ) ≤ t * h := by
      intro i a
      have := hz i c a g u
      zify [load] at this
      refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      rw [mul_right_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh a g v) (abs_nonneg _)
    have errors : ∑ i ∈ s, ∑ a, ∑ v, |small p ((z.2 i a).2 c) (u - v)| * (half (p.bound a g v) : ℤ) ≤
        p.limit * (p.width * (t * h)) := by
      calc _ ≤ ∑ _i ∈ s, ∑ _a : Fin p.width, (t * h : ℤ) := sum_le_sum fun i _ => sum_le_sum fun a _ => one i a
        _ ≤ _ := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    have secret : ∑ x, (∑ v, |small p (z.1 c x) v|) * (half p.ρ : ℤ) ≤ (p.rank : ℤ) * p.n * p.ηK * half p.ρ := by
      calc _ ≤ ∑ _x : Fin p.rank, (∑ _v : Fin p.n, (p.ηK : ℤ)) * half p.ρ := sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => abs_small _ v) (by positivity)
        _ = _ := by simp [mul_assoc]
    zify at slack
    simp only [Matrix.of_apply]
    linarith

open Classical in
/-- The tail bound for any parameters, from inequalities between numbers. -/
theorem tail {w : ℕ → ℕ} {h t N k : ℕ} {r W : ℚ} (hr : 1 ≤ r)
    (hh : ∀ a g v, half (p.bound a g v) ≤ w (p.bound a g v) * h)
    (slack : 2 * (p.limit * (p.width * (t * h)) + p.rank * p.n * p.ηK * half p.ρ + half p.ρ') < p.Λ)
    (hW : ∀ a g, ∏ v, moment p.ηE (r ^ w (p.bound a g v)) ≤ W) (hW' : 0 ≤ W)
    (num : (N * (p.width * (p.width * (p.cols * p.n))) : ℕ) * W * 2 ^ k ≤ r ^ (t + 1) * ((4 ^ p.ηE) ^ p.n : ℕ))
    (hA : Fintype.card A ≤ N) : chance ((world p A).map fun x => decide (¬ Narrow p x.1 x.2)) ≤ 2⁻¹ ^ k := by
  rw [world, PMF.map_comp]
  refine chance_map (univ.filter fun z => _ = true) _ (fun z => by rw [mem_filter, and_iff_right (mem_univ z)]) ?_
  let heavy (x : A × Fin p.width × Fin p.width × Fin p.cols × Fin p.n) : Finset (WorldCoins p A) :=
    {z | t + 1 ≤ load w ((z.2 x.1 x.2.2.1).2 x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2}
  have coins : Fintype.card (Coins p p.ηE) = (4 ^ p.ηE) ^ p.n := by simp
  set B : ℚ := r ^ (t + 1) * ((4 ^ p.ηE) ^ p.n : ℕ) with hB
  have pos : 0 < B := by positivity
  have each : ∀ x, #(heavy x) * B ≤ Fintype.card (WorldCoins p A) * W := by
    rintro ⟨α, c, a, g, u⟩
    have := (fair_error α c a).markov (fun e => load w e a g u) (t + 1) hr
    rw [coins, sum_load, mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hW a g) (by positivity))
  have union : #(univ.biUnion heavy) * B ≤
      (N * (p.width * (p.width * (p.cols * p.n))) : ℕ) * (Fintype.card (WorldCoins p A) * W) := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_biUnion_le) pos.le).trans ?_
    rw [Nat.cast_sum, sum_mul]
    refine (sum_le_sum fun x _ => each x).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod (α := A), Fintype.card_prod (α := Fin _),
      Fintype.card_fin]
    gcongr
  refine (Nat.mul_le_mul_right _ (card_le_card (t := univ.biUnion heavy) fun z hz => ?_)).trans ?_
  · by_contra none
    refine of_decide_eq_true (mem_filter.1 hz).2 (narrow_of_loads hh slack z fun α c a g u => ?_)
    by_contra big
    exact none (mem_biUnion.2 ⟨(α, c, a, g, u), mem_univ _, mem_filter.2 ⟨mem_univ _, not_le.1 big⟩⟩)
  · refine (Nat.cast_le (α := ℚ)).1 (le_of_mul_le_mul_right ?_ pos)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc _ = #(univ.biUnion heavy) * B * 2 ^ k := by ring
      _ ≤ (N * (p.width * (p.width * (p.cols * p.n))) : ℕ) * (Fintype.card (WorldCoins p A) * W) * 2 ^ k := by gcongr
      _ = Fintype.card (WorldCoins p A) * ((N * (p.width * (p.width * (p.cols * p.n))) : ℕ) * W * 2 ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left num (by positivity)

theorem chance_mono {α : Type} (μ : PMF α) {f g : α → Bool} (h : ∀ x, f x = true → g x = true) :
    chance (μ.map f) ≤ chance (μ.map g) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs with a b
  exacts [le_rfl, absurd (h x a.symm).symm b, zero_le, le_rfl]

open Classical in
/-- A narrow trapdoor decodes every opening. -/
theorem decodesBut {k : ℕ} (room : Room p) (h : ∀ {A : Type} [Fintype A] [DecidableEq A], Fintype.card A ≤ 2 ^ 64 →
    chance ((world p A).map fun x => decide (¬ Narrow p x.1 x.2)) ≤ 2⁻¹ ^ k) : DecodesBut p k := fun hA =>
  ⟨h hA, (chance_mono _ fun x hx => by
    obtain ⟨α, s, D, X, hα, hs, ho, bad⟩ := of_decide_eq_true hx
    exact decide_eq_true fun narrow => bad (decodingNarrow p room _ s α _ D X (narrow α s hα hs) ho)).trans (h hA)⟩

/-! ## The numbers -/

set_option maxRecDepth 100000 in
/-- The draws of CBD_6 by size. -/
theorem moment_six (x : ℚ) :
    moment 6 x = 924 + 1584 * x + 990 * x ^ 2 + 440 * x ^ 3 + 132 * x ^ 4 + 24 * x ^ 5 + 2 * x ^ 6 := by
  let size (b : Fin 6 → Bool × Bool) := (∑ i, (((b i).1.toNat : ℤ) - (b i).2.toNat)).natAbs
  have counts : (∀ b, size b ∈ range 7) ∧ (List.range 7).map (fun j => #{b | size b = j}) =
      [924, 1584, 990, 440, 132, 24, 2] := by decide +kernel
  rw [moment, ← sum_fiberwise_of_maps_to (fun b _ => counts.1 b) fun b => x ^ size b]
  have each : ∀ j, ∑ b with size b = j, x ^ size b = #{b | size b = j} * x ^ j := fun j => by
    rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], sum_const, nsmul_eq_mul]
  have c := counts.2
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] at c
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
  simp only [each, sum_range_succ, range_zero, sum_empty, c0, c1, c2, c3, c4, c5, c6]
  norm_num

/-- The weight of a digit's range, in units of 64. -/
def weight (b : ℕ) : ℕ := if b = 1654 then 13 else if b = 1022 then 8 else if b = 255 then 2 else 0

theorem prod_period (f : ℕ → ℚ) (m : ℕ) : ∏ v ∈ range (16 * m), f (v % 16) = (∏ j ∈ range 16, f j) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, prod_range_add, ih, pow_succ]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hj)])

/-- The moment of a load in a ring member. -/
def ringMoment (r : ℚ) : ℚ := (∏ j ∈ range 16, let x := r ^ (if j < 5 then 13 else if j < 10 then 8 else
  if j = 10 then 2 else 0); (924 + 1584 * x + 990 * x ^ 2 + 440 * x ^ 3 + 132 * x ^ 4 + 24 * x ^ 5 + 2 * x ^ 6)) ^ 256

theorem ring_moment (limit : ℕ) (r : ℚ) (a g : Fin 1) :
    ∏ v, moment 6 (r ^ weight ((ring limit).bound a g v)) = ringMoment r := by
  rw [ringMoment, ← prod_period, ← Fin.prod_univ_eq_prod_range (n := 4096)]
  refine prod_congr rfl fun v _ => ?_
  have e : weight ((ring limit).bound a g v) =
      if v.val % 16 < 5 then 13 else if v.val % 16 < 10 then 8 else if v.val % 16 = 10 then 2 else 0 := by
    dsimp only [ring]
    split_ifs <;> rfl
  rw [moment_six, e]

theorem ring_weight (limit : ℕ) (a g : Fin 1) (v : Fin 4096) :
    half ((ring limit).bound a g v) ≤ weight ((ring limit).bound a g v) * 64 := by
  dsimp only [ring]
  split_ifs <;> decide

theorem ringDecodes : RingDecodes := decodesBut (ring_room _) fun hA =>
  tail (p := ring 4096) (h := 64) (t := 79425) (r := 11 / 10) (N := 2 ^ 64) (k := 2800) (by norm_num) (ring_weight _)
    (by decide +kernel) (fun a g => (ring_moment 4096 _ a g).le) (by decide +kernel) (by decide +kernel) hA

theorem shownDecodes : ShownDecodes := decodesBut (members.2 1008).2.2.1 fun hA =>
  tail (p := shown 1008) (w := weight) (h := 64) (t := 57770) (r := 21 / 20) (W := ringMoment (21 / 20)) (N := 2 ^ 64)
    (k := 680) (by norm_num) (fun a g v => ring_weight 1008 a g v) (by decide +kernel)
    (fun a g => (ring_moment 1008 (21 / 20) a g).le) (by decide +kernel) (by decide +kernel) hA

end Digest.Family
