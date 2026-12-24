import RangeKeys.Proof.TightPlan
import RangeKeys.Proof.FullFew
import RangeKeys.Proof.ListsTop
/-! # The tight reading, from the last hop and the counts -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Tight
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w n m u : ℕ}

/-- The hops up to the ideal game. -/
theorem near_ideal (H : Hops) (hG : G.Fit E w) {𝒜 : RangeKeys.Adversary G} {v : Rules} (hA : RangeKeys.Asks 𝒜 n m)
    (hv : v.Bounds RangeKeys.Move.isHash 𝒜) : let c := G.extra w n m
    √((realGame G).chance 𝒜) ≤ √((idealGame E true).chance 𝒜 + v.collide 2 c (1 / 2 ^ 512)
      + v.factor 1 c (2 ^ 512) + v.hideE 1 c (1 / q ^ 17)) + v.hideX 1 c (1 / q ^ 17) := by
  intro c
  obtain ⟨⟨p1, o1⟩, ⟨p2, o2⟩, -⟩ := H.counts G E w hG 𝒜 n m hA
  have b1 := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ p1).1 (frame_nonempty G ()) 𝒜 v.toGains c o1 hv.1
  have b2 := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ p2).1 (frame_nonempty G fun _ => none) 𝒜 v.toGains c o2 hv.1
  have k := Hop.keysApart Op (Label G) (Label G) (fun _ => Dig × Cover G) Eq (sealLaw G) ((RangeKeys.naming E).run 𝒜)
    (v.toGains.under (max · 1) c) (fun _ _ _ a b => a.trans b.symm) (by convert b1 using 2 with x; cases x <;> rfl)
  have f := Hop.factors (Label G × Op) (Label G) Dig (fun _ => Cover G) Prod.fst ((RangeKeys.reading E).run 𝒜) _ (2 ^ 512) false
    (by positivity) card_dig.ge b2
  have a2 := H.reshares G E w hG 𝒜
  have a3 := H.seals G E w hG 𝒜
  have a4 := H.reads G E w hG 𝒜
  have a5 : _ ≤ _ + v.collide 2 c (1 / 2 ^ 512) := H.guards G E w hG 𝒜 n m v.toGains hA hv.1
  simp only [Near, Gains.under, card_op, max_self, one_mul, zero_add, Bool.not_false] at k f
  refine (Real.sqrt_le_sqrt a2).trans (k.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)) le_rfl))
  exact a3.trans (f.trans (add_le_add (a4.trans a5) le_rfl))
theorem under_twice (v : Rules) (c : ℕ) : (v.under (max · 1) 0).under (max · 2) c = v.under (max · 2) c := by
  have e (k : ℕ) : max (max k 2) 1 = max k 2 := by omega
  simp only [Rules.under, Gains.under, e, mul_zero, add_zero]
theorem side_counted (S : Signer) (W σ0 eS μ) (𝒜 : Many.Adversary S) (k c : ℕ) :
    Many.sideRules S W σ0 eS μ u m 𝒜 ((Rules.counted k).under (max · 2) c) = Many.sideRules S W σ0 eS μ u m 𝒜 (.counted (2 * k + c)) := by
  have e (j : ℕ) : (((2 : ℕ) : ℝ) * k + ((j + 1 * c : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) * ((2 * k + c : ℕ) : ℝ) + j := by push_cast; ring
  simp only [Many.sideRules, Rules.under, Gains.under, Rules.counted, Gains.counted, show max 1 2 = 2 from rfl, e]
variable (H : Hops) (T : Together) (C : ManyCounts) (B : Many.BoundRules)
include H T
theorem real_le (hG : G.Fit E w) {𝒜 : RangeKeys.Adversary G} {v : Rules} (hA : RangeKeys.Asks 𝒜 n m)
    (hN : ∀ i, Lists.Names asked (𝒜 i) u) (hv : v.Bounds RangeKeys.Move.isHash 𝒜) {y : ℝ}
    (hy : Many.chance G.signer u (toMany E 𝒜) ≤ y) : (realGame G).chance 𝒜 ≤ lifted v (G.extra w n m) y := by
  have b := near_ideal H hG hA hv
  have t := T G E w hG 𝒜 u hN
  refine le_liftFew (chance_nonneg _ _) (b.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  linarith
include C
theorem reduces_of : Reduces := fun G E w hG 𝒜 n m _ v _ hE hA hN hv =>
  ⟨(Full.broken_split hG hE 𝒜 hA.2).trans (add_le_add le_rfl (real_le H T hG hA hN hv le_rfl)), C G E w hG 𝒜 n m v hA hv⟩
include B
variable (hG : G.Fit E w) (hX : X.Fit) {W : Widths} {σ0 : ℝ × ℝ} {eS μ : ℝ} (fit : G.signer.Fit W eS μ)
  (sp : Many.Splits G.signer W σ0) {𝒜 : Full.Adversary G X} {Ev : Ending G → Prop} {t : ℝ}
  (split : RangeKeys.chance (Full.toBase E 𝒜) Ev ≤ t + (realGame G).chance (Full.toBase E 𝒜)) (hA : Full.Asks 𝒜 n m)
  (hN : ∀ i, Lists.Names askedFull (𝒜 i) u)
include hG hX fit sp split hA hN
/-- The game with seeds, for an event that splits into a part `t` and the real game. -/
theorem full_rules {v : Rules} (hv : v.Bounds Full.Move.isHash 𝒜) :
    Full.chance 𝒜 Ev ≤ liftFew v 0 0 (t + inner E (Full.toBase E 𝒜) u W σ0 eS μ w n m v) := by
  have hB := Full.toBase_asks E hA
  have hvB := Full.toBase_bounds (E := E) hA hv
  have c := C G E w hG _ n m _ hB hvB
  have s := B G.signer W σ0 eS μ u fit sp _ m _ c.2 c.1
  rw [under_twice] at s
  have real := real_le H T hG hB (names_toBase E hN) hvB s
  have e : lifted (v.under (max · 1) 0) (G.extra w n m) = lifted v (G.extra w n m) := by
    funext x
    simp only [lifted, liftFew, Rules.under, Gains.under, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl]
  rw [e] at real
  have nb := near_few (Ev := Ev) hG hX hA hv.1
  refine le_liftFew ENNReal.toReal_nonneg (nb.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  simp only [add_zero, inner]; linarith
theorem full_counted {k : ℕ} (hv : (Rules.counted k).Bounds Full.Move.isHash 𝒜) : let c := 2 * k + G.extra w n m
    Full.chance 𝒜 Ev ≤ t + Many.sideRules G.signer W σ0 eS μ u m (toMany E (Full.toBase E 𝒜)) (.counted c)
      + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17 := by
  intro c
  have hB := Full.toBase_asks E hA
  have hvB := Full.toBase_bounds (E := E) hA hv
  have cs := C G E w hG _ n m _ hB hvB
  have s := B G.signer W σ0 eS μ u fit sp _ m _ cs.2 cs.1
  rw [under_twice, side_counted] at s
  have b := near_ideal H hG hB hvB
  have r := T G E w hG _ u (names_toBase E hN)
  have nb := near_few (Ev := Ev) hG hX hA hv.1
  have s0 : 0 ≤ (idealGame E true).chance (Full.toBase E 𝒜) := chance_nonneg _ _
  have c0 : 0 ≤ RangeKeys.chance (Full.toBase E 𝒜) Ev := ENNReal.toReal_nonneg
  simp only [Rules.under, Gains.under, Rules.counted, Gains.counted, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl,
    Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_zero] at b nb
  have pair (j : ℕ) : (0 : ℝ) ≤ j * (j - 1) := by rcases j with _ | j <;> simp; positivity
  have n1 := pair (2 * k + G.extra w n m); have n2 := pair (k + G.extra w n m)
  push_cast at n1 n2
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ G.extra w n m := Nat.cast_nonneg _
  have q0 : (0 : ℝ) < (q : ℝ) ^ 17 := by norm_num [q]
  have ec : (c : ℝ) = 2 * k + G.extra w n m := by simp only [c]; push_cast; ring
  have m1 : 0 ≤ (2 * (k : ℝ) + G.extra w n m) * (2 * k + G.extra w n m - 1) / 2 * (1 / 2 ^ 512) :=
    mul_nonneg (div_nonneg n1 (by norm_num)) (by positivity)
  have m2 : 0 ≤ ((k : ℝ) + G.extra w n m) * (k + G.extra w n m - 1) / 2 / 2 ^ 512 := div_nonneg (div_nonneg n2 (by norm_num)) (by positivity)
  have m3 : 0 ≤ ((k : ℝ) + G.extra w n m) * (1 / (q : ℝ) ^ 17) := by positivity
  have m4 : 0 ≤ (k : ℝ) * (1 / (q : ℝ) ^ 17) := by positivity
  rw [Real.sqrt_le_sqrt_iff (by linarith)] at b
  rw [Real.sqrt_le_sqrt_iff (by linarith)] at nb
  have t1 : (2 * k + G.extra w n m) * (2 * k + G.extra w n m - 1) / 2 * (1 / 2 ^ 512) +
      (k + G.extra w n m) * (k + G.extra w n m - 1) / 2 / 2 ^ 512 ≤ (c : ℝ) ^ 2 / (2 : ℝ) ^ 512 := by
    rw [mul_one_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [ec]; nlinarith
  have t2 : ((k : ℝ) + G.extra w n m) * (1 / (q : ℝ) ^ 17) + k * (1 / (q : ℝ) ^ 17) ≤ 2 * c / (q : ℝ) ^ 17 := by
    rw [mul_one_div, mul_one_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ q0.le
    rw [ec]; linarith
  linarith
omit hG hX fit sp split hA hN
theorem fullRules_of : FullRules := fun _ _ E _ hG hX _ _ _ _ fit sp _ _ _ _ _ _ hE hA hN hv =>
  full_rules H T C B hG hX fit sp (Full.broken_split hG hE _ (Full.toBase_asks E hA).2) hA hN hv
theorem fullClassically_of : FullClassically := fun _ _ E _ hG hX _ _ _ _ fit sp 𝒜 k _ _ _ _ hE hA hN hk =>
  full_counted H T C B hG hX fit sp (Full.broken_split hG hE _ (Full.toBase_asks E hA).2) hA hN ((rulesMeet _ _ _ _ _).1 𝒜 k hk)
theorem listsRules_of (h : Lists.Reduces) : ListsRules := fun G Y X E w hY hX _ _ _ _ fit sp 𝒜 n m v hA hv =>
  let ⟨a, b, c, d⟩ := h G Y X E w hY 𝒜 n m v hA hv
  a.trans (add_le_add le_rfl (full_rules (G := bare G) (X := bareDealing X) H T C B (bare_fit hY.base) hX fit sp
    (session_split _ (Full.toBase_asks (G := bare G) E b).2) b d c))
theorem listsClassically_of (h : Lists.Reduces) : ListsClassically := fun G Y X E w hY hX W σ0 eS μ fit sp 𝒜 k n m hA hk => by
  intro c
  obtain ⟨a, b, d, d'⟩ := h G Y X E w hY 𝒜 n m _ hA ((rulesMeet _ _ _ _ _).1 𝒜 k hk)
  rw [counted_under] at d
  have e := full_counted (G := bare G) (X := bareDealing X) H T C B (bare_fit hY.base) hX fit sp
    (session_split _ (Full.toBase_asks (G := bare G) E b).2) b d' d
  refine a.trans ?_
  simp only [add_assoc] at e ⊢
  exact add_le_add le_rfl e
omit H T C B in
theorem listsQuantumly_of (h : ListsRules) : ListsQuantumly := fun G Y X E w hY hX W σ0 eS μ fit sp 𝒜 k d j n m hc hA =>
  h G Y X E w hY hX W σ0 eS μ fit sp _ n m _ hA ((rulesMeet _ _ _ _ _).2 𝒜 k d j hc)
end RangeKeys.Tight
