import Signer.LatLaw
/-! One attempt against its simulation, the entropy of w1, and the chance to guess a hidden z. -/
namespace MlDsa.Signer
open Skel Classical Spec
open Problems (Y Mat matLaw tOf)
attribute [local irreducible] Rejected.Lat.box Rejected.Lat.D Rejected.Lat.hi6 Rejected.Lat.fZ Rejected.Lat.fR maskLaw passLaw matLaw
  Lat.enc Lat.lst Lat.ints Lat.toZ Lat.ofZ Lat.c1 Lat.c2 Rejected.app Rejected.flat Lat.rejA Lat.back Lat.passes

/-- δ bounds the distance of an attempt from its simulation, and the chance of each value of w1. -/
structure Spread (δ : Rat) (A : Mat) : Prop where
  nonneg : 0 ≤ δ
  close : ∀ chal s r y, Problems.Short s → (∃ n : Nat, n ≤ 39 ∧ Sig.IsChallenge n (chal y)) →
    Close δ (maskLaw.map fun m => realView A chal s r m y) ((simView A chal (tOf A s) r y).map (·.1))
  entropy : ∀ r x, maskLaw.Pr (fun m => decide (high (commitment A r m) = x)) ≤ (1 + δ) / 2 ^ 5589
  simEntropy : ∀ chal t r y x, (simView A chal t r y).Pr (fun p => decide (p.1.w1 = x)) ≤ (1 + δ) / 2 ^ 5589

namespace Lat
open Finset Skel.Dist Rejected.Lat
open Rejected (avg prob app)

theorem avg_mono {α : Type} (s : Finset α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem avg_lin {α : Type} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) : avg s (fun x => 2 * f x + c) = 2 * avg s f + c := by
  have p : (0 : ℝ) < s.card := Nat.cast_pos.2 (card_pos.2 hs)
  unfold avg
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ _ p.ne']
theorem cast_pow2 (C : ℚ) (n : Nat) : ((C / 2 ^ n : ℚ) : ℝ) = C / 2 ^ n := by push_cast; rfl
theorem quarter (n : Nat) : ((1 / 2 ^ n : ℚ) : ℝ) = 4 * (1 / 2 ^ (n + 2)) := by
  rw [cast_pow2, Rat.cast_one, pow_add]
  have : (0 : ℝ) < 2 ^ n := by positivity
  field_simp
  norm_num
theorem pos_pow2 (n : Nat) : (0 : ℝ) < 1 / 2 ^ n := by positivity
theorem div_pow2 {C : ℚ} (h : 0 ≤ C) (n : Nat) : 0 ≤ C / 2 ^ n := div_nonneg h (by positivity)
theorem sum_le_of_lists {α β : Type} (S : Finset α) (φ : α → β) (inj : ∀ a b, φ a = φ b → a = b) (f : β → ℚ) (C : ℚ)
    (h : ∀ l : List β, l.Nodup → lsum l f ≤ C) : ∑ a ∈ S, ((f (φ a) : ℚ) : ℝ) ≤ C := by
  have := h (S.toList.map φ) (List.Pairwise.map _ (fun _ _ h e => h (inj _ _ e)) (nodup_toList _))
  rw [lsum_map] at this
  rw [← sum_cast _ fun a => f (φ a)]
  exact Rat.cast_le.2 this
theorem margin (r : Req) : (65458 : Int) ≤ 130994 - r.b ∧ (130994 : Int) - r.b ≤ 130994 := by
  have := r.b.2
  omega
/-- The simulator, on vectors. -/
theorem sim_E (A : Mat) (chal : Y → Sig.NP Int) (t) (r : Req) (y : Y) (g : View × List Int → Rat) :
    (simView A chal t r y).E g = maskLaw.E fun m => (passLaw r.b).E fun z =>
      g (mk y (hi6 (back A (chal y) t r (ofZ 4 z))) (fZ (130994 - r.b) (ofZ 4 m)) (fR (back A (chal y) t r (ofZ 4 z)))
        ((shown (fZ (130994 - r.b) (ofZ 4 m)) (fR (back A (chal y) t r (ofZ 4 z))) (ofZ 4 z)).filter (passes A (chal y) t r)), ints (ofZ 4 z)) := by
  unfold simView
  rw [E_bind]
  refine E_congr_supp fun m hm => ?_
  rw [E_map]
  refine E_congr_supp fun z hz => ?_
  have := sim_eq A (chal y) t r y m z (mask_supp hm) (pass_supp r.b.2 hz)
  dsimp only at this ⊢
  rw [this.1, this.2]

/-- Each string is the encoding of at most one vector of high parts, so it is hit as rarely as one vector. -/
theorem hit_le {S : Finset (V 4)} {f : V 4 → V 4} {a : ℝ} {δ : Rat} {n : Nat} (ha : a ≤ δ)
    (h : ∀ w, prob S (fun z => hi6 (f z) = w) ≤ (1 + a) / 2 ^ n) (x : Bytes) :
    avg S (fun z => (ind (decide (enc (hi6 (f z)) = x)) : ℚ)) ≤ (((1 + δ) / 2 ^ n : ℚ) : ℝ) := by
  obtain ⟨w, hw⟩ : ∃ w : V 4, ∀ u : V 4, enc (hi6 u) = x → hi6 u = w := by
    by_cases c : ∃ u : V 4, enc (hi6 u) = x
    · obtain ⟨u, e⟩ := c
      exact ⟨hi6 u, fun u' e' => enc_inj (e'.trans e.symm)⟩
    · exact ⟨0, fun u e => absurd ⟨u, e⟩ c⟩
  have key := h w
  rw [Rejected.Pass.prob_eq_sum] at key
  refine le_trans (le_trans (avg_mono _ fun z => ?_) key) ?_
  · by_cases c : enc (hi6 (f z)) = x
    · rw [if_pos (hw _ c), decide_eq_true c, ind_true, Rat.cast_one]
    · rw [decide_eq_false c, ind_false, Rat.cast_zero]
      split_ifs
      · exact zero_le_one
      · exact le_refl _
  · rw [cast_pow2, Rat.cast_add, Rat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
theorem spread {δ : Rat} (A : Mat) (h : 2 * D (rejA A) ≤ (δ : ℝ)) : Spread δ A := by
  have d0 := D_nonneg (rejA A)
  have d1 : D (rejA A) ≤ (δ : ℝ) := by linarith
  have p : 0 ≤ δ := (Rat.cast_le (K := ℝ)).1 (by rw [Rat.cast_zero]; linarith)
  refine ⟨p, fun chal s r y hs hc g hg => ?_, fun r x => ?_, fun chal t r y x => ?_⟩
  · obtain ⟨h1, h2⟩ := size_c hs hc
    have key := close (rejA A) (c1 (chal y) s) (c2 (chal y) s) (toZ 4 (polys r.v)) h1 h2 _ (margin r)
      (fun a b c d => (g (mk y a b c (d.filter (passes A (chal y) (tOf A s) r))) : ℝ)) fun a b c d => by
        have := hg (mk y a b c (d.filter (passes A (chal y) (tOf A s) r)))
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    rw [E_map, E_map, sim_E, E_congr _ fun m => congrArg g (real_eq A chal s r m y)]
    refine (Rat.cast_le (K := ℝ)).1 ?_
    rw [Rat.cast_add,
      mask_avg fun f => g (mk y (hi6 (app (Rejected.flat (rejA A)) f + toZ 4 (polys r.v))) (fZ (130994 - r.b) (f + c1 (chal y) s))
        (fR (app (Rejected.flat (rejA A)) f + toZ 4 (polys r.v) - c2 (chal y) s))
        ((shown (fZ (130994 - r.b) (f + c1 (chal y) s)) (fR (app (Rejected.flat (rejA A)) f + toZ 4 (polys r.v) - c2 (chal y) s))
          (f + c1 (chal y) s)).filter (passes A (chal y) (tOf A s) r))),
      mask_avg fun f => (passLaw r.b).E fun z => g (mk y (hi6 (back A (chal y) (tOf A s) r (ofZ 4 z))) (fZ (130994 - r.b) f)
        (fR (back A (chal y) (tOf A s) r (ofZ 4 z))) ((shown (fZ (130994 - r.b) f) (fR (back A (chal y) (tOf A s) r (ofZ 4 z))) (ofZ 4 z)).filter (passes A (chal y) (tOf A s) r)))]
    refine le_trans key (add_le_add (avg_mono _ fun f => le_of_eq ?_) h)
    rw [pass_avg r.b.2 fun z => g (mk y (hi6 (back A (chal y) (tOf A s) r z)) (fZ (130994 - r.b) f)
      (fR (back A (chal y) (tOf A s) r z)) ((shown (fZ (130994 - r.b) f) (fR (back A (chal y) (tOf A s) r z)) z).filter (passes A (chal y) (tOf A s) r)))]
    simp only [back_key]
  · refine (Rat.cast_le (K := ℝ)).1 ?_
    unfold Dist.Pr
    simp only [high_commitment]
    rw [mask_avg fun f => ind (decide (enc (hi6 (app (Rejected.flat (rejA A)) f + toZ 4 (polys r.v))) = x))]
    exact hit_le d1 (entropy (rejA A) _) x
  · unfold Dist.Pr
    rw [sim_E]
    refine E_le_const _ (div_pow2 (add_nonneg zero_le_one p) _) fun m _ => (Rat.cast_le (K := ℝ)).1 ?_
    refine le_of_eq_of_le (pass_avg r.b.2 fun z => ind (decide (enc (hi6 (back A (chal y) t r z)) = x))) (hit_le d1 (fun w => ?_) x)
    unfold back
    simp only [add_sub_assoc]
    exact entropy_inner (rejA A) _ w _ (margin r)
end Lat
open Lat Rejected.Lat Finset in
theorem lattice : ∃ δ : Mat → Rat, (∀ A, Spread (δ A) A) ∧ matLaw.E δ ≤ 1 / 2 ^ 424 := by
  have pos := pos_pow2 426
  have m := D_mean
  have e := quarter 424
  generalize (1 : ℝ) / 2 ^ 426 = x at pos m e
  choose d h1 h2 using fun M : Rejected.Mat 4 4 => exists_rat_btwn (lt_add_of_pos_right (2 * D M) pos)
  refine ⟨fun A => d (rejA A), fun A => spread A (h1 _).le, (Rat.cast_le (K := ℝ)).1 ?_⟩
  rw [mat_avg d, e]
  refine le_trans (avg_mono _ fun M => (h2 M).le) ?_
  rw [avg_lin ⟨fun _ _ _ => 0, mem_univ _⟩]
  generalize Rejected.avg univ D = a at m
  linarith
open Lat Rejected.Lat Finset Skel.Dist in
theorem guess (A : Mat) (chal) (t) (r : Req) (y : Y) (F : View → List Int → Rat) (C : Rat) (h0 : ∀ v z, 0 ≤ F v z)
    (hC : ∀ v (l : List (List Int)), l.Nodup → lsum l (F v) ≤ C) :
    (simView A chal t r y).E (fun p => if p.1.z = none then F p.1 p.2 else 0) ≤ C / 2 ^ 6000 := by
  have C0 : 0 ≤ C := hC ⟨y, [], [], [], none⟩ [] List.nodup_nil
  have box := Rejected.Lat.guess _ (margin r) (back A (chal y) t r)
  generalize 6000 = n at box ⊢
  rw [sim_E]
  refine E_le_const _ (div_pow2 C0 _) fun m _ => ?_
  generalize fZ (130994 - r.b) (ofZ 4 m) = fz
  have key := box (fun a b z => (F (mk y a fz b none) (ints z) : ℝ)) C
    (fun a b z => by exact_mod_cast h0 _ _) fun a b => sum_le_of_lists _ ints (fun _ _ => ints_inj) _ C (hC (mk y a fz b none))
  rw [← pass_avg r.b.2 fun z => F (mk y (hi6 (back A (chal y) t r z)) fz (fR (back A (chal y) t r z)) none) (ints z)] at key
  refine Rat.le_trans (E_mono _ fun z => ?_) ((Rat.cast_le (K := ℝ)).1 (le_trans key (le_of_eq (cast_pow2 C _).symm)))
  dsimp only
  generalize Option.filter _ (shown fz _ _) = o
  cases o with
  | none => exact Rat.le_refl
  | some u => exact h0 _ _
end MlDsa.Signer
