import Pingo.Robust.Proof.Rings.Tosses
import Pingo.Robust.Witness.Rings.Image

/-! # Tosses and sketches: the numbers of the design, runs of the game, and what fails without a condition -/
noncomputable section
namespace Pingo.Robust.Witness.Rings
open Finset Function Classical Common Seeds Robust.Owner Proof.Owner Proof.Rings Witness.Owner
open Seeds.Witness (seventeen)
open scoped Polynomial ENNReal
variable {W M F B α : Type} {n d : ℕ} [Field F] (π : Places n F) (S : Setting W M F n d)

/-! ## After the opening -/

/-- **Nine of 17 places fix a toss** of degree 8 modulo the prime, and the true value and polynomial pass at all 17. -/
theorem agreed_signers (Γ : (ZMod prime)[X]) (h : Γ.degree ≤ 8) :
    (∀ g a, 9 ≤ #{j | zeroed (d := 8) seventeen a j = Γ.eval (seventeen.x j) - g} → g = Γ.eval 0 ∧ a = upper 8 Γ) ∧
    #{j | zeroed seventeen (upper 8 Γ) j = Γ.eval (seventeen.x j) - Γ.eval 0} = 17 :=
  ⟨fun g a c => agreed 17 8 _ _ Γ g a h (by convert c), by rw [filter_true_of_mem fun j _ => zeroed_upper (d := 8) seventeen h j]; rfl⟩

/-- **Control: `d` places pass on each false value.** -/
theorem few_places_agree (Γ : F[X]) (g : F) (J : Finset (Fin n)) (hJ : #J ≤ d) : ∃ a : Fin d → F, ∀ j ∈ J, zeroed π a j = Γ.eval (π.x j) - g :=
  exists_zeroed π hJ _

/-- **Only the sum is fixed.** For some two false values of the owners all places pass on their sum. -/
theorem false_values_agree (Γ Γ' : F[X]) (h : Γ.degree ≤ d) (h' : Γ'.degree ≤ d) : ∃ g g' : F, g ≠ Γ.eval 0 ∧ g' ≠ Γ'.eval 0 ∧
    ∀ j, zeroed π (upper d (Γ + Γ')) j = (Γ + Γ').eval (π.x j) - (g + g') :=
  ⟨Γ.eval 0 + 1, Γ'.eval 0 - 1, by simp, by simp [sub_eq_self], fun j => by
    rw [zeroed_upper π ((Polynomial.degree_add_le _ _).trans (max_le h h')), Polynomial.eval_add (x := 0)]; ring⟩

/-! ## Sketches -/

/-- **Sketches among 25 parties** at degree 16 with at most eight corrupt, over the field with `q⁸` elements and over the Galois ring. -/
theorem sketches_parties (G : Galois 130) (C : Finset (Fin 25)) (hC : #C ≤ 8) (i l : Fin 25) (hi : i ∉ C) (hl : l ∉ C) :
    (∀ known : Sets 25 16 → Ext, (unif _).map (fun t => value (without i (without l (mixSets C known t)))) = unif Ext) ∧
    ∀ known : Sets 25 16 → G.R, (unif _).map (fun t => value (without i (without l (mixSets C known t)))) = unif G.R :=
  ⟨fun known => sketches 25 16 _ C i l known hi hl (by omega) (by norm_num), fun known => sketches 25 16 _ C i l known hi hl (by omega) (by norm_num)⟩

/-- **Control: a corrupt end knows the mask.** -/
theorem sketch_known {Γ : Type} [AddCommGroup Γ] [Fintype Γ] (C : Finset (Fin n)) (i l : Fin n) (hl : l ∈ C) (known : Sets n d → Γ) :
    (unif (Sets n d → Γ)).map (fun t => value (without i (without l (mixSets C known t)))) = .pure (value (without i (without l known))) := by
  rw [← PMF.map_const (unif (Sets n d → Γ))]
  exact congrArg (PMF.map · _) (funext fun t => congrArg (fun p => value (without i p))
    (Seeds.Proof.without_congr fun _ hU => if_neg (Seeds.Proof.not_hidden hl hU)))

/-- **Control: with `n = d + 1` places no set misses both ends**, and the mask is zero. -/
theorem sketch_void {Γ : Type} [AddCommGroup Γ] [Fintype Γ] (C : Finset (Fin (d + 1))) (i l : Fin (d + 1)) (ne : i ≠ l) (known : Sets (d + 1) d → Γ) :
    (unif (Sets (d + 1) d → Γ)).map (fun t => value (without i (without l (mixSets C known t)))) = .pure 0 := by
  rw [← PMF.map_const (unif (Sets (d + 1) d → Γ))]
  refine congrArg (PMF.map · _) (funext fun t => sum_eq_zero fun U _ => ?_)
  by_cases c : i ∈ U.1
  · exact if_pos c
  have u : U.1 = univ.erase i := eq_of_subset_of_card_le (subset_erase.2 ⟨subset_univ _, c⟩) (by simp [U.2])
  simp [without, u, ne.symm]

/-! ## Before the opening -/
variable [Fintype W] [Fintype M] [Fintype B] [Nonempty B] (fe : B → F)

lemma pi_at {I β : Type} [Fintype I] (l : I → PMF β) (i : I) : (Subgaussian.pi l).map (· i) = l i :=
  ext_mean fun g => by rw [mean_map, mean_pi_last _ i]; simp only [update_self, mean_const]

/-- Programs for the game with guesses. -/
abbrev Guesser (W M F : Type) [Field F] (n d : ℕ) := Prog (Robust.Owner.Call W M F n ⊕ Finset W × F) (Two (Robust.Owner.Call.Ans d) fun _ => Prop)
/-- The result of a program, and whether a guess was right while an honest owner had not shown. -/
def outcome (A : Guesser W M F n d α) : PMF (α × Prop) :=
  (S.guessing π fe).start.bind fun u => (lawWith (S.guessing π fe).answer A u).map fun z => (z.1, z.2.2)
/-- The chance that `Unguessed` bounds. -/
def noted (A : Guesser W M F n d α) : ℝ≥0∞ :=
  ((S.guessing π fe).start.bind fun u => (lawWith (S.guessing π fe).answer A u).map (·.2.2)) True

/-- **Guesses over a signer set of 17**, with eight corrupt places and pieces of 255 bits: `(m + k) 2⁻²⁵⁴` for `m` tests and `k` guesses. -/
theorem unguessed_signers (S : Setting W M (ZMod prime) 17 8) (hC : #S.corrupt ≤ 8) (A : Guesser W M (ZMod prime) 17 8 α) (m k : ℕ)
    (hm : Law.Calls (Sum.elim Robust.Owner.Call.tests fun _ => false) A m) (hk : Law.Calls Sum.isRight A k) : noted seventeen S reduced A ≤ (m + k) * (1 / 2 ^ 254) :=
  unguessed 17 8 W M _ _ α seventeen S reduced _ A m k hC (by norm_num) Seeds.Proof.fieldPiece.2 hm hk

/-- Has the owner of `w` show as in a toss, with `χ = 0`, and goes on with the value that it sent. -/
def toss (w : W) (m : M) (k : F → Guesser W M F n d Prop) :
    Guesser W M F n d Prop :=
  .ask (.inl (.show w ⟨0, m, 1⟩ 0)) fun a => a.elim (.ret False) fun a => k a.1

variable {S} {w w' : W} {m m' : M}
omit [Fintype W] [Fintype M] in
/-- **A toss is a showing with `χ = 0`.** The owner sends the value and the other coefficients of its polynomial. -/
theorem toss_shown (t r) (h : S.Shows (fun w => (r.1 w).map (·.mask)) w ⟨0, m, 1⟩) :
    (S.step π t (.show w ⟨0, m, 1⟩ 0) r).1 = some ((S.poly π t (.inl w)).eval 0, upper d (S.poly π t (.inl w))) := by
  simp only [Setting.step, if_pos h]
  simp

section Two
variable (hw : S.owner (.inl w) ∉ S.corrupt) (hm : S.owner (.inr m) = S.owner (.inl w)) (ne : w' ≠ w)
  (hw' : S.owner (.inl w') ∉ S.corrupt) (hm' : S.owner (.inr m') = S.owner (.inl w')) (ne' : m' ≠ m)
include hw hm ne hw'

/-- **Between two showings.** One of two honest owners has shown. A guess of the sum is right, and is noted, exactly if it holds the value of the other owner. -/
theorem guess_between (y : F) : outcome π S fe (toss w m fun g => .ask (.inr ({w, w'}, g + y)) .ret) =
    (first S π fe (.inl w')).map fun Γ => (y = Γ.eval 0, y = Γ.eval 0) := by
  rw [outcome, guessing_run S π fe _ Prod.mk, ← pi_at (first S π fe) (.inl w'), PMF.map_comp]
  refine congrArg _ (funext fun P => ?_)
  have s : S.Shows (fun _ => none) w ⟨0, m, 1⟩ := ⟨hw, rfl, hm, nofun, one_ne_zero, by simp⟩
  simp [toss, lawWith, guessOf, stepOf, s, ne, ne.symm, hw', PMF.pure_map]

include hm' ne' in
/-- **Control: after the last showing a guess is right with certainty**, and it is not noted. The two labels may have one owner, since the game has no rule of one showing for each pool or block. -/
theorem guess_after : outcome π S fe (toss w m fun g => toss w' m' fun g' => .ask (.inr ({w, w'}, g + g')) .ret) = .pure (True, False) := by
  rw [outcome, guessing_run S π fe _ Prod.mk, ← PMF.bind_const (Subgaussian.pi (first S π fe)) (.pure _)]
  refine congrArg _ (funext fun P => ?_)
  have s : S.Shows (fun _ => none) w ⟨0, m, 1⟩ := ⟨hw, rfl, hm, nofun, one_ne_zero, by simp⟩
  have s' : S.Shows (fun v => (update (fun _ => none) w (some (⟨0, m, 1⟩ : Robust.Owner.Scene M F)) v).map (·.mask)) w' ⟨0, m', 1⟩ :=
    ⟨hw', by simp [ne], hm', fun v => by by_cases h : v = w <;> simp [h, ne'.symm], one_ne_zero, by simp⟩
  simp [toss, lawWith, guessOf, stepOf, s, s', ne.symm, PMF.pure_map]
end Two

/-- **A toss of two owners among 17 signers**, with eight corrupt places and pieces of 255 bits. After one showing a guess is noted with chance at most `2⁻²⁵⁴`, and after both it is right. -/
theorem toss_signers : let S : Setting Bool Bool (ZMod prime) 17 8 := ⟨Iio 8, Sum.elim (cond · 9 8) (cond · 9 8), 0⟩;
    #S.corrupt = 8 ∧ (∀ y, noted seventeen S reduced (toss false false fun g => .ask (.inr ({false, true}, g + y)) .ret) ≤ 1 / 2 ^ 254) ∧
    outcome seventeen S reduced (toss false false fun g => toss true true fun g' => .ask (.inr ({false, true}, g + g')) .ret) = .pure (True, False) := by
  intro S
  refine ⟨by simp [S], fun y => (unguessed_signers S (by simp [S]) _ 0 1 ?_ ?_).trans_eq (by simp), ?_⟩
  · exact ⟨le_rfl, fun a => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
  · exact ⟨Nat.zero_le _, fun a => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
  · convert guess_after seventeen reduced (S := S) (w := false) (w' := true) (m := false) (m' := true) (by simp [S]) rfl (by simp) (by simp [S]) rfl (by simp)

/-- **A sum with no honest owner is guessed with certainty**, and the guess is not noted. -/
theorem corrupt_sum_guessed (s : Finset W) (hs : ∀ w ∈ s, S.owner (.inl w) ∈ S.corrupt) :
    outcome π S fe (.ask (.inr (s, ∑ w ∈ s, value (without (S.owner (.inl w)) (S.known (.inl w))))) .ret) = .pure (True, False) := by
  rw [outcome, guessing_run S π fe _ Prod.mk, ← PMF.bind_const (Subgaussian.pi (first S π fe)) (.pure _)]
  refine bind_congr_support _ fun P hP => ?_
  have e := sum_congr rfl fun w h => value_corrupt π fe (hs w h) (mem_pi hP (.inl w))
  have z : ¬ ∃ w ∈ s, S.owner (.inl w) ∉ S.corrupt := fun ⟨w, a, b⟩ => b (hs w a)
  simp [lawWith, guessOf, e, z, PMF.pure_map]

/-- **Control: with `d + 1` corrupt places no set is hidden**, and the value of an honest owner is guessed with certainty before it is shown. -/
theorem many_corrupt_guess (hC : d + 1 ≤ #S.corrupt) (hw : S.owner (.inl w) ∉ S.corrupt) :
    outcome π S fe (.ask (.inr ({w}, value (without (S.owner (.inl w)) (S.known (.inl w))))) .ret) = .pure (True, True) := by
  rw [outcome, guessing_run S π fe _ Prod.mk, ← PMF.bind_const (Subgaussian.pi (first S π fe)) (.pure _)]
  refine bind_congr_support _ fun P hP => ?_
  obtain ⟨t, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_pi hP (.inl w))
  rw [show mixSets S.corrupt (S.known (.inl w)) (fe ∘ t) = S.known (.inl w) from
    funext fun U => if_neg fun h => by have := card_le_card h; have := U.2; omega] at e
  simp [lawWith, guessOf, ← e, hw, Seeds.Proof.eval_poly_zero, PMF.pure_map]

variable [Fintype F]
omit [Fintype W] [Fintype M] in
lemma value_unif {u : W ⊕ M} (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hu : S.owner u ∉ S.corrupt) : (first S π id u).map (·.eval 0) = unif F := by
  rw [show first S π id u = _ from blinds_poly π hu hC hn _, PMF.map_bind]
  simp only [PMF.map_comp, comp_def, whole_zero]
  exact (congrArg _ (funext fun v => PMF.map_const _ v)).trans (PMF.bind_pure _)

/-- **The bound is reached by one guess.** With uniform pieces it is right and noted with chance `1/|𝔽|`. -/
theorem one_guess (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hw : S.owner (.inl w) ∉ S.corrupt) (y : F) :
    noted π S id (.ask (.inr ({w}, y)) .ret) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [noted, guessing_run S π id _ fun _ r => r, ← mean_ind_true, ← unif_apply y, ← mean_ind_eq, ← value_unif π hC hn hw,
    ← pi_at (first S π id) (.inl w), mean_bind, mean_map, mean_map]
  exact mean_congr _ fun P _ => by simp [lawWith, guessOf, hw, eq_comm]

/-- **Control: tests must be counted.** At degree 0 a test tells whether the value is `y`. One test and one guess then succeed with chance `2/|𝔽|`, which is `(m + k) γ` and twice `k γ`. -/
theorem test_then_guess (S : Setting W M F n 0) (hC : S.corrupt = ∅) (hn : 2 ≤ n) (hm : S.owner (.inr m) = S.owner (.inl w)) (j : Fin n) {y y' : F} (ne : y ≠ y') :
    noted π S id (.ask (.inl (.test j (only S w m 0 0) y)) fun ok => .ask (.inr ({w}, if ok then y else y')) .ret) = 2 * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hw : S.owner (.inl w) ∉ S.corrupt := by simp [hC]
  have two : mean (unif F) (fun a => ind (a = y ∨ a = y')) = 2 * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [mean_congr (g' := fun a => ind (a = y) + ind (a = y')) _ fun a _ => by by_cases h : a = y <;> simp [h, ne], mean_add, mean_ind_eq, mean_ind_eq,
      unif_apply, unif_apply, two_mul]
  rw [noted, guessing_run S π id _ fun _ r => r, ← mean_ind_true, ← two, ← value_unif π (by simp [hC]) hn hw,
    ← pi_at (first S π id) (.inl w), mean_bind, mean_map, mean_map]
  refine mean_congr _ fun P hP => ?_
  obtain ⟨t, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_pi hP (.inl w))
  have flat : (P (.inl w)).eval (π.x j) = (P (.inl w)).eval 0 := by
    rw [Polynomial.eq_C_of_degree_le_zero (p := P (.inl w)) (e ▸ Seeds.Proof.degree_poly π _)]; simp
  simp only [lawWith, guessOf, stepOf, PMF.pure_bind, mean_map, mean_pure, tests_only S (j := j) (by simp [hC]) hw hm, sum_only, termOf, flat]
  by_cases h : y = (P (.inl w)).eval 0 <;> simp [h, hw, eq_comm]

end Pingo.Robust.Witness.Rings
