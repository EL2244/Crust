import Glaze.Vole.Main
/-! # Honest runs, and controls on checks, columns, trees and chains

`sharedMasks`, `fewMasks`, `cutSum` and `lateJoin` are identities or counts beside the games. No control plays `Verifier` or `Shared` with a gap above zero, or meets the term `L/|K|` of `Verifier`. -/
noncomputable section
namespace Glaze.Vole.Witness
open Common Finset Function
open scoped Classical ENNReal
variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- **Control.** If the values may follow the weights, six constraints, not all true, pass at each key. -/
theorem valuesFirst (e : Module.Basis (Fin 5) F K) (χ : Fin 6 → K) : ∃ w : Fin 6 → F, (∃ l, MvPolynomial.eval w (MvPolynomial.X l : MvPolynomial (Fin 6) F) ≠ 0) ∧
    ∀ m M U, ∃ Y, ∀ Δ, Passes MvPolynomial.X χ Δ m w M U Y := by
  have dep : ¬ LinearIndependent F χ := fun h => by
    have := Module.Finite.of_basis e
    have := h.fintype_card_le_finrank
    rw [Module.finrank_eq_card_basis e] at this; simp at this
  obtain ⟨w, z, l, hl⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨w, ⟨l, by simpa using hl⟩, fun m M U => ⟨sent MvPolynomial.X χ m w M U, fun Δ => ?_⟩⟩
  obtain ⟨d, c⟩ := top_whole (f := MvPolynomial.X) (χ := χ) (fun l => (MvPolynomial.totalDegree_X l).trans_le (by norm_num)) m w M U
  simp only [MvPolynomial.eval_X, z] at c
  rw [Passes, ← eval_whole, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le d), sum_range_succ, c, zero_mul, add_zero, sum_range]; rfl
/-- **Control.** Two messages on one bit under the same masks, with the MAC 1 and the weights 1 and 0, differ by `2 w - 1` at the top. -/
theorem sharedMasks (w : F) (M U : Fin 18 → K) : let f (_ : Unit) : MvPolynomial Unit F := MvPolynomial.X () ^ 2 - MvPolynomial.X ()
    sent f (fun _ => (1 : K)) (fun _ => 1) (fun _ => w) M U 18 - sent f (fun _ => 0) (fun _ => 1) (fun _ => w) M U 18 = 2 * algebraMap F K w - 1 := by
  have h2 (e) := MvPolynomial.homogeneousComponent_of_mem (m := e) (show (MvPolynomial.X () ^ 2 : MvPolynomial Unit F) ∈ MvPolynomial.homogeneousSubmodule Unit F 2 from
    (MvPolynomial.isHomogeneous_X F ()).pow 2)
  have h1 (e) := MvPolynomial.homogeneousComponent_of_mem (m := e) (show (MvPolynomial.X () : MvPolynomial Unit F) ∈ MvPolynomial.homogeneousSubmodule Unit F 1 from
    MvPolynomial.isHomogeneous_X F ())
  have l : lifted (MvPolynomial.X () ^ 2 - MvPolynomial.X () : MvPolynomial Unit F) (fun _ => (1 : K)) (fun _ => w) =
      .C 1 * .X ^ 17 + .C (2 * algebraMap F K w - 1) * .X ^ 18 + .C (algebraMap F K w ^ 2 - algebraMap F K w) * .X ^ 19 := by
    simp only [lifted, map_sub, h1, h2, sum_range_succ]
    simp [map_ofNat]; ring
  simp only [sent, Fintype.sum_unique, l, map_one, map_zero, one_mul, zero_mul, zero_add, Polynomial.coeff_add, add_sub_cancel_right, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
  simp
open Columns in
/-- **An honest start passes** at each key. **Control:** columns that follow the weights can clash under all weights. -/
theorem start {N I : Type} [Fintype N] [Fintype I] (e : Module.Basis (Fin 5) F K) (χ : N → K) :
    (∀ (r : I → N ⊕ Fin 5 → F) u Δ, Columns.Passes e χ r (fun _ => u) (bar e χ u) (fun i => bar e χ (r i)) Δ) ∧ ∀ _ : N, ∃ u : Fin 2 → N ⊕ Fin 5 → F, Clash e χ u := by
  refine ⟨fun r u Δ i => by rw [bar_add, bar_smul], fun ν => ⟨![0, Sum.elim (Pi.single ν 1) fun b => -e.repr (χ ν) b], 0, 1, fun h => ?_, ?_⟩⟩
  · simpa using congrFun h (.inl ν)
  · simp [bar, Pi.single_apply, ite_smul]
/-- **Control.** With 159 masks the 20 sums over a field of 256 elements are not uniform. -/
theorem fewMasks [Fintype K] (card : Fintype.card K = 256) (g : (Fin 159 → ZMod 2) → Fin 20 → K) : (unif _).map g ≠ unif _ := fun h => by
  have s : Surjective g := fun a => by
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_map_iff _ _ _).1 (show a ∈ ((unif _).map g).support by rw [h]; exact PMF.mem_support_uniformOfFintype a)
    exact ⟨x, hx⟩
  have := Fintype.card_le_of_surjective _ s
  simp [card] at this
/-- **Control.** If `s` sums the block alone and the missing leaf lies outside it, the other leaves give `β Δ`. -/
theorem cutSum {Λ : Type} (U : Finset Λ) (α : Λ) (out : α ∉ U) (v : Λ → K) (β : F) (Δ mₐ : K) : (mₐ + β • Δ - ∑ l ∈ U, v l) + ∑ l ∈ U, update v α 0 l - mₐ = β • Δ := by
  rw [sum_congr rfl fun l hl => update_of_ne (ne_of_mem_of_not_mem hl out) 0 v]; ring
/-- **Control.** If the places show beside the values, as when a verifier joins late, a test passes for certain on the image of the noise, and with chance at most `|F|^|T|/|F|^|O|` on a uniform vector. -/
theorem lateJoin [Fintype F] (C : Batch.Code F) (h : C.H) (α : C.Places) : let E (u : C.O → F) := ∃ β, C.map h (C.noise α β) = u
    chance (C.given True h α) E = 1 ∧ chance (C.given False h α) E ≤ Fintype.card F ^ Fintype.card C.T / Fintype.card F ^ Fintype.card C.O := by
  refine ⟨?_, (chance_le (by finiteness) ((show _ = _ by simp [Batch.Code.given]).trans_le (mean_unif_set (Set.range fun β => C.map h (C.noise α β))
    (Fintype.card F ^ Fintype.card C.T) ?_))).trans_eq (by simp)⟩
  · rw [chance_eq, Batch.Code.given, if_pos trivial, mean_map, mean_congr _ fun β _ => ind_pos ⟨β, rfl⟩, mean_const]; rfl
  · rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun]
    exact_mod_cast Nat.pow_le_pow_left (Fintype.card_le_of_injective _ Units.val_injective) _

section Chains
open Chain
variable {W : Type} [AddCommGroup W] [Fintype W]
/-- One check on each key in turn, and one test of the value 0 after the first answer `o`. -/
def scan {ok : Set W → Prop} {A : Set W} (h : ok A) (o : Prop) : List (Fin 6) → Prog (Call ok 6) (fun _ => Prop) Unit
  | [] => .ret ()
  | r :: l => .ask (.check r A h) fun a => if a ↔ o then .ask (.test r 0) fun _ => .ret () else scan h o l
theorem scan_hits {ok : Set W → Prop} {A : Set W} (h : ok A) (o stops : Prop) (sure : ∀ w, (w ∈ A ↔ o) ↔ w = 0) (goes : ∀ w, w ≠ 0 → ¬ (stops ∧ w ∉ A)) (big : 15 < Fintype.card W) :
    (scan h o (List.finRange 6)).Calls tests 1 ∧ 5 * (1 : ℕ) / (Fintype.card W : ℝ) < hits stops (scan h o (List.finRange 6)) := by
  have calls (l) : (scan h o l).Calls tests 1 := by
    induction l with
    | nil => trivial
    | cons r l ih => exact ⟨zero_le_one, fun a => by beta_reduce; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, ih]⟩
  have wins (k : Fin 6 → W) (l : List (Fin 6)) : ∀ c : Fin 6 → ℕ, l.Nodup → (∀ r ∈ l, c r = 0) →
      ind (∃ r ∈ l, k r = 0) ≤ mean (lawWith (host stops k) (scan h o l) (False, c, False)) fun x => ind x.2.2.2 := by
    induction l with
    | nil => intros; simp
    | cons r l ih =>
      intro c nd free
      simp only [scan, lawWith, host, free r (by simp), false_or, show ¬ 2 ≤ 0 by norm_num, if_false, mean_bind, mean_pure', sure]
      by_cases z : k r = 0
      · simp [z, lawWith, host, ind_le_one]
      · rw [if_neg z, eq_false (goes _ z)]
        refine le_trans (ind_mono (p' := ∃ r ∈ l, k r = 0) fun ⟨t, ht, e⟩ => ⟨t, (List.mem_cons.1 ht).resolve_left fun d => z (d ▸ e), e⟩) (ih _ nd.of_cons fun t ht => ?_)
        rw [update_of_ne (by rintro rfl; exact nd.notMem ht)]; exact free t (by simp [ht])
  refine ⟨calls _, lt_of_lt_of_le ?_ ((chance_some 6 {(0 : W)}).trans ?_)⟩
  · have k : (15 : ℝ) < Fintype.card W := by exact_mod_cast big
    have p : (0 : ℝ) < (Fintype.card W : ℝ)⁻¹ := by positivity
    have : 15 * (Fintype.card W : ℝ)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; exact k
    rw [div_eq_mul_inv, card_singleton, Nat.cast_one, one_div]
    generalize (Fintype.card W : ℝ)⁻¹ = x at p this
    norm_num [Nat.choose]; nlinarith
  · rw [hits, chance_eq, chance_eq, mean_bind]
    exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun k _ =>
      (ind_mono (p := ∃ r, k r ∈ ({0} : Finset W)) fun ⟨r, e⟩ => ⟨r, List.mem_finRange r, mem_singleton.1 e⟩).trans (wins k _ 0 (List.nodup_finRange _) fun _ _ => rfl))
/-- **Controls.** On six runs one test hits with a chance above `5/|W|` if a failed check does not end the chain, and also if checks may name any set. -/
theorem chainRules (big : 15 < Fintype.card W) : (∃ adv : Prog (Call (W := W) Affine 6) (fun _ => Prop) Unit, adv.Calls tests 1 ∧ 5 * (1 : ℕ) / (Fintype.card W : ℝ) < hits False adv) ∧
    ∃ adv : Prog (Call (W := W) (fun _ => True) 6) (fun _ => Prop) Unit, adv.Calls tests 1 ∧ 5 * (1 : ℕ) / (Fintype.card W : ℝ) < hits True adv :=
  ⟨⟨_, scan_hits (A := {0}) (by rintro _ rfl _ rfl _ rfl; simp) True False (by simp) (by simp) big⟩,
    ⟨_, scan_hits (A := {0}ᶜ) trivial False True (by simp) (by simp) big⟩⟩
/-- **A test can hit.** On one run, a check on a subgroup `A` and then a test of 0 after a pass, or of `w` after a failure, hit with chance `2/|W|` for `w ∉ A`. -/
theorem twoValues (A : AddSubgroup W) (w : W) (out : w ∉ A) : ∃ adv : Prog (Call (W := W) Affine 1) (fun _ => Prop) Unit, adv.Calls tests 1 ∧ hits True adv = 2 / Fintype.card W := by
  refine ⟨.ask (.check 0 A fun x hx y hy z hz => A.add_mem (A.sub_mem hx hy) hz) fun a => .ask (.test 0 (if a then 0 else w)) fun _ => .ret (),
    ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  have e (x : W) : ind (x = if x ∈ A then 0 else w) = ind (x = 0) + ind (x = w) := by
    by_cases h : x ∈ A
    · rw [if_pos h, ind_neg fun c : x = w => out (c ▸ h), add_zero]
    · rw [if_neg h, ind_neg fun c : x = 0 => h (c ▸ A.zero_mem), zero_add]
  rw [hits, chance_eq, mean_bind]
  simp only [lawWith, host, Pi.zero_apply, false_or, show ¬ 2 ≤ 0 by norm_num, if_false, mean_bind, mean_pure', mean_pure, SetLike.mem_coe, e]
  have m : mean (unif (Fin 1 → W)) (fun a => ind (a 0 = 0) + ind (a 0 = w)) = mean (unif W) fun x => ind (x = 0) + ind (x = w) := by
    convert mean_apply (0 : Fin 1) fun x => ind (x = 0) + ind (x = w)
  rw [m, mean_add, mean_ind_eq, mean_ind_eq, unif_apply, unif_apply, ← two_mul]
  simp [div_eq_mul_inv]
end Chains

open Batch Batch.Code in
/-- **An honest batch ends**, and its outputs meet the keys: a verifier with the leaves `v` commits to its own value, and `m + u Δ` is the image of `v` for certain. -/
theorem honestBatch [Fintype F] [Fintype K] (e : Module.Basis (Fin 5) F K) (C : Code F) (Δ : K) (kₐ : C.T → K) (k : C.T → Fin 5 → K) (v : C.T → C.Λ → K) :
    let A : C.Verifier K := ⟨C.H, C.H × (C.T → F), C.H × (C.T → K), pure, fun _ => Δ, fun _ => kₐ, fun _ => k, fun h d => pure (h, d), fun _ t _ => v t,
      fun τ t => kₐ t + τ.2 t • Δ - ∑ l, v t l, fun τ χ x => pure (τ.1, fun t => ∑ l, χ t l * v t l - ∑ b, e b * (k t b + x t b • Δ)), fun ρ => some ρ.2,
      fun ρ u m => pure (∀ o, m o + u o • Δ = C.map ρ.1 (fun t l => v t l) o), fun _ _ => pure False⟩
    chance (A.real e) id = 1 := by
  intro A
  have fit (t) (a : C.Λ) (x : K) : patched (v t) a (x - (x - ∑ l, v t l)) = v t := by
    rw [patched, sub_sub_cancel, ← sum_erase_add univ (v t) (mem_univ a), add_sub_cancel_left, update_eq_self]
  have one (h d χ x) (α : C.Places) (β) : ends e (A := A) ⟨h, d, (h, d), χ, x, (h, fun t => ∑ l, χ t l * v t l - ∑ b, e b * (k t b + x t b • Δ)), h⟩ α β = 1 := by
    have f (t) (a : C.used t) : Verifier.Seen.fit (A := A) ⟨h, d, (h, d), χ, x, (h, fun t => ∑ l, χ t l * v t l - ∑ b, e b * (k t b + x t b • Δ)), h⟩ t a = fun l : C.used t => v t l :=
      funext fun l => congrFun (fit t a _) l
    simp only [ends, Verifier.Seen.test, f]
    rw [if_pos rfl]
    exact (mean_pure' ..).trans (ind_pos fun o => sub_add_cancel ..)
  rw [chance_id, real_eq]
  simp only [Verifier.seen, A, mean_bind', mean_pure']
  simp only [funext (one _ _ _ _ _), mean_const, ENNReal.toReal_one]

end Glaze.Vole.Witness
