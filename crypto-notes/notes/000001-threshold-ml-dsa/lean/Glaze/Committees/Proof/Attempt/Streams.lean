import Glaze.Committees.Proof.Attempt.Frame
/-! # From exact scores to the streams of known groups, and the sampled laws near the exact ones -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Real
open Ogive hiding counted_le
open Finset hiding image
open scoped ENNReal
open Ogive.Three (Kind Errors hiddenSet)
open Rime.Constants (Good ec)
open AllLive (Filter)
variable {Γ : Setting} {τ : Test} {δ : Errors}

theorem counted_close (N : Near Γ τ δ) {A} (hA : Good A) {o} (ho : Filter (sampleInBall o)) {X} (hX : Γ.ρ.Passes X) :
    renyi (2 ^ 14) (Γ.D.counted A (sampleInBall o) X) (Γ.ρ.counted A (sampleInBall o) X) ≤ .ofReal (exp ((2 ^ 14 - 1) * (δ.nonce + δ.count))) := by
  rw [mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  refine (renyi_bind_le_mul (by norm_num) _ _ fun y hy => ?_).trans (mul_le_mul_left (N.draws.nonce A hA).2 _)
  obtain ⟨z, hz⟩ := N.draws.drawn hy
  exact (N.count.2 A z y o X hz ho hX).2
theorem counted_le {ρ : Row} {τ} (F : Fit ρ τ) {A} (hA : Good A) {o} (ho : Filter (sampleInBall o))
    {X} (hX : ρ.Passes X) : RatioLe (.ofReal ec) (ρ.counted A (sampleInBall o) X) ρ.single := fun n => by
  have c0 : (Fintype.card ρ.Value : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc _ = ∑ v, mean (ρ.exactNonce A) fun y => ind (ρ.value (image A y) = v) * ρ.exactCount y (sampleInBall o) X n := by
        rw [← mean_sum]
        exact (RimeCapped.bind_apply' ..).trans (mean_congr _ fun y _ => by simp [ind])
    _ ≤ ∑ _v : ρ.Value, .ofReal ec * (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ * ρ.single n := sum_le_sum fun v _ =>
        joints ρ A _ X v n F.wide F.grid hA F.B_pos (shorts ρ X o (lt_trans (by norm_num) F.wide) hX ho)
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm (ENNReal.ofReal ec), mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel c0 (ENNReal.natCast_ne_top _), one_mul]

theorem streams (F : Fit Γ.ρ τ) (N : Near Γ τ δ) {A} (r s) (k : Kind Γ) (o) (f : ℤ → ℝ≥0∞) (m : ℝ) (hA : Good A) (ck : Three.Checked (update r Γ.u s))
    (one : #(hiddenSet k.1) = 1) (ho : Filter (sampleInBall o)) (hf : ∀ n, f n ≤ .ofReal (2 ^ 200 * m)) (hm : mean (Γ.ρ.normalCount 2) f ≤ .ofReal m) :
    mean (coins Γ) (fun x => if Three.Sound A k.1 x then f (Three.knownCount A r k.1 x (sampleInBall o)) else 0) ≤ .ofReal (1.01 * m) := by
  obtain ⟨-, e, tr⟩ := Three.shapes Γ k
  have e : Three.hiddenSet k.1 = {Three.last k.1} := e.resolve_right fun u => by simp [u] at one
  generalize Three.last k.1 = l at e
  have hid (g) : Three.Hidden k.1 g ↔ g = l := by rw [← mem_singleton, ← e]; simp [Three.hiddenSet]
  obtain ⟨a, b, ab, cover⟩ : ∃ a b : Fin 3, a ≠ b ∧ ∀ g, g ≠ l ↔ g = a ∨ g = b :=
    (by decide : ∀ l : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ ∀ g, g ≠ l ↔ g = a ∨ g = b) l
  set c := sampleInBall o
  set X := Three.triple (update r Γ.u 0) k.1
  have pass (g) (h : g = a ∨ g = b) : Γ.ρ.Passes (X g) := by
    rw [show X g = _ from (tr r s).1 g (mt (hid g).1 ((cover g).2 h))]; exact ck k.1 k.2 g
  have split (x : Three.Known Γ) : (if Three.Sound A k.1 x then f (Three.knownCount A r k.1 x c) else 0) =
      if Γ.D.Fine A (x a) then (if Γ.D.Fine A (x b) then f (Γ.D.countOf A c (X a) (x a) + Γ.D.countOf A c (X b) (x b)) else 0) else 0 := by
    have s1 : Three.Sound A k.1 x ↔ Γ.D.Fine A (x a) ∧ Γ.D.Fine A (x b) := by
      simp only [Three.Sound, hid, ← ne_eq, cover, forall_eq_or_imp, forall_eq, Draws.Fine]
    have s2 : univ.filter (¬ Three.Hidden k.1 ·) = {a, b} := by ext g; simpa [hid] using cover g
    rw [← ite_and, s1, Three.knownCount, s2, sum_pair ab]; congr!
  refine (mean_congr _ fun x _ => split x).trans_le ((mean_each_two Γ.D.both ab fun u v => if Γ.D.Fine A u then (if Γ.D.Fine A v then
    f (Γ.D.countOf A c (X a) u + Γ.D.countOf A c (X b) v) else 0) else 0).trans_le ?_)
  let two (p : Pair → PMF ℤ) : PMF ℤ := (p (X a)).bind fun n => (p (X b)).map (n + ·)
  refine le_trans ?_ (mean_le_of_close (P := two (Γ.D.counted A c)) (Q := two (Γ.ρ.counted A c)) (l := 2 * (δ.nonce + δ.count)) ?_
    (by have := N.small; norm_num at this ⊢; linarith) hf ?_)
  · simp only [two, mean_bind, mean_map]
    refine le_trans (mean_mono _ fun u _ => ?_) (Γ.D.mean_both A c (X a) _)
    split_ifs
    · exact Γ.D.mean_both A c (X b) fun n => f (_ + n)
    · exact (mean_const ..).le
  · rw [two_mul, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    exact (renyi_bind_le_mul (by norm_num) _ _ fun n _ => (renyi_map (by norm_num) _ _ _).trans
      (counted_close N hA ho (pass b (.inr rfl)))).trans
      (mul_le_mul_left (counted_close N hA ho (pass a (.inl rfl))) _)
  · have e0 : 0 ≤ ec := zero_le_one.trans one_le_ec
    refine (((counted_le F hA ho (pass a (.inl rfl))).bind fun n _ =>
      (counted_le F hA ho (pass b (.inr rfl))).map (n + ·)).mean_le f).trans ?_
    rw [mean_bind, sq, ENNReal.ofReal_mul (mul_nonneg e0 e0), ENNReal.ofReal_mul e0]
    simp only [mean_map]
    exact mul_le_mul_right ((sums Γ.ρ f).2.1.ge.trans hm) _
theorem Near.count_nonneg (F : Fit Γ.ρ τ) (N : Near Γ τ δ) : 0 ≤ δ.count := by
  obtain ⟨o, ho⟩ := exists_filter
  obtain ⟨x, -, h⟩ := (N.draws.short 0).1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  exact (N.count.2 0 x y o 0 hy ho (passes_zero F.wide)).1
theorem opens_close (F : Fit Γ.ρ τ) (N : Near Γ τ δ) {A r s} (k : Kind Γ) (x c y) (ck : (Three.model Γ).check r s) (pk : Core.Picked Γ.ρ .three c)
    (hy : ∀ i ∈ hiddenSet k.1, y i ∈ (Γ.D.nonceLaw A).support) : Close (3 * δ.count) (opens (sampled Γ) A s r k x c y) (opens (exact Γ) A s r k x c y) := by
  have c0 := N.count_nonneg F
  refine ⟨by positivity, ?_⟩
  have a1 : (1 : ℝ) < 2 ^ 14 := by norm_num
  obtain ⟨o, rfl, ho⟩ := pk.filter
  dsimp only [sampled, exact, opens]
  split_ifs
  · refine (renyi_bind_left a1 _ _ _).trans ((renyi_each_pow a1 3 (r := .ofReal (exp ((2 ^ 14 - 1) * δ.count))) fun g => ?_).trans_eq ?_)
    · split_ifs with h
      · obtain ⟨z, hz⟩ := N.draws.drawn (hy g (mem_filter.2 ⟨mem_univ _, h⟩))
        exact (N.count.2 A z _ o _ hz ho (ck k.1 k.2 g)).2
      · rw [renyi_self a1]; exact ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
    · rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; congr 2; push_cast; ring
  · rw [renyi_self a1]; exact ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
end Glaze.Committees
