import Ml87.Glaze.Game.Proof.Untested.Apart
import Ml87.Glaze.Game.Proof.Untested.NarrowSteer
import Ml87.Glaze.Game.Proof.Untested.PoolSteps
import Ml87.Glaze.Game.Proof.Untested.Join
import Ml87.Glaze.Game.Proof.Signing.Freshens
import Ml87.Glaze.Game.Proof.Signing.Count
-- A copy of `Glaze.Game.Proof.Untested.Differs` at the constants of ML-DSA-87.
/-! # Steering at two sums of cells finds two different challenges -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest JointTest.Proof Glaze.Game.Run Real Narrow Signing.Fresh
open Finset hiding image
open scoped ENNReal
attribute [local irreducible] sampleInBall
namespace Differs

/-- A run leaves the table as it is at the points that it does not call. -/
theorem ro_only {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {ok : Z → Prop} (p : Prog Z V α) (hp : Only ok p) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, ∀ z, ¬ ok z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact fun _ _ => rfl
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) T r hr
  | ask x k ih =>
    intro r hr z hz
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [ih a.1 (hp.2 _) a.2 r hr z hz, (mem_ro ν ha).1, update_of_ne (show z ≠ x from fun e => hz (e ▸ hp.1))]
variable {Γ : Setting} (sz : ℕ) (k : Public) (mu : Bytes)
theorem finds (x : Pad 11) : mean (freshly (Γ.rules sz) k x) (fun p => ind (p ≠ none)) = .ofReal steers := by
  have e (y o : Fin 64 → Out) : ind (Signing.pickFrom (Γ.rules sz) k y o x ≠ none) = ind ¬ ∀ j, ¬ Fit (sampleInBall (o j)) :=
    ind_congr (not_congr (Option.map_eq_none_iff.trans (pick_none _ k)))
  have m : mean (freshly (Γ.rules sz) k x) (fun p => ind (p ≠ none)) = mean (Common.unif (Fin 64 → Out)) fun y =>
      mean (Common.unif (Fin 64 → Out)) fun o => ind (Signing.pickFrom (Γ.rules sz) k y o x ≠ none) := by
    simp only [freshly, mean_bind', mean_pure']; rfl
  simp only [m, e, mean_const]
  rw [Signing.mean_not, unif_pi, Signing.mean_all _ fun o => ¬ Fit (sampleInBall o), missed_eq, steers,
    ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.2 admissible_mem.2) _), ENNReal.ofReal_one, ENNReal.ofReal_pow (sub_nonneg.2 admissible_mem.2)]
theorem hits (x : Pad 11) (c : Chal) : mean (freshly (Γ.rules sz) k x) (fun p => ind (∃ b ∈ p, c = b.c)) ≤ 64 * (1 / 2 ^ 256 + 1 / 2 ^ 300) := by
  simp only [freshly, mean_bind', mean_pure']
  refine mean_le _ fun y _ => (mean_ind_mono _ (E' := fun o => ∃ j, sampleInBall (o j) = c) fun o _ h => ?_).trans
    ((union_le _ _ (ε := 1 / 2 ^ 256 + 1 / 2 ^ 300) fun j => ?_).trans_eq (by rw [Nat.card_fin]; rfl))
  · obtain ⟨b, hb, e⟩ := h
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact ⟨j, e.symm⟩
  · rw [mean_unif_place j fun o : Out => ind (sampleInBall o = c), ← ballLaw_apply]
    exact ballLaw_le c
/-- Both picks exist and differ. -/
def Two (p p' : Option Pick) : Prop := ∃ a ∈ p, ∃ b ∈ p', a.c ≠ b.c
theorem fresh_two (x x' : Pad 11) : .ofReal steers * .ofReal steers ≤
    mean (freshly (Γ.rules sz) k x) (fun p => mean (freshly (Γ.rules sz) k x') fun p' => ind (Two p p')) + 64 * (1 / 2 ^ 256 + 1 / 2 ^ 300) := by
  nth_rewrite 1 [← finds (Γ := Γ) sz k x]
  rw [← mean_mul_const, ← mean_add_const]
  refine mean_mono _ fun p _ => ?_
  cases p with
  | none => rw [ind_neg (not_not.2 rfl), zero_mul]; exact zero_le
  | some a =>
    rw [ind_pos (Option.some_ne_none a), one_mul, ← finds (Γ := Γ) sz k x']
    refine le_trans ?_ (add_le_add le_rfl (hits (Γ := Γ) sz k x' a.c))
    rw [← mean_add]
    refine mean_mono _ fun p' _ => (ind_mono fun h => ?_).trans (ind_or_le ..)
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 h
    exact (Classical.em (a.c = b.c)).symm.imp (⟨a, rfl, b, rfl, ·⟩) (⟨b, rfl, ·⟩)
theorem steer_two {x x' : Pad 11} {T : Tab (Hashes Γ)} (size : T.size ≤ (2 : ℕ)) (new : ¬ Known T (Γ.rules sz) k mu x) (new' : ¬ Known T (Γ.rules sz) k mu x')
    (apart : ∀ j j', (Γ.rules sz).high k x j ≠ (Γ.rules sz).high k x' j') :
    mean (freshly (Γ.rules sz) k x) (fun p => mean (freshly (Γ.rules sz) k x') fun p' => ind (Two p p')) ≤
      mean (lawWith (ro (laws Γ)) (steerAt sz k mu x) T) (fun r => mean (lawWith (ro (laws Γ)) (steerAt sz k mu x') r.2) fun r' => ind (Two r.1 r'.1)) +
        2 * ((256 : ℕ) * 2⁻¹ ^ 378) := by
  refine (Signing.Fresh.steer (μ := laws Γ) (n := 256) (fun _ => rfl) T (Γ.rules sz) k mu x new ((add_le_add_left size _).trans (by norm_num)) _
    fun _ => mean_ind_le_one ..).trans ?_
  rw [two_mul, ← add_assoc]
  refine add_le_add_left ?_ _
  rw [← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  let ok (z : Bytes ⊕ Ora Γ) : Prop := (∃ j, z = .inl (mu ++ w1Encode ((Γ.rules sz).high k x j))) ∨ ∃ s : Dig, z = .inl (List.ofFn s)
  have only : Only ok (steerAt sz k mu x) := only_bind (OnePool.only_each' fun j => ⟨.inl ⟨j, rfl⟩, fun _ => trivial⟩) fun y =>
    only_bind (OnePool.only_each' fun j => ⟨.inr ⟨_, rfl⟩, fun _ => trivial⟩) fun _ => trivial
  refine Signing.Fresh.steer (μ := laws Γ) (n := 256) (fun _ => rfl) r.2 (Γ.rules sz) k mu x' (fun ⟨j, h⟩ => new' ⟨j, ?_⟩)
    ((add_le_add_left ((ro_table_grows _ (steerAt_calls sz k mu x).law (fun _ => rfl) T r hr).trans (add_le_add_left size _)) _).trans (by norm_num))
    (fun p' => ind (Two r.1 p')) fun _ => ind_le_one _
  rwa [ro_only _ _ only T r hr _ ?_] at h
  rintro (⟨i, e⟩ | ⟨s, e⟩)
  · exact apart i j (w1Encode_injective (List.append_cancel_left (Sum.inl_injective e))).symm
  · have := congrArg List.length (Sum.inl_injective e)
    rw [List.length_ofFn, List.length_append, length_w1Encode] at this
    omega
theorem sums_two {δ : Pad 11} (hδ : ∀ i, (δ i).val = 1024) {T : Tab (Hashes Γ)} (size : T.size ≤ (2 : ℕ)) (flat : ¬ Apart.Folds k.1.2) : .ofReal steers * .ofReal steers ≤
    mean (Common.unif (Pad 11)) (fun x => mean (lawWith (ro (laws Γ)) (steerAt sz k mu x) T) fun r =>
      mean (lawWith (ro (laws Γ)) (steerAt sz k mu (x + δ)) r.2) fun r' => ind (Two r.1 r'.1)) +
    (2 * ((256 : ℕ) * 2⁻¹ ^ 378) + 64 * (1 / 2 ^ 256 + 1 / 2 ^ 300) + ((2 : ℕ) * (1 / 2 ^ 8000) + (2 : ℕ) * (1 / 2 ^ 8000))) := by
  have one : ENNReal.ofReal steers * .ofReal steers ≤ 1 := mul_le_one' (ENNReal.ofReal_le_one.2 steers_mem.2) (ENNReal.ofReal_le_one.2 steers_mem.2)
  have late : mean (Common.unif (Pad 11)) (fun x => ind (Known T (Γ.rules sz) k mu (x + δ))) ≤ (2 : ℕ) * (1 / 2 ^ 8000) :=
    (mean_unif_equiv (Equiv.addRight δ) fun x => ind (Known T (Γ.rules sz) k mu x)).trans_le (known_rare T _ k mu size)
  rw [← add_assoc, ← mean_const (Common.unif (Pad 11)) (.ofReal steers * _), ← mean_add_const]
  refine (mean_le_add_bad _ (B := fun x => Known T (Γ.rules sz) k mu x ∨ Known T (Γ.rules sz) k mu (x + δ)) (fun _ => one) fun x _ h => ?_).trans
    (add_le_add le_rfl ((mean_ind_or_le ..).trans (add_le_add (known_rare T _ k mu size) late)))
  rw [← add_assoc]
  exact (fresh_two sz k x _).trans (add_le_add (steer_two sz k mu size (not_or.1 h).1 (not_or.1 h).2 (Apart.apart _ k flat hδ x)) le_rfl)
set_option exponentiation.threshold 500 in
theorem figure : (2 * ((256 : ℕ) * 2⁻¹ ^ 378) + 64 * (1 / 2 ^ 256 + 1 / 2 ^ 300) + ((2 : ℕ) * (1 / 2 ^ 8000) + (2 : ℕ) * (1 / 2 ^ 8000)) +
    1 / 2 ^ 2000 : ℝ≥0∞) ≤ .ofReal (2⁻¹ ^ 200) := by
  have h {n : ℕ} (h : 225 ≤ n) : (1 / 2 ^ n : ℝ≥0∞) ≤ 2⁻¹ ^ 225 := by
    rw [one_div, ENNReal.inv_pow]; exact pow_le_pow_of_le_one zero_le (by simp) h
  have h' : (2⁻¹ ^ 378 : ℝ≥0∞) ≤ 2⁻¹ ^ 225 := pow_le_pow_of_le_one zero_le (by simp) (by norm_num)
  calc _ ≤ (2 * ((256 : ℕ) * 2⁻¹ ^ 225) + 64 * (2⁻¹ ^ 225 + 2⁻¹ ^ 225) + ((2 : ℕ) * 2⁻¹ ^ 225 + (2 : ℕ) * 2⁻¹ ^ 225) + 2⁻¹ ^ 225 : ℝ≥0∞) := by
        gcongr <;> first | exact h' | exact h (by norm_num)
    _ = 645 * 2⁻¹ ^ 225 := by push_cast; ring
    _ ≤ 2 ^ 25 * 2⁻¹ ^ (25 + 200) := by gcongr; norm_num
    _ = _ := by rw [halves, Join.half_pow]
theorem off_bad {α : Type} (p : PMF α) {s ε δ : ℝ≥0∞} {G : α → ℝ≥0∞} {B : α → Prop} (one : s ≤ 1) (h : ∀ a, ¬ B a → s ≤ G a + ε)
    (few : mean p (fun a => ind (B a)) ≤ δ) : s ≤ mean p G + (ε + δ) := by
  rw [← mean_const p s, ← add_assoc, ← mean_add_const]
  exact (mean_le_add_bad _ (fun _ => one) fun a _ => h a).trans (add_le_add le_rfl few)
theorem folds_rare : mean (Common.unif (Rho × Mat)) (fun a => ind (Apart.Folds a.2)) ≤ 1 / 2 ^ 2000 := by
  rw [mean_unif_prod]; exact mean_le _ fun _ _ => Apart.folds_rare
/-- The two picks, after the digest of the message. -/
def both (sz : ℕ) (k : Public) (M : Bytes) (δ : Pad 11) : ℝ≥0∞ := mean (lawWith (ro (laws Γ)) (digest (world Γ).hash k.pk M) fun _ => none) fun r =>
  mean (Common.unif (Pad 11)) fun x => mean (lawWith (ro (laws Γ)) (steerAt sz k r.1 x) r.2) fun u =>
    mean (lawWith (ro (laws Γ)) (steerAt sz k r.1 (x + δ)) u.2) fun v => ind (Two u.1 v.1)
theorem law_differs (P : Probe Γ) (δ) : (world Γ).env.law (P.differs δ) True =
    mean (Common.unif (Rho × Mat)) fun a => mean (given (deal Γ.ρ) Γ.Δ.pass) fun d => both (Γ := Γ) #P.S (a, image a.2 d.secret) P.M δ := by
  rw [← mean_ind_true]
  simp only [mean_world, Probe.differs]
  iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 2 refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun _ => ?_))
  exact mean_lawWith_pure ..
theorem le_both (M : Bytes) {δ : Pad 11} (hδ : ∀ i, (δ i).val = 1024) (flat : ¬ Apart.Folds k.1.2) : .ofReal steers * .ofReal steers ≤ both (Γ := Γ) sz k M δ +
    (2 * ((256 : ℕ) * 2⁻¹ ^ 378) + 64 * (1 / 2 ^ 256 + 1 / 2 ^ 300) + ((2 : ℕ) * (1 / 2 ^ 8000) + (2 : ℕ) * (1 / 2 ^ 8000))) := by
  rw [both, ← mean_add_const]
  refine le_mean _ fun r hr => sums_two sz k r.1 hδ (T := r.2) ?_ flat
  have := ro_table_grows _ (Prog.Calls.digest (k := 1) (fun _ => .call_one _) k.pk M).law (fun _ => rfl) _ r hr
  rwa [size_empty, zero_add] at this
theorem le_law (P : Probe Γ) {δ : Pad 11} (hδ : ∀ i, (δ i).val = 1024) :
    .ofReal steers * .ofReal steers ≤ (world Γ).env.law (P.differs δ) True + .ofReal (2⁻¹ ^ 200) := by
  refine le_trans ?_ (add_le_add (law_differs P δ).ge figure)
  refine off_bad _ (mul_le_one' (ENNReal.ofReal_le_one.2 steers_mem.2) (ENNReal.ofReal_le_one.2 steers_mem.2)) (fun a flat => ?_) folds_rare
  exact le_of_le_of_eq (le_mean _ fun d _ => le_both #P.S (a, image a.2 d.secret) P.M hδ flat) (mean_add_const ..)
end Differs
open Differs

theorem differs' : Differs := fun Γ P => by
  have key (E : Env (world Γ).Q (world Γ).R) (p) (h : .ofReal steers * .ofReal steers ≤ E.law p True + .ofReal (2⁻¹ ^ 200)) :
      steers ^ 2 - 2⁻¹ ^ 200 ≤ E.Pr p := by
    have := toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal steers_mem.1, ← sq, ← sub_le_iff_le_add] at this
  exact key _ _ (le_law P fun _ => rfl)

theorem reuseFinds_of (shows : ReuseShows) : ReuseFinds := by
  intro Γ Qa Qs P r row fits one haar sound κ M
  refine le_trans ?_ (shows Γ Qa Qs P (fun _ => 1024) r row fits one haar sound).1
  have e : exp (-(Γ.ρ.level / 1000) : ℝ) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have e0 := exp_pos (-(Γ.ρ.level / 1000) : ℝ)
  have := mul_le_mul_of_nonneg_left (differs' Γ P) (show 0 ≤ 0.18 * exp (-(Γ.ρ.level / 1000) : ℝ) by positivity)
  have t : (2⁻¹ : ℝ) ^ 200 ≤ 2⁻¹ ^ 100 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have t0 : (0 : ℝ) ≤ 2⁻¹ ^ 200 := by positivity
  have u := mul_le_mul_of_nonneg_right e t0
  have key {E s D a b c : ℝ} (h : 0.18 * E * (s - a) ≤ 0.18 * E * D) (u : E * a ≤ 1 * a) (t : a ≤ b) (t0 : 0 ≤ a) :
      0.18 * E * s - 2 * b - c ≤ 0.18 * E * D - b - c := by linarith
  rw [show (2⁻¹ : ℝ) ^ 99 = 2 * 2⁻¹ ^ 100 by norm_num]
  exact key this u t t0

end Glaze.Game.Untested.Proof
