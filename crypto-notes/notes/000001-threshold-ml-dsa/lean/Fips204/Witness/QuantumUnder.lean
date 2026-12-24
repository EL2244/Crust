import Fips204.Witness.Quantum
import Fips204.Proof.LatticesQuantumSize
import Fips204.Proof.Typical
import Common.Tools.ChallengeLaw
/-! # The bound on quantum forgers can lie under 1 -/
noncomputable section
namespace Fips204.Witness
open Common Common.Ladder Classical Solver Finset Function
open scoped ENNReal

/-- The forger that asks nothing and hands in an empty signature. -/
def idle : RealAttacker := ⟨slot, fun z => if z = (0, 0, ()) then 1 else 0, fun _ => .ret ([], [])⟩
/-- For some G, at the bounds (256, 481, 336, 1,000), this forger meets the premises of FromLatticesQuantum, and the larger of
the two bounds, with all three solvers in it, lies under 7/10. The figure comes from a coarse count for SelfTargetMSIS. -/
def UnderOne : Prop := ∃ G, ∀ full, let b : Bound := ⟨256, 481, 336, 1000⟩; let W := world G b
  Counts idle 1 0 0 0 0 ∧ quantumBound G b 0 0 0 0 (W.mlwe65 (curry (circuit (mlwe 1000) False 4 full idle).shadow) +
    W.stmsis65 (curry (circuit (stmsis 1000) ([], 0, 0) 3 full idle).shadow) +
    W.msis65 (circuit (msis 1000) 0 3 full idle).shadow) < 7 / 10

namespace Under
/-! ## A challenge and its negative rarely both fit -/
theorem short_mass : mean (unif Fq) (fun x => ind (x.valMinAbs.natAbs ≤ 1448962)) ≤ 2897925 / 8380417 := by
  have c : {x : Fq | x.valMinAbs.natAbs ≤ 1448962}.encard ≤ (2897925 : ℕ) := by
    have sub : {x : Fq | x.valMinAbs.natAbs ≤ 1448962} ⊆
        (fun k : Fin 2897925 => ((k.val : ℤ) - 1448962 : ℤ) : Fin 2897925 → Fq) '' Set.univ := by
      intro x hx
      replace hx : x.valMinAbs.natAbs ≤ 1448962 := hx
      refine ⟨⟨(x.valMinAbs + 1448962).toNat, by omega⟩, trivial, ?_⟩
      have : (((x.valMinAbs + 1448962).toNat : ℤ) - 1448962) = x.valMinAbs := by omega
      exact (congrArg (Int.cast : ℤ → Fq) this).trans (ZMod.coe_valMinAbs x)
    refine (Set.encard_le_encard sub).trans ((Set.encard_image_le _ _).trans ?_)
    simp [Set.encard_univ]
  refine (mean_ind_mem_le (unif Fq) (ε := (8380417 : ℝ≥0∞)⁻¹) (fun a => ?_) _ 2897925 c).trans (le_of_eq ?_)
  · simp [PMF.uniformOfFintype_apply, ZMod.card, q]
  · rw [div_eq_mul_inv]; norm_num
/-- The vector 2 c t is short. -/
def Both (t : Vec 6 Fq) (c : Fin 256 → ℤ) : Prop := size (centred (scale c t + scale c t)) ≤ 1448962
attribute [local irreducible] Ball in
theorem both_mass {c : Fin 256 → ℤ} (hc : c ∈ Ball) : mean (unif (Vec 6 Fq)) (fun t => ind (Both t c)) ≤ 2897925 / 8380417 := by
  obtain ⟨k, hk⟩ : ∃ k, c k = 1 ∨ c k = -1 := by
    rw [Ball, mem_filter, Fintype.mem_piFinset] at hc
    obtain ⟨k, hk⟩ := card_pos.1 (hc.2 ▸ (by norm_num : 0 < 49))
    have h := hc.1 k
    simp only [mem_insert, mem_singleton] at h
    exact ⟨k, by have := (mem_filter.1 hk).2; omega⟩
  let i : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), (0 : Fin 256))
  let p : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), k)
  have one (u : Fq) : scale c (Pi.single i u : Vec 6 Fq) p = c k * u := by
    have d : p.divNat = 0 ∧ p.modNat = k := Prod.mk.inj (finProdFinEquiv.symm_apply_apply ((0 : Fin 6), k))
    rw [scale, d.1, d.2, ringMul, sum_eq_single 0 (fun e _ ne => by
      rw [Pi.single_eq_of_ne fun x => ne (Prod.mk.inj (finProdFinEquiv.injective x)).2, mul_zero]) (by simp),
      if_pos (Fin.zero_le _), sub_zero, Pi.single_eq_same]
  rw [← mean_const (unif Fq) (mean _ _), mean_congr _ fun u _ =>
    (mean_unif_equiv (Equiv.addRight (Pi.single i u : Vec 6 Fq)) _).symm, mean_comm]
  refine mean_le _ fun t _ => le_trans (mean_mono _ fun u _ => ind_mono fun h => (Ladder.le_size _ p).trans h) ?_
  have ne : (2 * c k : Fq) ≠ 0 := by rcases hk with h | h <;> rw [h] <;> decide
  refine le_trans (le_of_eq ?_) ((mean_unif_equiv ((Equiv.mulLeft₀ _ ne).trans (.addLeft ((scale c t + scale c t) p)))
    fun x => ind (x.valMinAbs.natAbs ≤ 1448962)).trans_le short_mass)
  refine mean_congr _ fun u _ => congrArg (fun x : Fq => ind (x.valMinAbs.natAbs ≤ 1448962)) ?_
  rw [Equiv.coe_addRight, Ladder.scale_add]
  simp only [Pi.add_apply, one, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addLeft]
  ring
/-- The uniform distribution on the challenges. -/
abbrev even := PMF.uniformOfFinset Ball Ball_nonempty
attribute [local irreducible] Ball in
theorem even_neg (c : Fin 256 → ℤ) : even (-c) = even c := by
  have m (c : Fin 256 → ℤ) (hc : c ∈ Ball) : -c ∈ Ball := by
    rw [Ball, mem_filter, Fintype.mem_piFinset] at hc ⊢
    refine ⟨fun k => ?_, by simpa using hc.2⟩
    have h := hc.1 k
    simp only [mem_insert, mem_singleton, Pi.neg_apply] at h ⊢
    omega
  by_cases h : c ∈ Ball
  · rw [PMF.uniformOfFinset_apply_of_mem _ h, PMF.uniformOfFinset_apply_of_mem _ (m c h)]
  · rw [PMF.uniformOfFinset_apply_of_notMem _ h, PMF.uniformOfFinset_apply_of_notMem _ fun h' => h (neg_neg c ▸ m _ h')]
attribute [local irreducible] Ball in
theorem mem_even {c : Fin 256 → ℤ} (h : c ∈ even.support) : c ∈ Ball := (PMF.mem_support_uniformOfFinset_iff Ball_nonempty c).1 h
attribute [local irreducible] Ball Both in
theorem both_mean : mean (unif (Vec 6 Fq)) (fun t => mean even fun c => ind (Both t c)) ≤ 2897925 / 8380417 := by
  rw [mean_comm]
  refine mean_le _ fun c hc => ?_
  exact both_mass (mem_even hc)
theorem half (a u t : Vec 6 Fq) : mean (unif Out) (fun o => ind (size (centred (a - (u - scale (Common.sampleInBall o) t))) ≤ 724481)) ≤
    2⁻¹ * (1 + mean even fun c => ind (Both t c)) + 1 / 2 ^ 400 := by
  let g (c : Fin 256 → ℤ) := ind (size (centred (a - (u - scale c t))) ≤ 724481)
  have e : mean (unif Out) (fun o => g (Common.sampleInBall o)) = mean ballLaw g := by rw [ballLaw, mean_map']
  have s : mean even (fun c => g (-c)) = mean even g := by
    rw [mean, mean, ← (Equiv.neg _).tsum_eq fun c => even c * g c]
    exact tsum_congr fun c => by rw [Equiv.neg_apply, even_neg]
  have two : 2 * mean even g ≤ 1 + mean even fun c => ind (Both t c) := by
    rw [two_mul]
    nth_rewrite 1 [← s]
    rw [← mean_add, add_comm 1, ← mean_add_const]
    refine mean_mono _ fun c _ => ?_
    by_cases h : size (centred (a - (u - scale (-c) t))) ≤ 724481 ∧ size (centred (a - (u - scale c t))) ≤ 724481
    · rw [ind_pos (p := Both t c) ?_]
      · exact add_le_add (ind_le_one _) (ind_le_one _)
      · have := (Ladder.size_sub _ _).trans (add_le_add h.2 h.1)
        rwa [neg_scale, show a - (u - scale c t) - (a - (u - -scale c t)) = scale c t + scale c t by ring] at this
    · rcases not_and_or.1 h with h | h
      · exact (add_le_add (ind_neg h).le (ind_le_one _)).trans (add_le_add_left zero_le _)
      · exact (add_le_add (ind_le_one _) (ind_neg h).le).trans ((add_comm _ _).le.trans (add_le_add_left zero_le _))
  refine e.le.trans ((mean_le_add_excess ballLaw even fun _ => ind_le_one _).trans (add_le_add ?_ ?_))
  · refine le_trans (le_of_eq ?_) (mul_le_mul_right two _)
    rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · rw [excess_comm]; exact excess_ballLaw

/-! ## The last call of the game meets a new point -/
section Random
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {T : (Env.random ν).σ} {z : Z}
theorem answer_keeps {r} (hr : r ∈ ((Env.random ν).answer z T).support) {z'} (h : z' ≠ z) : r.2 z' = T z' := by
  rcases random_answer ν hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  exact update_of_ne h ..
theorem answer_new (h : T z = none) (φ : V z → ℝ≥0∞) : mean ((Env.random ν).answer z T) (fun r => φ r.1) = mean (ν z) φ := by
  have e : (Env.random ν).answer z T = (ν z).map fun v => (v, update T z (some v)) := by
    show (match T z with | some v => PMF.pure (v, T) | none => (ν z).map fun v => (v, update T z (some v))) = _
    rw [h]; rfl
  rw [e]
  exact mean_map _ _ _
end Random
abbrev E := (World.romWith tails).env
abbrev hash := (World.romWith tails).hash
/-- No point of 48 bytes has been read. -/
def Off (T : E.σ) : Prop := ∀ x : Bytes, x.length = 48 → T (.inl x) = none
theorem step {x : Bytes} (hx : x.length ≠ 48) {T} (hT : Off T) {f : Out → (World.romWith tails).Prog Prop} {c : ℝ≥0∞}
    (h : ∀ o T', Off T' → win E.answer (f o) T' ≤ c) : win E.answer (hash x >>= f) T ≤ c := by
  rw [win_bind, show lawWith E.answer (hash x) T = E.answer (.inl x) T from Ladder.lawWith_call ..]
  exact mean_le _ fun r hr => h _ _ fun y hy =>
    (answer_keeps _ hr fun e => hx ((congrArg List.length (Sum.inl.inj e)).symm.trans hy)).trans (hT y hy)
theorem last {x : Bytes} (hx : x.length = 48) {T} (hT : Off T) (P : Out → Prop) :
    win E.answer (hash x >>= fun o => pure (P o)) T = mean (unif Out) fun o => ind (P o) := by
  rw [win_bind, show lawWith E.answer (hash x) T = E.answer (.inl x) T from Ladder.lawWith_call ..]
  exact (tsum_congr fun r => congrArg _ (win_pure ..)).trans (answer_new _ (z := Sum.inl x) (hT x hx) fun o => ind (P o))
variable (μ : PMF (Rho × Mat)) (s : Sig) (hs : s.ct = [])
include hs
theorem stmsis_le : let W : World := ⟨Bytes ⊕ Bytes, Solver.Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
    W.stmsis65 (toStmsis W true fun _ => pure ([], s)) ≤ 0.673 := by
  intro W
  have w (T : E.σ) (hT : Off T) : win E.answer (sample μ >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t => recompute hash (.of a t) [] s >>= fun y =>
      challengeOf hash y.1 y.2.1 >>= fun c => pure (y.1.length = 64 ∧ size (centred s.z) ≤ 724481 ∧
        size (centred ((fun k => (523776 * (y.2.1 k).val : Fq)) - (a.2.app s.z - scale c.2 t))) ≤ 724481)) T ≤
      2⁻¹ * (1 + 2897925 / 8380417) + 1 / 2 ^ 400 := by
    rw [win_sample_bind]
    refine mean_le _ fun a _ => ?_
    rw [win_sample_bind]
    refine le_trans (mean_mono _ (g' := fun t => 2⁻¹ * (1 + mean even fun c => ind (Both t c)) + 1 / 2 ^ 400) fun t _ => ?_) ?_
    · simp only [recompute_eq, digest_eq, challengeOf_eq, LawfulMonad.bind_assoc, pure_bind]
      refine step (by rw [encode_length]; omega) hT fun o₁ _ h₁ =>
        step (by rw [List.append_nil, take_length _ (by omega)]; omega) h₁ fun o₂ _ h₂ => step (by rw [hs]; decide) h₂ fun o₃ _ h₃ =>
        step (by rw [List.length_append, Ladder.w1Encode_length]; omega) h₃ fun o₄ _ h₄ => ?_
      rw [last (take_length _ (by omega)) h₄]
      exact (mean_mono _ fun _ _ => ind_mono fun h => h.2.2).trans (half ..)
    · rw [mean_add_const, mean_mul, mean_add, mean_const]
      exact add_le_add_left (mul_le_mul_right (add_le_add_right both_mean _) _) _
  have e : W.stmsis65 (toStmsis W true fun _ => pure ([], s)) = _ :=
    (congrArg E.Pr (by simp only [toStmsis, LawfulMonad.bind_assoc, pure_bind]; rfl)).trans (pr_eq E _)
  refine e.le.trans ((ENNReal.toReal_mono (by finiteness) (mean_le E.start fun T hT => w T fun _ _ =>
    congrFun ((PMF.mem_support_pure_iff _ _).1 hT) _)).trans ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  generalize (1 : ℝ) / 2 ^ 400 = x at this
  norm_num at this ⊢
  linarith
theorem mlwe_le : let W : World := ⟨Bytes ⊕ Bytes, Solver.Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
    W.mlwe65 (toMlwe W true 55 fun _ => pure ([], s)) ≤ 0 := by
  intro W
  refine sub_nonpos.2 (le_of_eq_of_le ?_ (pr_nonneg _ _))
  simp only [pr_eq]
  rw [ENNReal.tsum_eq_zero.2 fun T => by
    rw [win_eq_zero _ fun r hr => ?_, mul_zero]
    simp only [toMlwe, accepts_eq, pure_bind, mem_bind, mem_pure] at hr
    obtain ⟨_, -, _, -, _, -, _, -, o, -, rfl⟩ := hr
    exact fun h => absurd (congrArg List.length h.1.2) (by rw [hs, take_length _ (by omega)]; decide)]
  rfl
omit hs in
theorem msis_le (L : ℕ) : let W : World := ⟨Bytes ⊕ Bytes, Solver.Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
    W.msis65 (toMsisStrong tails Stock.key L fun _ => pure ([], s)) ≤ 0 := by
  intro W
  refine le_of_eq ?_
  simp only [World.msis65, World.msis, World.Pr, pr_eq]
  rw [ENNReal.tsum_eq_zero.2 fun T => by
    rw [win_eq_zero _ fun r hr => ?_, mul_zero]
    obtain ⟨a, -, hr⟩ := mem_bind.1 hr
    obtain ⟨x, hx, hr⟩ := mem_bind.1 hr
    obtain ⟨_, -, hx⟩ := mem_bind.1 hx
    obtain ⟨y, -, hx⟩ := mem_bind.1 (show x ∈ (lawWith _ (recompute _ _ _ _ >>= _) _).support from hx)
    rw [mem_pure.1 hr, mem_pure.1 hx]
    exact fun h => h.1 (by simp [Ladder.app_zero])]
  rfl
omit hs in
theorem covers {α β : Type} [Finite α] (f : α → β) : ∃ D : Finset β, ∀ a, f a ∈ D :=
  ⟨(Set.finite_range f).toFinset, fun a => (Set.Finite.mem_toFinset _).2 ⟨a, rfl⟩⟩
end Under

theorem underOne : UnderOne := by
  let b : Bound := ⟨256, 481, 336, 1000⟩
  obtain ⟨G, hG⟩ : ∃ G, irregular G b + matrixFails G b < 1 / 1000 := by
    by_contra! h
    obtain ⟨D, hD⟩ := Under.covers fun x : Rho × Fin 6 × Fin 5 => List.ofFn x.1 ++ integerToBytes x.2.2 1 ++ integerToBytes x.2.1 1
    have t := typicalExpand b D 1008 (by decide) (by decide) fun rho r hr s hs => hD (rho, ⟨r, hr⟩, ⟨s, hs⟩)
    have u := ENNReal.toReal_mono (by finiteness) ((le_mean _ fun G _ => ENNReal.ofReal_le_ofReal (h G)).trans t)
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (by finiteness) (by finiteness)] at u
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at u
    have : (1 : ℝ) / 2 ^ 395 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    generalize (1 : ℝ) / 2 ^ 395 = x at this u
    norm_num at this u
    linarith
  have c : Counts idle 1 0 0 0 0 := by
    refine ⟨⟨?_, fun _ => trivial⟩, fun _ => trivial⟩
    show ∑ z : slot.Basis, ‖if z = (0, 0, ()) then (1 : ℂ) else 0‖ ^ 2 = 1
    rw [Finset.sum_eq_single (0, 0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
  have hs : (decodeSig []).ct = [] := by
    unfold decodeSig; split
    · rw [if_neg (by decide)]
    · rfl
  refine ⟨G, fun full => ⟨c, ?_⟩⟩
  have key (μ : PMF (Rho × Mat)) : let W : World := ⟨Bytes ⊕ Bytes, Solver.Halves, (World.romWith tails).env, (World.romWith tails).hash, sample μ⟩
      W.mlwe65 (curry (circuit (mlwe 1000) False 4 full idle).shadow) +
      W.stmsis65 (curry (circuit (stmsis 1000) ([], 0, 0) 3 full idle).shadow) +
      W.msis65 (circuit (msis 1000) 0 3 full idle).shadow ≤ 0.673 := by
    intro W
    obtain ⟨⟨⟨-, s₁⟩, ⟨-, s₂⟩, -, s₃⟩, -⟩ := fromLatticesQuantum full G b 0 0 0 0 idle le_rfl (by decide) (by decide) c
    obtain ⟨e₁, e₂, e₃⟩ := own_code (L := 1000) μ (toIdealQ full idle).shadow
    obtain ⟨a₁, a₂, a₃, -⟩ := Quantum.Lifting.advantages.2.2.2 W (fun _ => true) (Quantum.Lifting.tabled_random _ _)
    have t₁ := a₁ Stock.key (toMlwe W true 55 fun _ => pure ([], decodeSig [])) (curry (circuit (mlwe 1000) False 4 full idle).shadow)
      fun a t τ g s h => (congrArg (lawWith g · s) (congrFun e₁ (a, t))).symm.trans (s₁ (a, t) τ g s h)
    have t₂ := a₂ 724481 724481 (toStmsis W true fun _ => pure ([], decodeSig []))
      (curry (circuit (stmsis 1000) ([], 0, 0) 3 full idle).shadow)
      fun a t τ g s h => (congrArg (lawWith g · s) (congrFun e₂ (a, t))).symm.trans (s₂ (a, t) τ g s h)
    have t₃ := a₃ 1048182 1047554 (toMsisStrong tails Stock.key 1000 fun _ => pure ([], decodeSig []))
      (circuit (msis 1000) 0 3 full idle).shadow
      fun a τ g s h => (congrArg (lawWith g · s) (congrFun e₃ a)).symm.trans (s₃ a τ g s h)
    have := add_le_add (add_le_add (t₁.ge.trans (Under.mlwe_le μ _ hs)) (t₂.ge.trans (Under.stmsis_le μ _ hs)))
      (t₃.ge.trans (Under.msis_le μ _ 1000))
    rwa [zero_add, add_zero] at this
  have size := ((Sizes.quantumBoundSize G b 0 0 0 0 0.673).1 (2 ^ 128) Sizes.admits.2.1 (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  refine ((Sizes.quantumBoundSize G b 0 0 0 0 _).2.1 _ (key (matrixLaw G b))).trans_lt (size.trans_lt ?_)
  norm_num
  linarith
end Fips204.Witness
