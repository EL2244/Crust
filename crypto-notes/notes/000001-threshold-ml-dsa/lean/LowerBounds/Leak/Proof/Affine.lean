import LowerBounds.Leak.Statement.Affine
import LowerBounds.Leak.Proof.Fork
import LowerBounds.Leak.Proof.Average
/-! # Short witnesses, and the two reductions to MSIS -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
attribute [local irreducible] Ball
variable {n : ℕ}

/-- The residue has a representative of size at most `b`. -/
def Small (b : ℕ) (x : Fq) : Prop := ∃ e : ℤ, |e| ≤ b ∧ (e : Fq) = x
theorem Small.sub {a b : ℕ} {x y : Fq} : Small a x → Small b y → Small (a + b) (x - y)
  | ⟨e, h, he⟩, ⟨f, h', hf⟩ => ⟨e - f, (abs_sub _ _).trans (by push_cast; linarith), by push_cast; rw [he, hf]⟩
theorem Small.mono {a b : ℕ} {x : Fq} (h : a ≤ b) : Small a x → Small b x
  | ⟨e, h', he⟩ => ⟨e, h'.trans (by exact_mod_cast h), he⟩
theorem size_centred_le {b : ℕ} {v : Vec n Fq} : size (centred v) ≤ b ↔ ∀ i, Small b (v i) := by
  refine ⟨fun h i => ⟨(v i).valMinAbs, (abs_le_size (centred v) i).trans (by exact_mod_cast h), by simp⟩,
    fun h => Finset.sup_le fun i _ => ?_⟩
  obtain ⟨e, h1, h2⟩ := h i
  have := ZMod.natAbs_min_of_le_div_two q (v i).valMinAbs e (by simp [h2]) (ZMod.natAbs_valMinAbs_le _)
  have h3 : (e.natAbs : ℤ) ≤ b := by rwa [← Int.abs_eq_natAbs]
  change (v i).valMinAbs.natAbs ≤ b
  omega
theorem small_modq {v : Vec n ℤ} {b : ℕ} (h : size v ≤ b) (i : Fin (n * 256)) : Small b (modq v i) :=
  ⟨v i, (abs_le_size v i).trans (by exact_mod_cast h), rfl⟩

theorem useHint_val (h : Bool) (r : Fq) : ((useHint h r).val : ℤ) =
    (if h then (if 0 < (decompose r).2 then (decompose r).1 + 1 else (decompose r).1 - 1) else (decompose r).1) % 16 := by
  have : useHint h r = ((if h then (if 0 < (decompose r).2 then (decompose r).1 + 1 else (decompose r).1 - 1)
      else (decompose r).1 : ℤ) : ZMod 16) := by
    (rewrite [useHint_fun]; beta_reduce); dsimp only; split_ifs <;> simp
  rw [this, ZMod.val_intCast]; rfl

theorem small_slack (h : Bool) (r : Fq) : Small 523777 (r - 523776 * (useHint h r).val) := by
  have h1 := useHint_val h r
  have hr : r.val < 8380417 := ZMod.val_lt r
  have h2 : ∃ k : ℤ, |(r.val : ℤ) - 523776 * (useHint h r).val + k * 8380417| ≤ 523777 := by
    generalize ((useHint h r).val : ℤ) = w at h1
    have : |(r.val : ℤ) - 523776 * w + 0 * 8380417| ≤ 523777 ∨ |(r.val : ℤ) - 523776 * w + 1 * 8380417| ≤ 523777 ∨
        |(r.val : ℤ) - 523776 * w + -1 * 8380417| ≤ 523777 := by
      simp only [abs_le]
      simp only [decompose_form, modpm, q] at h1
      split_ifs at h1 <;> simp only [] at * <;> omega
    rcases this with a | a | a <;> exact ⟨_, a⟩
  obtain ⟨k, hk⟩ := h2
  refine ⟨_, hk, ?_⟩
  have : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  push_cast at this ⊢
  rw [this]; simp

theorem useHint_ne (r : Fq) : useHint true r ≠ useHint false r := fun h => by
  have h1 := useHint_val true r
  have h2 := useHint_val false r
  rw [h, h2] at h1
  simp only [if_true, Bool.false_eq_true, if_false] at h1
  split_ifs at h1 <;> omega

theorem shortWitness : ShortWitness := by
  intro A t1 w1 c r hv
  refine ⟨size_centred_le.2 fun i => ?_, fun h hh => funext fun i => ?_⟩
  · have := small_slack (r.2 i) ((A.app r.1 - scale c (scaleUp t1)) i)
    rwa [hv.2 i] at this
  · have h1 := (hh.2 i).trans (hv.2 i).symm
    dsimp only at h1
    cases a : h i <;> cases b : r.2 i <;> rw [a, b] at h1
    · exact absurd h1.symm (useHint_ne _)
    · exact absurd h1 (useHint_ne _)

/-! ## Linear algebra -/

theorem ringMul_sub (a : Fin 256 → Fq) (v w : Vec n Fq) (j : Fin n) (k : Fin 256) :
    ringMul a (v - w) j k = ringMul a v j k - ringMul a w j k := by
  simp [ringMul, mul_sub, sum_sub_distrib]
theorem app_sub (A : Mat) (v w : Vec 5 Fq) : A.app (v - w) = A.app v - A.app w := by
  funext i; simp [Mat.app, ringMul_sub, sum_sub_distrib]
theorem scale_sub (c : Poly) (v w : Vec n Fq) : scale c (v - w) = scale c v - scale c w := by
  funext i; simp [scale, ringMul_sub]
theorem modq_scale (c : Poly) (v : Vec n ℤ) : modq (scale c v) = scale c (modq v) := by
  funext i; simp [modq, scale, ringMul, apply_ite (Int.cast : ℤ → Fq)]
theorem modq_lift (v : Vec n Fq) : modq (centred v) = v := by funext i; simp [modq, centred]

/-- Products of ring elements commute. -/
theorem ringMul_scale (a c : Poly) (v : Vec n ℤ) (j : Fin n) (k : Fin 256) :
    ringMul a (scale c v) j k = ∑ e, c e * ∑ f, a f * coef v j (ix k - ix e - ix f) := by
  simp only [ringMul_eq, coef_scale, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by rw [sub_right_comm]; ring

/-- The product `A v` over the integers. -/
def appInt (A : Fin 6 → Fin 5 → Poly) (v : Vec 5 ℤ) : Vec 6 ℤ := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
theorem coef_appInt (A : Fin 6 → Fin 5 → Poly) (v : Vec 5 ℤ) (r : Fin 6) (k : ZMod 512) :
    coef (appInt A v) r k = ∑ j, ∑ f, A r j f * coef v j (k - ix f) := by
  have h1 : ∀ {n : ℕ} (j : Fin n), (finProdFinEquiv (j, place k) : Fin (n * 256)).divNat = j :=
    fun j => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, place k))
  have h2 : ∀ {n : ℕ} (j : Fin n), (finProdFinEquiv (j, place k) : Fin (n * 256)).modNat = place k :=
    fun j => congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, place k))
  rw [coef, appInt, h1, h2, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← coef_scale, coef, scale, h1, h2]; simp
theorem app_scale (A : Mat) (c : Poly) (v : Vec 5 ℤ) : A.app (scale c (modq v)) = scale c (A.app (modq v)) := by
  let B : Fin 6 → Fin 5 → Poly := fun r j k => (A r j k).valMinAbs
  have h : ∀ w : Vec 5 ℤ, A.app (modq w) = modq (appInt B w) := fun w => by
    funext i; simp [Mat.app, appInt, modq, ringMul, B, apply_ite (Int.cast : ℤ → Fq)]
  rw [← modq_scale, h, h, ← modq_scale]
  congr 1; funext i
  rw [scale_eq, appInt]
  simp only [ringMul_scale, coef_appInt, mul_sum]
  exact sum_comm

theorem small_scale {τ S : ℕ} {c : Poly} (hc : c ∈ Ball τ) {v : Vec n ℤ} (hv : size v ≤ S) (i : Fin (n * 256)) :
    Small (τ * S) (scale c (modq v) i) := by
  refine ⟨scale c v i, ?_, congrFun (modq_scale c v) i⟩
  have := abs_lin_le hc (a := fun e => coef v i.divNat (ix i.modNat - ix e)) fun e => abs_coef_real hv _ _
  rw [scale_eq]
  simp only [lin] at this
  exact_mod_cast this

theorem candidate_kernel (A : Mat) {z z' : Vec 5 Fq} (h : z ≠ z') :
    candidate A z z' ≠ 0 ∧ A.app (candidate A z z').1 + (candidate A z z').2 = 0 :=
  ⟨fun x => h (sub_eq_zero.1 (congrArg Prod.fst x)), add_neg_cancel _⟩

theorem oneSecret : OneSecret := by
  intro A s s' S1 S2 h a a' b b'
  by_cases e : modq s.1 = modq s'.1
  · exact Or.inl ⟨e, by simpa [Common.image, e] using h⟩
  · refine Or.inr ⟨(candidate_kernel A e).1, (candidate_kernel A e).2, size_centred_le.2 fun i => ?_,
      size_centred_le.2 fun i => ?_⟩
    · rw [two_mul]; exact (small_modq a i).sub (small_modq a' i)
    · have : (candidate A (modq s.1) (modq s'.1)).2 = modq s.2 - modq s'.2 := by
        simp only [candidate, app_sub]; unfold Common.image at h; linear_combination -h
      rw [this, two_mul]; exact (small_modq b i).sub (small_modq b' i)

/-- Two valid responses under one `w₁`, each less `c s₁`, differ by a short kernel vector. -/
theorem two_short {A : Mat} {t1 w1} {c c' : Poly} {r r' : Response} (h : Valid A t1 w1 c r) (h' : Valid A t1 w1 c' r')
    {u u' : Vec 5 Fq} {d d' : Vec 6 Fq} {b1 b2 : ℕ} (e : A.app u - A.app u' + (d - d') = scale c (scaleUp t1) - scale c' (scaleUp t1))
    (hu : ∀ i, Small b1 (u i - u' i)) (hd : ∀ i, Small b2 (d' i - d i)) :
    size (centred (candidate A (r.1 - u) (r'.1 - u')).1) ≤ 1048182 + b1 ∧
      size (centred (candidate A (r.1 - u) (r'.1 - u')).2) ≤ 1047554 + b2 := by
  refine ⟨size_centred_le.2 fun i => ?_, size_centred_le.2 fun i => ?_⟩
  · have := ((size_centred_le.1 (Nat.le_sub_one_of_lt h.1) i).sub (size_centred_le.1 (Nat.le_sub_one_of_lt h'.1) i)).sub (hu i)
    convert this using 1
    simp only [candidate, Pi.sub_apply]; ring
  · have := ((size_centred_le.1 (shortWitness _ _ _ _ _ h').1 i).sub
      (size_centred_le.1 (shortWitness _ _ _ _ _ h).1 i)).sub (b := b2) (y := d i - d' i) (by
        obtain ⟨x, h1, h2⟩ := hd i
        exact ⟨-x, by rwa [abs_neg], by push_cast; rw [h2]; ring⟩)
    convert this using 1
    have := congrFun e i
    simp only [candidate, slack, app_sub, Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at this ⊢
    linear_combination this

theorem oneResponse : OneResponse := by
  intro W G P ν
  obtain ⟨f, hf⟩ := fork (G := ((Rho × Mat) × G) × Poly) (fun g => P.finish g.1.2 g.2)
    (fun g o => ∃ r, o = some r ∧ Valid g.1.1.2 (P.t1 g.1.2) (P.w1 g.1.2) g.2 r) fun _ o => zOf o
  refine ⟨fun a g c => f ((a, g), c), ?_⟩
  have h := hf ((before W P.start).bind fun g => ν.map fun c => (g, c))
  unfold Session.strays World.msis65 World.msis World.Pr Env.Pr Env.law Session.twice
  refine sq_toReal_le (le_trans (le_of_eq ?_) h) ?_ (PMF.coe_le_one _ _)
  · congr 1
    simp only [apply_true, before, mean_bind, mean_map, mean_pure, lawWith_bind, lawWith_sample, lawWith_pure]
    congr 1; funext s; congr 1; funext a; congr 1; funext g; congr 1; funext c; congr 1; funext o
    cases o <;> simp [zOf]
  · simp only [apply_true, before, mean_bind, mean_map, mean_pure, lawWith_bind, lawWith_sample, lawWith_pure]
    iterate 6 refine mean_mono _ fun _ _ => ?_
    refine ind_mono ?_
    rintro ⟨⟨r, rfl, hr⟩, ⟨r', rfl, hr'⟩, hne⟩
    have h1 := candidate_kernel (‹(Rho × Mat) × W.env.σ›).1.2 hne
    have h2 := two_short hr hr' (u := 0) (u' := 0) (d := 0) (d' := 0) (b1 := 0) (b2 := 0) (by simp)
      (fun _ => ⟨0, by simp, by simp⟩) fun _ => ⟨0, by simp, by simp⟩
    simp only [sub_zero] at h2
    exact ⟨h1.1, h1.2, h2⟩

theorem oneNonce : OneNonce := by
  intro W G P ν τ S1 S2 key hν hk
  obtain ⟨f, hf⟩ := fork (G := (Rho × Mat) × G) (fun g => ν.bind fun c => (P.finish g.2 c).map fun o => (c, o))
    (fun g o => Common.image g.1.2 (key g.2) = scaleUp (P.t1 g.2) ∧
      ∃ r, o.2 = some r ∧ Valid g.1.2 (P.t1 g.2) (P.w1 g.2) o.1 r)
    fun g o => zOf o.2 - scale o.1 (modq (key g.2).1)
  refine ⟨fun a g => f (a, g), ?_⟩
  have h := hf (before W P.start)
  unfold World.msis World.Pr Env.Pr Env.law Session.twoChallenges
  refine sq_toReal_le (le_trans (le_of_eq ?_) h) ?_ (PMF.coe_le_one _ _)
  · congr 1
    simp only [apply_true, before, mean_bind, mean_map, mean_pure, lawWith_bind, lawWith_sample, lawWith_pure]
    congr 1; funext s; congr 1; funext a; congr 1; funext g; congr 1; funext c; congr 1; funext o
    cases o <;> simp [zOf, sub_eq_iff_eq_add, and_assoc]
  · simp only [apply_true, before, mean_bind, mean_map, mean_pure, lawWith_bind, lawWith_sample, lawWith_pure]
    refine mean_mono _ fun _ _ => mean_mono _ fun a _ => mean_mono _ fun g _ => mean_mono _ fun c hc =>
      mean_mono _ fun _ _ => mean_mono _ fun c' hc' => mean_mono _ fun _ _ => ind_mono ?_
    rintro ⟨⟨hi, r, rfl, hr⟩, ⟨-, r', rfl, hr'⟩, hne⟩
    have h1 := candidate_kernel a.1.2 hne
    have h2 := two_short hr hr' (u := scale c (modq (key g.1).1)) (u' := scale c' (modq (key g.1).1))
      (d := scale c (modq (key g.1).2)) (d' := scale c' (modq (key g.1).2)) (b1 := 2 * τ * S1) (b2 := 2 * τ * S2)
      (by
        have e : a.1.2.app (modq (key g.1).1) = scaleUp (P.t1 g.1) - modq (key g.1).2 := eq_sub_of_add_eq hi
        rw [app_scale, app_scale, e, scale_sub, scale_sub]; abel)
      (fun i => ((small_scale (hν c hc) (hk _).1 i).sub (small_scale (hν c' hc') (hk _).1 i)).mono (le_of_eq (by ring)))
      fun i => ((small_scale (hν c' hc') (hk _).2 i).sub (small_scale (hν c hc) (hk _).2 i)).mono (le_of_eq (by ring))
    exact ⟨h1.1, h1.2, h2⟩

theorem wholeKey : WholeKey := by
  intro A s hA hs
  have : Common.image A s - modq s.2 = A.app (modq s.1) := by simp [Common.image]
  rw [solve, this, Function.leftInverse_invFun hA]
  funext i
  have h := abs_le.1 ((abs_le_size s.1 i).trans (show (size s.1 : ℤ) ≤ ((q - 1) / 2 : ℕ) by exact_mod_cast hs))
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  simp only [q, Set.mem_Ioc] at h ⊢
  omega

end LowerBounds.Leak
