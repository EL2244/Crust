import JointTest.Quantum.Statement
import JointTest.Quantum.Proof.Pass
import JointTest.Proof.Near
import JointTest.Proof.Fails
/-! # The two bounds on the game on attempts, from the adversary's gains -/
noncomputable section
namespace JointTest.Quantum.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
section One
variable {F : Signer} {C : Caps} (A : Forger F) {v : Gains}
/-- The price of fresh values for a signer whose steps make `w` calls. -/
def price (v : Gains) (C : Caps) (w m : ℕ) : ℝ :=
  let c := ((C.m + 2) * w + 7) * (m + 2); max (v.freshE 1 c C.Q C.ε) 0 + 2 * |v.freshX 1 c C.Q C.ε| + |v.freshX 1 c C.Q C.ε| ^ 2
theorem price_nonneg (w m : ℕ) : 0 ≤ price v C w m := by
  unfold price; have := le_max_right (v.freshE 1 (((C.m + 2) * w + 7) * (m + 2)) C.Q C.ε) 0; positivity
theorem pr_le_one (p : P Prop) : Pr p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
/-- At one good key, the game that opens every attempt lies under a line in the game beside the simulator. -/
theorem one_key {good : Key → Prop} {Φ : ℝ → ℝ} {k : Key} {w m : ℕ} {c d : ℝ} (hF : F.key = .pure k) (hk : good k)
    (fresh : Fresh F C good) (close : Close F C good Φ) (hε : 0 ≤ C.ε) (light : Light F w) (gains : v.Bounds Sum.isLeft fun _ : Unit => A)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) m) (hc : 0 ≤ c) (hd : 0 ≤ d) (line : ∀ x, 0 ≤ x → Φ x ≤ c * x + d) :
    Pr (gameAll F C A) ≤ c * Pr (beside A k) + (d + price v C w m) := by
  have none : F.key.toOuterMeasure {k | ¬ good k} = 0 := by rw [← mean_ind, hF, mean_pure, ind_neg (not_not.2 hk)]
  have u := (unguarded F C good A fresh).1
  have near := le_of_near (halves F C (.pure k.2) A v m w hε light sends gains).1 (pr_le_one _) ENNReal.toReal_nonneg
  have h := lift_real (key := F.key) (good := good) (p := written F C A) (p₁ := beside A k) (p₂ := pure False) (p₃ := pure False)
    hc zero_le_one hd fun g => by
      have h := (close (fun ct => g (List.ofFn ct)) k (KeyOnly.around g F k.pub.pk A) hk).trans (line _ ENNReal.toReal_nonneg)
      rw [sim_eq] at h
      have e : fixed (V := fun _ => Out) g (beside A k) True = mean (simRun F A g k.pub) fun r => ind (wins g k.pub.pk r.1 r.2.2) := by
        simp only [JointTest.Proof.beside, fixed_bind, bind_true, fixed_accepts (fixed_read g _), PMF.pure_bind, fixed_pure, pure_true]; rfl
      rw [fixed_written, fixed_false, add_zero, add_zero, none, add_zero, hF, mean_pure, e, ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_toReal (mean_ind_ne_top (simRun F A g k.pub) _), ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) hd]
      exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..))).ge.trans (ENNReal.ofReal_le_ofReal h)
  rw [KeyOnly.spoilt, none] at u
  rw [pr_false, none] at h
  simp only [ENNReal.toReal_zero] at u h
  unfold price
  linarith
/-- For one secret and a uniform matrix, a win beside the simulator is a key-only forgery or a collision. -/
theorem beside_le (s : Pair) {w m : ℕ} (light : Light F w) (gains : v.Bounds Sum.isLeft fun _ : Unit => A)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) m) :
    mean (Common.unif (Rho × Mat)) (fun a => law (beside A (a, s)) (fun _ => none) True) ≤
      mean (Common.unif (Rho × Mat)) (fun a => law (toNma F A (a, image a.2 s) >>= fun r =>
        accepts call 55 (.of a (image a.2 s)) r.1 r.2) (fun _ => none) True) +
        .ofReal (max (v.collide 1 (m * (4 * w) + 3) (1 / 2 ^ 512)) 0 + 1 / 2 ^ 512) := by
  have h := (halves F ⟨0, 0, 0⟩ (.pure s) A v m w le_rfl light sends gains).2
  rw [← forging_eq] at h
  have e1 := mean_ideal s fun k => law (beside A k) (fun _ => none) True
  have e2 := mean_ideal s fun k => law (toNma F A k.pub >>= fun r => accepts call 55 k.pub.pk r.1 r.2) (fun _ => none) True
  refine e1.ge.trans (le_trans ?_ (add_le_add_left e2.le _))
  show law (simulated F (.pure s) A) _ True ≤ law (forging F (.pure s) A) _ True + _
  rw [← ENNReal.ofReal_toReal (law_top (simulated ..)), ← ENNReal.ofReal_toReal (law_top (forging ..)),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (add_nonneg (le_max_right ..) (by positivity))]
  exact ENNReal.ofReal_le_ofReal (h.trans ((add_assoc ..).le.trans (add_le_add_right (add_le_add_left (le_max_left ..) _) _)))
/-- An event on the last state of a signer. -/
theorem state_le {α : Type} {good : Key → Prop} (E : F.State → Prop) (k : Key) (fresh : Fresh F C good) (hk : good k) {w m : ℕ} (hε : 0 ≤ C.ε)
    (step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w) (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α)
    (gains : v.Bounds Sum.isLeft fun _ : Unit => A) (sends : Sends Sum.isLeft (fun _ : Unit => A) m) {b : ℝ≥0∞}
    (bound : ∀ ball (β : Type) (D : Prog F.Call (Shown F) β),
      mean (lawWith (detached F C ball k) D (F.start, 0)) (fun r => ind (E r.2.1)) ≤ b) :
    law (A.serve (hostAll F C k) (F.start, []) >>= fun r => pure (E r.2.1)) (fun _ => none) True ≤ b + .ofReal (price v C w m) := by
  let A' : Forger F := (fun _ => ([], ⟨[], 0, fun _ => false⟩)) <$> A
  let c : _root_.Quantum.Code Unit (Two (fun _ : Bytes => Out) F.Reply) α Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) :=
    ⟨Unit, fun _ => pure ((), ()), fun x s => (·, s) <$> call x, fun _ _ => pure ([], ⟨[], 0, fun _ => false⟩)⟩
  have run : c.run (fun _ => A) = fun _ => A' := funext fun _ => by
    simp only [_root_.Quantum.Code.run, c, pure_bind, A']
    generalize A = p
    induction p with
    | ret a => rfl
    | draw l g ih => exact congrArg _ (funext ih)
    | ask x g ih => exact congrArg _ (funext ih)
  have gains' := (pass_code (c := c) (a := Sum.isLeft) () (w := 0) (w' := 1) (Inv := fun _ => True) (Inv' := fun _ => True)
    (fun x s hx => .inr ⟨x, id, hx, rfl⟩)
    (steps_plain (fun _ => trivial) (fun x _ hx _ => ⟨by simp [hx], fun _ => trivial⟩) fun _ _ _ => trivial)
    (steps_plain (fun _ => trivial) (fun x _ hx _ => ⟨Bool.toNat_le _, fun _ => trivial⟩) fun _ _ _ => trivial) gains sends).1
  rw [zero_mul, under_id, run] at gains'
  have near := near_state (C := C) E k A' (N := m) hε step (fun _ => calls_map _ (sends ())) gains'
  have e {σ : Type} (h : (x : Bytes ⊕ F.Call) → F.State × σ → P (Two (fun _ => Out) F.Reply x × F.State × σ)) (s) :
      (A'.serve h s >>= fun r => pure (E r.2.1)) = A.serve h s >>= fun r => pure (E r.2.1) := by
    rw [serve_map, bind_map_left]
  rw [e, e] at near
  have one : law (A.serve (hostAll F C k) (F.start, []) >>= fun r => pure (E r.2.1)) (fun _ => none) True ≤
      law (A.serve (host F C k) (F.start, []) >>= fun r => pure (E r.2.1)) (fun _ => none) True + 0 :=
    law_le fun g => by rw [add_zero, KeyOnly.fixed_bind, KeyOnly.fixed_bind, run_same g fresh hk]
  have two : law (A.serve (writing F C k) (F.start, [], fun _ => none) >>= fun r => pure (E r.2.1)) (fun _ => none) True ≤ b :=
    law_le_const fun g => by
      simp only [KeyOnly.fixed_bind, fixed_writing, bind_true, KeyOnly.mean_map', fixed_pure, pure_true]
      exact bound _ _ _
  have le : _ ≤ ENNReal.toReal _ + price v C w m := le_of_near near (pr_le_one _) ENNReal.toReal_nonneg
  refine (one.trans (add_zero _).le).trans ((ENNReal.ofReal_toReal (law_top _)).ge.trans ((ENNReal.ofReal_le_ofReal le).trans ?_))
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (price_nonneg (v := v) (C := C) w m), ENNReal.ofReal_toReal (law_top _)]
  gcongr
end One
variable {T : Test} {α : Type} {A : T.Player α} {v : Gains} {m : ℕ}
theorem Gained.at (h : Gained A v m) (o) : (v.Bounds Sum.isLeft fun _ : Unit => A o) ∧ Sends Sum.isLeft (fun _ : Unit => A o) m :=
  ⟨bounds_at h.1 h.2 o, fun _ => h.2 o⟩
theorem Gained.over (h : Gained A v m) (t) : Gained (A.over t) v m := by
  refine ⟨bounds_via id (carry t) (fun x hx => ?_) (fun x hx => ?_) h.1 h.2, fun o => ?_⟩
  · rcases x with x | x
    exacts [⟨.inl x, id, rfl, (id_map _).symm⟩, nomatch hx]
  · rcases x with x | u | ⟨a, x⟩
    exacts [absurd rfl hx, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  · have := h.2 o
    show Law.Calls _ ((A o).via (carry t)) m
    generalize A o = p at this ⊢
    clear h
    induction p generalizing m with
    | ret a => trivial
    | draw l k ih => exact fun b hb => ih b (this b hb)
    | ask x k ih =>
      rcases x with x | u | ⟨a, x⟩
      exacts [⟨this.1, fun r => ih r (this.2 r)⟩, ⟨this.1, fun r => ih r (this.2 r)⟩, ⟨this.1, fun r => ih _ (this.2 _)⟩]
theorem forges_exact (T : Test) (good) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair)) (pass) (R : ℝ)
    (A : T.Player (Bytes × Sig)) (v : Gains) (m : ℕ) (meets : T.Meets good n) (hL : 0 < N.L)
    (hR : (deal.toOuterMeasure {d | pass d}).toReal * R = 1) (gains : Gained A v m) :
    T.forgery N (given deal pass) A ≤ spoilt (given deal pass) good + fresh v n N m + N.a * n.k ^ n.h * n.tail +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R *
      (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + clash v N m)) ^ (1 - 1 / n.α) := by
  have hk : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have p0 : 0 < (deal.toOuterMeasure {d | pass d}).toReal := ENNReal.toReal_nonneg.lt_of_ne fun z => by simp [← z] at hR
  have R0 : 0 < R := (mul_pos_iff_of_pos_left p0).1 (hR ▸ one_pos)
  have ratio : RatioLe (.ofReal R) (given deal pass) deal := by
    refine (ratioLe_given deal pass).mono (le_of_eq ?_)
    rw [eq_inv_of_mul_eq_one_right hR, ENNReal.ofReal_inv_of_pos p0, ENNReal.ofReal_toReal (event_ne_top _ _)]
  set e : ℝ := clash v N m
  set x := keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) with hx
  have e0 : 0 < e := add_pos_of_nonneg_of_pos (le_max_right ..) (by positivity)
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  obtain ⟨-, -, c, D, hc, hD, line, touch⟩ := tangent (stages_ok N meets hL) (y := R * (x + e)) (by positivity)
  let u := Common.unif (Rho × Mat)
  let F (d : T.Known × Pair) (key : PMF Key) := T.signer d.1 (T.seen d.1) N key
  let G (a : Rho × Mat) (d : T.Known × Pair) := law (gameAll (F d (.pure (a, d.2))) (caps n N) (A (T.seen d.1))) (fun _ => none) True
  let S (a : Rho × Mat) (d : T.Known × Pair) := law (beside (F := T.bare (T.seen d.1) N) (A (T.seen d.1)) (a, d.2)) (fun _ => none) True
  let X (a : Rho × Mat) (d : T.Known × Pair) := law (T.forger N A (T.seen d.1) (a, image a.2 d.2) >>= fun r =>
    accepts call 55 (.of a (image a.2 d.2)) r.1 r.2) (fun _ => none) True
  have f0 : 0 ≤ fresh v n N m := price_nonneg (v := v) (C := caps n N) (own N) m
  have e1 : T.forgery N (given deal pass) A = (mean u fun a => mean (given deal pass) (G a)).toReal := by
    refine congrArg ENNReal.toReal (mean_congr u fun a _ => mean_congr _ fun d _ => ?_)
    refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe (PMF.pure_bind (a, d.2) _)) True).symm
    show law ((Prog.serve _ _ _ >>= _) >>= _) _ True = law (Prog.serve _ _ _ >>= _) _ True
    rw [hostAll_eq T N _ _ _ (.pure (a, d.2)) _ 0 (n.k / 2 ^ 6000)]
    refine (congrArg (law · _ True) (Law.bind_assoc ..)).trans ?_
    simp only [F, true_and]
    rfl
  have e2 : x = (mean u fun a => mean deal (X a)).toReal :=
    congrArg ENNReal.toReal (mean_congr u fun a _ => mean_map deal (fun d => (T.seen d.1, d.2)) _)
  have one (a d) (h : good d.1 (a, d.2)) : G a d ≤ .ofReal c * S a d + .ofReal (D + fresh v n N m) := by
    have := one_key (F := F d (.pure (a, d.2))) (A (T.seen d.1)) rfl h (JointTest.Proof.fresh N meets _ _ _) (close N meets hL _ _)
      (div_nonneg hk (pow_nonneg zero_le_two _)) (light N _ _ _) (Gained.at gains _).1 (Gained.at gains _).2 hc hD line
    rw [beside_eq] at this
    rw [← ENNReal.ofReal_toReal (a := G a d) (law_top _), ← ENNReal.ofReal_toReal (a := S a d) (law_top _), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (mul_nonneg hc ENNReal.toReal_nonneg) (add_nonneg hD f0)]
    exact ENNReal.ofReal_le_ofReal this
  have two (d) : mean u (S · d) ≤ mean u (X · d) + .ofReal e :=
    beside_le (F := T.bare (T.seen d.1) N) (A (T.seen d.1)) d.2 (light_bare T N d.1 _) (Gained.at gains _).1 (Gained.at gains _).2
  have := average u (G := G) (X := X) hc (add_nonneg hD f0) R0.le e0.le (fun _ _ => PMF.coe_le_one ..) (fun _ _ => PMF.coe_le_one ..)
    ratio one two
  rw [← e1, ← e2] at this
  simp only [stages, chain, Real.rpow_one, add_zero] at touch
  rw [mul_assoc _ R, spoilt]
  linarith
theorem forges : Forges := by
  intro T t s good n N deal pass R A v m meets s0 near hL hR gains
  refine (forgery_over t N _ A).trans ((forges_exact (T.retilt t) good n N deal pass R (A.over t) v m meets hL hR (Gained.over gains t)).trans ?_)
  have le : keyOnly (deal.map fun d => (T.seen d.1, d.2)) ((T.retilt t).forger N (A.over t)) ≤
      keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + N.a * s :=
    (Within.pr (.draw _ fun a => .draw _ fun d => (forger_over s0 near N A _ _).before _)).2
  have x0 : 0 ≤ keyOnly (deal.map fun d => (T.seen d.1, d.2)) ((T.retilt t).forger N (A.over t)) := ENNReal.toReal_nonneg
  obtain ⟨hk, hZ, hα, hM, -⟩ := meets.ranges
  have hf := one_le_loopFactor meets hL
  have R0 : 0 ≤ R := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})) (not_le.1 c).le
    linarith
  have : 0 ≤ 1 - 1 / n.α := sub_nonneg.2 ((div_le_one (by linarith)).2 hα.le)
  have : 0 ≤ clash v N m := add_nonneg (le_max_right ..) (by positivity)
  have p : 0 ≤ loopFactor n N.L ^ N.a * R := by positivity
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg p (add_nonneg x0 this))
    (mul_le_mul_of_nonneg_left (add_le_add_left le _) p) ‹_›) (by positivity)) _
theorem fails : Fails := by
  intro T good n N deal α A v m ε meets gains hε fails
  have hk : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have pos : 0 ≤ fresh v n N m := price_nonneg (v := v) (C := caps n N) (own N) m
  rw [add_assoc]
  refine reaches_le (by positivity) fun κ k h => ?_
  refine (state_le (F := T.signer κ (T.seen κ) N (pure k)) (C := caps n N) (fun s => ∃ a z, s.1 a = some z ∧ z.FailedAtPick) k
    (JointTest.Proof.fresh N meets _ _ _) h (div_nonneg hk (by positivity)) (light N _ _ _).step _ (Gained.at gains _).1 (Gained.at gains _).2
    fun ball β D => detached_le meets h _ _ ball _ (real_pick meets h ball (fails κ k h)) D).trans ?_
  rw [ENNReal.ofReal_add pos (by positivity), add_comm, mul_assoc (N.a : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg N.a),
    ENNReal.ofReal_natCast]
  exact le_rfl
end JointTest.Quantum.Proof
