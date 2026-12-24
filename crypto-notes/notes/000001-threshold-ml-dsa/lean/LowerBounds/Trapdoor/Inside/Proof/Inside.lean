import LowerBounds.Trapdoor.Inside.Proof.Tagged
import LowerBounds.Trapdoor.Inside.Proof.Rect
/-! # The claim on hidden points

The run beside an extractor is written as one joint distribution of the public transcript, the signatures and the
extractor's output. Its mass is a product, so one decoder for each signer serves all extractors. Under one extractor the
transcript is as narrow as the inner proof and the places of the hidden points, and the count applies. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside
open Classical Function Common Asking
open scoped ENNReal
variable {Γ : Scheme} {u : ℕ} {X B α : Type} [Fintype B] [Nonempty B] {S : Asking Γ u X B} {j : Fin u}

theorem ex_free (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (G : α → ℝ≥0∞) :
    (ex (runs sk p l) fun r => G r.1) = ex (runs sk p []) fun r => G r.1 := by rw [runs_append sk p l, ex_map]

variable (F : Phase S.games) (μ : PMF F.T) (E : Extractor S.games j)
/-- The extractor's answer and its output, with the signer of `j` beside it. -/
def ans (k : Fin u → Γ.PK × Γ.SK) (x : X) (st : E.St) : PMF (B × E.St) := (runs (k j).2 (E.answer x st) []).map Prod.fst
def out (k : Fin u → Γ.PK × Γ.SK) (st : E.St) (o : Option S.Out) : PMF Γ.Sig :=
  (runs (k j).2 (E.finish st o) []).map Prod.fst
theorem ex_served (k : Fin u → Γ.PK × Γ.SK) (p : Calls X B α) (st : E.St) (l : Log Γ) (G : α × E.St → ℝ≥0∞) :
    (ex (runs (k j).2 (p.serve E.answer st) l) fun r => G r.1) = ex (lawWith (R := fun _ => B) (ans E k) p st) G := by
  induction p generalizing st l with
  | ret a => exact (congrArg (ex · _) (runs_ret _ (a, st) l)).trans ((ex_pure _ _).trans (ex_pure (a, st) G).symm)
  | draw q f ih =>
    exact (congrArg (ex · _) (runs_draw _ q (fun b => (f b).serve E.answer st) l)).trans ((ex_bind _ _ _).trans
      ((congrArg (ex q) (funext fun b => ih b st l)).trans (ex_bind _ _ _).symm))
  | ask x f ih =>
    refine (congrArg (ex · _) (runs_bind _ (E.answer x st) (fun r => (f r.1).serve E.answer r.2) l)).trans
      ((ex_bind _ _ _).trans ?_)
    refine (congrArg (ex _) (funext fun r : (B × E.St) × Log Γ => ih r.1.1 r.1.2 r.2)).trans ?_
    exact (ex_free _ _ l fun a : B × E.St => ex (lawWith (R := fun _ => B) (ans E k) (f a.1) a.2) G).trans
      ((ex_map _ Prod.fst fun a : B × E.St => ex (lawWith (R := fun _ => B) (ans E k) (f a.1) a.2) G).symm.trans
        (ex_bind _ _ _).symm)

/-- What is public: keys, set-up, output and calls. -/
abbrev Public (S : Asking Γ u X B) := S.games.View × Option S.Out × List (X × B)
/-- The public transcript, the signatures and the extractor's output. -/
def joint : PMF ((Public S × (Fin u → Option Γ.Sig)) × Γ.Sig) :=
  (keys Γ u).bind fun k => (E.first k).bind fun r => μ.bind fun g => (each u (S.games.signs (k, r.1.1))).bind fun σ =>
    (F.fold.step (r.1.1, g) (pub k) σ).bind fun t =>
      (lawWith (R := fun _ => B) (ans E k) (logged (F.fold.give (r.1.1, g) (pub k) t)) r.1.2).bind fun v =>
        (out E k v.2 v.1.1).map fun s => ((((k, r.1.1), v.1), σ), s)
theorem ex_joint (G : (Public S × (Fin u → Option Γ.Sig)) × Γ.Sig → ℝ≥0∞) : ex (joint F μ E) G =
    ex (keys Γ u) fun k => ex (E.first k) fun r => ex μ fun g => ex (each u (S.games.signs (k, r.1.1))) fun σ =>
      ex (F.fold.step (r.1.1, g) (pub k) σ) fun t =>
        ex (lawWith (R := fun _ => B) (ans E k) (logged (F.fold.give (r.1.1, g) (pub k) t)) r.1.2) fun v =>
          ex (out E k v.2 v.1.1) fun s => G ((((k, r.1.1), v.1), σ), s) := by
  simp only [joint, ex_bind, ex_map]
/-- The attacker's weight and the extractor's. -/
def mine (z : Public S) (σ₀ : Fin u → Option Γ.Sig) : ℝ≥0∞ :=
  ex μ fun g => ex (each u (S.games.signs z.1)) fun σ => ex (F.fold.step (z.1.2, g) (pub z.1.1) σ) fun t =>
    ind (σ = σ₀) * own (F.fold.give (z.1.2, g) (pub z.1.1) t) z.2
def theirs (z : Public S) (s : Γ.Sig) : ℝ≥0∞ := ex (keys Γ u) fun k => ex (E.first k) fun r =>
  ind ((k, r.1.1) = z.1) * host (ans E k) z.2.2 r.1.2 fun st => out E k st z.2.1 s
theorem joint_apply (z : Public S) (σ₀ : Fin u → Option Γ.Sig) (s : Γ.Sig) :
    joint F μ E ((z, σ₀), s) = mine F μ z σ₀ * theirs E z s := by
  rw [apply_eq_ind, ex_joint, theirs, ← ex_mul_left]
  refine congrArg (ex _) (funext fun k => ?_)
  rw [← ex_mul_left]
  refine congrArg (ex _) (funext fun r => ?_)
  by_cases e : (k, r.1.1) = z.1
  · obtain ⟨w, t₀⟩ := z
    obtain rfl : (k, r.1.1) = w := e
    rw [ind_pos rfl, one_mul, mine, ← ex_mul_right]
    refine congrArg (ex _) (funext fun g => ?_)
    rw [← ex_mul_right]
    refine congrArg (ex _) (funext fun σ => ?_)
    rw [← ex_mul_right]
    refine congrArg (ex _) (funext fun t => ?_)
    rw [mul_assoc, ← ex_product, ← ex_mul_left]
    refine congrArg (ex _) (funext fun v => ?_)
    by_cases a : σ = σ₀
    · by_cases b : v.1 = t₀
      · subst a b
        rw [ind_pos rfl, ind_pos rfl, one_mul, one_mul, apply_eq_ind]
        exact congrArg (ex _) (funext fun s' => congrArg ind (by simp))
      · rw [ind_neg b, zero_mul, mul_zero]
        exact (congrArg (ex _) (funext fun s' => ind_neg fun c => b (congrArg (·.1.1.2) c))).trans (ex_const _ 0)
    · rw [ind_neg a, zero_mul]
      exact (congrArg (ex _) (funext fun s' => ind_neg fun c => a (congrArg (·.1.2) c))).trans (ex_const _ 0)
  · have : ∀ v σ s', ind (((((k, r.1.1), v), σ), s') = ((z, σ₀), s)) = 0 := fun _ _ _ =>
      ind_neg fun c => e (congrArg (·.1.1.1) c)
    simp only [this, ex_const, ind_neg e, zero_mul, mul_zero]

theorem ex_transcript (A : S.games.Attacker) (G : Public S → ℝ≥0∞) : ex (transcript E A) G =
    ex (keys Γ u) fun k => ex (E.first k) fun r =>
      ex (lawWith (R := fun _ => B) (ans E k) (logged (A (k, r.1.1))) r.1.2) fun v => G ((k, r.1.1), v.1) := by
  have : transcript E A = distr (.draw (keys Γ u) fun k => (((E.start (pub k) (others k j)).bind fun a =>
      ((logged (A (k, a.1))).serve E.answer a.2).bind fun b => .ret ((k, a.1), b.1)).serve (Γ.oracle (k j).2) []).bind
      fun r => .ret r.1) := rfl
  rw [this, distr_draw, ex_bind]
  refine congrArg (ex _) (funext fun k => ?_)
  rw [distr_bind, ex_bind]; simp only [distr_ret, ex_pure]
  change ex (runs _ _ _) _ = _
  rw [runs_bind, ex_bind]
  refine congrArg (ex _) (funext fun r => ?_)
  rw [runs_bind, ex_bind]; simp only [runs_ret, ex_pure]
  exact ex_served E k _ _ _ fun v => G ((k, r.1.1), v.1)
variable {μ}
theorem transcript_eq (h : ∀ pp pks, F.run pp pks = sample μ) :
    transcript E (attacker F) = ((joint F μ E).map Prod.fst).map Prod.fst := by
  ext z
  rw [apply_eq_ind, apply_eq_ind, ex_transcript, ex_map, ex_map, ex_joint]
  refine congrArg (ex _) (funext fun k => congrArg (ex _) (funext fun r => ?_))
  rw [attacker_eq F h, ex_logged_draw]
  refine congrArg (ex _) (funext fun g => ?_)
  simp only [ex_const]
  exact (ex_logged_draw _ _ _ _ _).trans (F.fold.ex_trial (k, r.1.1, g) _)

/-- One if all signers signed and `s` is the signature of `j`. -/
def same (j : Fin u) (σ : Fin u → Option Γ.Sig) (s : Γ.Sig) : ℝ≥0∞ :=
  match allSome σ with
  | some a => ind (s = a j)
  | none => 0
theorem same_le_one (j : Fin u) (σ : Fin u → Option Γ.Sig) (s : Γ.Sig) : same j σ s ≤ 1 := by
  unfold same; split
  exacts [ind_le_one _, zero_le_one]
/-- The decoder with the extractor's state is right as often as the extractor's output is the signature. -/
theorem right_le (h : ∀ pp pks, F.run pp pks = sample μ) :
    1 - (F.extractor E).missWithState ≤ (ex (joint F μ E) fun x => same j x.1.2 x.2).toReal := by
  rw [Extractor.missWithState, ← toReal_false]
  refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => same_le_one ..) ?_
  rw [bind_apply_ex]; simp only [Merge.missTest_false]
  rw [Extractor.ex_planted, ex_joint]
  refine ex_mono _ fun k => (ex_first F E h k _).trans_le (ex_mono _ fun r => ex_mono _ fun g => ?_)
  refine (F.fold.ex_trial (k, r.1.1, g) _).trans_le (ex_mono _ fun σ => ?_)
  dsimp only
  unfold Merge.step same
  rcases allSome σ with _ | s
  · exact (ex_pure _ _).trans_le zero_le
  · refine (ex_map _ _ _).trans_le (le_of_le_of_eq (ex_mono _ fun y => le_of_eq ?_) (ex_map _ _ _).symm)
    refine (congrArg (· (s j)) ((F.extractor E).decode_eq r.1.2 (k, r.1.1, g) s y)).trans ?_
    refine ((apply_eq_ind _ _).trans (ex_map _ _ _)).trans ((congrArg (ex · _) (runs_bind _ _ _ _)).trans
      ((ex_bind _ _ _).trans ?_))
    refine (congrArg (ex _) (funext fun a : (Option S.Out × E.St) × Log Γ =>
      (ex_free _ _ a.2 fun s' => ind (s' = s j)).trans (ex_map _ Prod.fst fun s' => ind (s' = s j)).symm)).trans ?_
    exact (ex_served E k _ _ _ fun v => ex (out E k v.2 v.1) fun s' => ind (s' = s j)).trans
      (ex_logged _ _ _ fun o st => ex (out E k st o) fun s' => ind (s' = s j)).symm

/-! ## The count -/
variable [Fintype X] [Fintype S.Y] [Nonempty S.Y] (Q' : ℕ)
/-- The inner proof and the record, with a fixed value if a signer gave up. -/
def pick (w : S.games.View) (g : X → B) (σ : Fin u → Option Γ.Sig) : PMF (S.Y × Record X B) :=
  match allSome σ with
  | some s => (S.shielding Q').inner (w.2, g) (pub w.1) s
  | none => PMF.pure (Classical.arbitrary _, fun _ => none)
/-- The output and the calls of the outer prover on the proof `y`, with the points of the record `T` hidden. -/
def said (w : S.games.View) (st : E.St) (g : X → B) (y : S.Y) (T : Record X B) : PMF (Option S.Out × List (X × B)) :=
  (lawWith (R := fun _ => B) (ans E w.1) (logged (some <$> capped (S.hidden w.2 T) g S.idle (S.outer w.2 (pub w.1) y) Q'))
    st).map Prod.fst
/-- The transcript from the view and the signatures. -/
def tell (w : S.games.View) (σ : Fin u → Option Γ.Sig) : PMF (Option S.Out × List (X × B)) :=
  (post E.planted w).bind fun st => (unif (X → B)).bind fun g => (pick Q' w g σ).bind fun a => said E Q' w st g a.1 a.2
theorem tell_narrow {Q : ℕ} (hQ : ∀ pp pks y, (S.outer pp pks y).Calls (fun _ => true) Q) (w : S.games.View) :
    Narrow (each u (S.games.signs w)) (tell E Q' w) (Fintype.card S.Y * (Q + 1) ^ (Q' + 1)) := by
  intro G c hG
  simp only [tell, ex_bind]
  rw [ex_comm]
  refine (ex_mono _ fun st => ?_).trans (ex_const _ _).le
  rw [ex_comm]
  refine (ex_mono _ fun g => ?_).trans (ex_const _ _).le
  let W := (each u (S.games.signs w)).bind fun σ => (pick Q' w g σ).map fun a => (σ, a.2)
  have one : ∀ y, (ex W fun ω => ex (said E Q' w st g y ω.2) (G ω.1)) ≤ ((Q + 1) ^ (Q' + 1) : ℕ) * c := fun y => by
    simp only [said, ex_map, ex_logged_map]
    refine branches (ans E w.1) W (fun ω => S.hidden w.2 ω.2) g S.idle _ Q Q' st (fun ω t => G ω.1 (some t.1, t.2)) (hQ ..)
      fun t => le_of_eq_of_le ?_ (hG (some t.1, t.2))
    simp only [W, ex_bind, ex_map, ex_const]
  calc _ ≤ ex (each u (S.games.signs w)) fun σ => ex (pick Q' w g σ) fun a => ∑ y, ex (said E Q' w st g y a.2) (G σ) :=
        ex_mono _ fun σ => ex_mono _ fun a => Finset.single_le_sum (f := fun y => ex (said E Q' w st g y a.2) (G σ))
          (fun _ _ => zero_le) (Finset.mem_univ a.1)
    _ = ∑ y, ex W fun ω => ex (said E Q' w st g y ω.2) (G ω.1) := by simp only [W, ex_bind, ex_map, ex_sum]
    _ ≤ ∑ _y : S.Y, ((Q + 1) ^ (Q' + 1) : ℕ) * c := Finset.sum_le_sum fun y _ => one y
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
omit [Fintype S.Y] in
theorem joint_le_hits (i : Fin u) (d : Public S → PMF Γ.Sig) :
    (ex ((joint (S.shielding Q') (unif (X → B)) E).map Prod.fst) fun x => ex (d x.1) (same i x.2)) ≤
      ex E.view fun w => ex (each u (S.games.signs w)) fun σ => ex (tell E Q' w σ) fun y =>
        hitAt (fun y => d (w, y)) (σ i) y := by
  have e : (ex E.view fun w => ex (each u (S.games.signs w)) fun σ => ex (tell E Q' w σ) fun y =>
      hitAt (fun y => d (w, y)) (σ i) y) = ex E.planted fun p => ex (unif (X → B)) fun g =>
        ex (each u (S.games.signs p.1)) fun σ => ex (pick Q' p.1 g σ) fun a => ex (said E Q' p.1 p.2 g a.1 a.2) fun y =>
          hitAt (fun y => d (p.1, y)) (σ i) y := by
    rw [← ex_post E.planted, Extractor.view]
    refine congrArg (ex _) (funext fun w => ?_)
    simp only [tell, ex_bind]
    rw [ex_comm]
    exact congrArg (ex _) (funext fun st => ex_comm _ _ _)
  rw [e, ex_map, ex_joint, Extractor.ex_planted]
  refine ex_mono _ fun k => ex_mono _ fun r => ex_mono _ fun g => ex_mono _ fun σ => ?_
  simp only [ex_const]
  unfold Merge.step pick same
  rcases h : allSome σ with _ | s
  · simp only [ex_const]; exact zero_le
  · refine (ex_map _ _ _).trans_le (ex_mono _ fun a => le_of_eq ?_)
    rw [said, ex_map, Merge.allSome_get h i]
    exact congrArg (ex _) (funext fun v => (apply_eq_ind _ _).symm)

theorem inside_claim : InsideClaim := by
  intro Γ u X B _ _ _ S _ _ E Q Q' δ εv εo δ' φ ε κ β ζ P hQ ho hH hK hκ hζ hsum
  have hY : 1 ≤ Fintype.card S.Y := Fintype.card_pos
  have hq : 1 ≤ (Q + 1) ^ (Q' + 1) := Nat.one_le_pow _ _ Q.succ_pos
  have lg : Real.logb 2 (Fintype.card S.Y) + (Q' + 1) * Real.logb 2 (Q + 1) =
      Real.logb 2 (Fintype.card S.Y * (Q + 1) ^ (Q' + 1) : ℕ) := by
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]; push_cast; rfl
  rw [lg]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simpa using Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.mul_le_mul hY hq)
  let j₀ : Fin u := ⟨0, hu⟩
  have hrun : ∀ pp pks, (S.shielding Q').run pp pks = sample (unif (X → B)) := fun _ _ => rfl
  have a := toReal_le_add (split (S := S) S.hidden) (S.honestE_le_one _ _) (S.honestE_le_one _ _)
  have b := toReal_le_add (shielding_le P.lists Q') (S.games.acceptE_le_one _) (S.honestE_le_one _ _)
  simp only [← honest_eq, ← Merge.accept_eq] at a b
  have c := P.complete
  have l := P.looks
  choose d hd using fun i => one_decoder (joint (S.shielding Q') (unif (X → B)) (E i))
    ((joint (S.shielding Q') (unif (X → B)) (E j₀)).map Prod.fst)
    (mine (S.shielding Q') (unif (X → B))) (theirs (E i)) (fun z => ∑' s, theirs (E j₀) z s) (joint_apply _ _ _)
    (fun z σ => by rw [map_fst_apply, ← ENNReal.tsum_mul_left]; simp only [joint_apply]) (same i) (same_le_one i)
  refine count_narrow S.games (E j₀).view (tell (E j₀) Q') (Nat.mul_le_mul hY hq) (tell_narrow (E j₀) Q' hQ)
    (fun i w => hitAt fun y => d i (w, y)) (fun _ _ _ _ => hitAt_le_one ..) κ κ β ζ hκ hζ (short_le hK (view_keys _))
    (fun w i y h => ex_hitAt _ _ _ h) fun i => ?_
  have m := miss_le (S.shielding Q') (E i) (a := 1 - δ - εv - εo)
    (by change _ ≤ S.games.accept (attacker (S.shielding Q')); linarith) (P.extracts i) (P.strong i)
  have r := right_le (S.shielding Q') (E i) hrun
  have t := hd i
  rw [← transcript_eq _ _ hrun, ← transcript_eq _ _ hrun] at t
  have z := ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ =>
    hitAt_le_one ..) (joint_le_hits (E j₀) Q' i (d i))
  have := hH i j₀
  linarith

end LowerBounds.Trapdoor.Inside
