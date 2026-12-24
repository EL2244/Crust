import Cost.Proof.Gyre.Hybrid
/-! # Gyre's online game with counted reductions -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Gyre
open Classical Common Val Cost.Mldsa Cost.Ladder Gyre.Online
open Finset (univ)
open Data (code)
open scoped ENNReal BigOperators
set_option exponentiation.threshold 600
variable {H : Bytes → Out} {g ζ : ℕ}

/-! ## The coin -/
theorem below_apply (N θ : ℕ) [NeZero N] (h : θ ≤ N) : ((unif (Fin N)).map fun u => u.val < θ) True = θ / N := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [eq_iff_iff, true_iff, unif, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right h, nsmul_eq_mul,
    ENNReal.div_eq_inv_mul, mul_comm]
def threshold (L : ℕ) : ℕ := ⌊(chance L True).toReal * 2 ^ 512⌋₊
theorem chance_le (L : ℕ) : (chance L True).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (chance L).coe_le_one True)
theorem threshold_le (L : ℕ) : threshold L ≤ 2 ^ 512 :=
  Nat.floor_le_of_le (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact mul_le_of_le_one_left (by positivity) (chance_le L))
theorem coin_gap {Q : Type} {R : Q → Type} (L : ℕ) :
    Gap (.ofReal (1 / 2 ^ 512)) (sample (chance L) : Prog Q R Prop) (sample (cutCoin (threshold L))) := by
  have e : cutCoin (threshold L) True = .ofReal (threshold L / 2 ^ 512) := by
    rw [cutCoin, below_apply _ _ (threshold_le L), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast (2 ^ 512), Nat.cast_pow, Nat.cast_ofNat]
  have x : chance L True = .ofReal (chance L True).toReal := (ENNReal.ofReal_toReal ((chance L).apply_ne_top _)).symm
  have p : (0 : ℝ) < 2 ^ 512 := by positivity
  refine gap_coin ?_ ?_
  · rw [e, x]; exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ p).2 (Nat.floor_le (by positivity)))
  · rw [e, x, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ p).2 (Nat.lt_floor_add_one _).le)
theorem times_gap (N : ℕ) : (N : ℝ≥0∞) * .ofReal (1 / 2 ^ 512) = .ofReal (N / 2 ^ 512) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_one_div]

/-! ## Steps -/
theorem attempt_le {L : ℕ} (h : 6 ≤ L) (g w : ℕ) : asking g L + L * (686000100 + 10 * g) + 18320000000 + 1358 * g + 10 * w +
    price g (w + 2 ^ 14) + w + 2 ^ 16 ≤ 208 * L ^ 2 * (2 ^ 28 + 10 * g) + 2 ^ 7 * w + 2 * price g (w + 2 ^ 14) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 6 := ⟨L - 6, by omega⟩
  unfold asking
  rw [show j + 6 - 1 = j + 5 by omega]
  nlinarith [Nat.zero_le (j * j), Nat.zero_le (j * g), Nat.zero_le (j * j * g), Nat.zero_le (price g (w + 2 ^ 14))]
theorem ends_le {L : ℕ} (h : 6 ≤ L) (g : ℕ) {k w : ℕ} (e : k ≤ w) : 634000000 + 2 ^ 18 + (460000000 + 24 * g + 18 * k +
    2 * price g (k + 2 ^ 14) + k + (k + 2)) ≤ 208 * L ^ 2 * (2 ^ 28 + 10 * g) + 2 ^ 7 * w + 2 * price g (w + 2 ^ 14) := by
  have := price_mono g (Nat.add_le_add_right e (2 ^ 14))
  have : 208 * 6 ^ 2 * (2 ^ 28 + 10 * g) ≤ 208 * L ^ 2 * (2 ^ 28 + 10 * g) := by gcongr
  omega
theorem mono_price (g a b : ℕ) : Monotone fun k => a + b * k + price g (k + 2 ^ 14) := fun x y e => by
  have := price_mono g (Nat.add_le_add_right e (2 ^ 14)); have := Nat.mul_le_mul_left b e; dsimp only; omega
theorem sum_le {a c N U z : ℕ} (h : a + c ≤ U) : a + (N * (U + z) + c) ≤ (N + 1) * U + N * z := by
  rw [Nat.mul_add, Nat.add_one_mul]; omega

/-! ## The forger -/
instance : Faithful Empty := ⟨fun e => e.elim⟩
theorem forger (L : ℕ) (h6 : 6 ≤ L) (hL : L < 2 ^ 16) : ∃ M : Reduction, M.size ≤ 2 ^ 17 ∧ ∀ H expandA g ζ N w (B : Player),
    Starts (.plain H expandA) B N → Short B w → Runs Signs (Bytes × Sig) (library H g ζ) M B (steps g L N w + N * ζ) ∧
      ∀ pk, Close (R' := Signs) (2 ^ 16) (.ofReal (N / 2 ^ 512)) (toStock (.plain H expandA) L B pk) (around Signs (Bytes × Sig) (library H g ζ) M B pk) := by
  refine ⟨⟨.pair .id held_made.code, .id, (answer_made L _ hL (threshold_le L)).code, .fst⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel),
    fun H expandA g ζ N w B hN hw => ?_⟩
  have P := plays (H := H) (g := g) (ζ := ζ) (R' := Signs) (first := fun i => pure (i, i)) (last := fun a _ => pure a) (S := held)
    (host := fun x k => (·, k) <$> answer (cutCoin (threshold L)) H g ζ L x k) (b := id) (n₃ := fun _ => 1) (n := 1000002)
    (n₂ := fun k => asking g L + ζ + 18320000000 + 1358 * g + 9 * k + price g (k + 2 ^ 14)) (T := steps g L N w + N * ζ)
    (f := 208 * L ^ 2 * (2 ^ 28 + 10 * g) + 2 ^ 7 * w + 2 * price g (w + 2 ^ 14) + ζ)
    (fun i => Ex.pure (h := ((ev_id (r := sized (2 ^ 18)) ⟨rfl, size_instance i⟩).two (held_made.spec _ i)).as
      fun _ ⟨_, _, e, a, b⟩ => by subst e; exact ⟨a, b⟩))
    (fun x k t u => (answer_made L _ hL (threshold_le L)).spec H g ζ x k t u)
    (fun a s t _ => Ex.pure (h := (⟨code a, 1, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ : Ev _ (pair (code a) t) a (sized (code a).size) .fst 1))) (mono_price g _ 9)
    (by have := attempt_le h6 g w; omega) (fun k e => sum_le (by have := ends_le h6 g e; simp only [id]; omega)) hN hw
  refine ⟨P.1, fun pk => ?_⟩
  have run (κ : PMF Prop) : ((B pk).serve (answers fun x k => (·, k) <$> answer κ H g ζ L x k) pk).bind
      (fun r => .ret r.1) = (B pk).via fun | .inl e => e.elim | .inr x => answer κ H g ζ L x pk :=
    serve_stateless _ _ pk (fun | .inl e => e.elim | .inr x => rfl) _
  have named : toStock (.plain H expandA) L B pk = (B pk).via fun | .inl e => e.elim | .inr x => answer (chance L) H g ζ L x pk :=
    congrArg (Prog.via · (B pk)) (funext fun
      | .inl e => e.elim
      | .inr x => congrArg (Prod.fst <$> ·) (simulated_eq (X := above H g ζ) L pk.1.2 pk.2 (request H g ζ x.2) _))
  rw [named, ← run, ← add_zero (ENNReal.ofReal _), ← times_gap]
  refine Gap.close (Gap.left (Gap.serve (o := Sum.isRight) (fun x k => ?_) (hN pk) pk) _) (P.2 pk)
  cases x with
  | inl e => exact e.elim
  | inr x => exact Gap.left (Gap.right _ fun mu => (simulated_gap (coin_gap L) L _ _ _ mu).left _) _
theorem oracle_short (expandA L sk) : ∀ x s, Leaves (fun r => (code (α := Signs x) r.1).size ≤ 2 ^ 16)
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle sk x s)
  | .inl e, _ => e.elim
  | .inr m, s => leaves_bind (fun _ u => u) (sign_short _ L _ _ m)

/-! ## The distinguishers -/
abbrev alone (H : Bytes → Out) (g ζ : ℕ) : Ctx := ⟨H, g, ζ, Empty, Nothing, port Nothing ζ⟩
theorem serve_fixed {Q Q' β σ κ : Type} {R : Q → Type} {R' : Q' → Type} (k : κ) (h : (x : Q) → κ × σ → Prog Q' R' (R x × κ × σ))
    (h' : (x : Q) → σ → Prog Q' R' (R x × σ)) (e : ∀ x s, h x (k, s) = (fun r => (r.1, k, r.2)) <$> h' x s) (p : Prog Q R β) :
    ∀ s, p.serve h (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve h' s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    intro s
    change Prog.bind (h x (k, s)) _ = Prog.bind (Prog.bind (h' x s) _) _
    rw [e, Law.map_bind, bind_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fresh_iff (strong : Bool) (m : Bytes) (σ : Sig) (l : Log) : keyOf strong (m, some σ) ∉ l.map (keyOf strong) ↔
    if strong then (m, some σ) ∉ l else m ∉ l.map Prod.fst := by
  cases strong <;> simp [keyOf]
def hybrid (κ : PMF Prop) (X : Ctx) (strong : Bool) (L τ : ℕ) (B : Player) (i : Instance) : Prog X.Q X.R Prop :=
  opening X i >>= fun y => (B y.1).serve (answers (hybridHost κ X L τ)) y.2 >>=
    fun r => closing X strong r.1 r.2
theorem toMlwe_eq (expandA strong L τ) (B : Player) (a b) :
    toMlwe (.plain H expandA) strong L B τ a b = hybrid (chance L) (alone H g ζ) strong L τ B (a, b) := by
  refine congrArg (Prog.draw Stock.key) (funext fun s => congrArg (Prog.draw widening) (funext fun e => ?_))
  refine Eq.symm ((congrArg (Prog.bind · _) (serve_fixed (setUp (a, b) s e) _ _ ?_ (B (a, image a.2 s)) [])).trans
    ((Law.map_bind ..).trans (congrArg (Prog.bind _) (funext fun r => ?_))))
  · rintro (z | ⟨d, m⟩) l
    · exact z.elim
    · change Prog.bind (respond _ _ _ _ _ _ _ _) _ = Prog.bind (Prog.bind (ite _ _ (ite _ _ _)) _) _
      refine congrArg (Prog.bind · _) ?_ |>.trans (bind_bind (Q := Empty) (R := Nothing) _ (fun r : Shown × Option Sig =>
        .ret (r.1, (m, r.2) :: l)) fun r : Shown × Log => .ret (r.1, setUp (a, b) s e, r.2)).symm
      unfold respond
      refine ite_congr rfl (fun _ => ?_) fun _ => ite_congr rfl (fun _ => ?_) fun _ => (attempt_eq (X := alone H g ζ) _ _ _ _).symm
      · refine .trans ?_ (simulated_eq (X := alone H g ζ) _ _ _ _ _).symm
        exact congrArg (simulatedWith _ _ _ _ _ · _) (congrArg (firstSome · L) (stockTry_eq (X := alone H g ζ) _ _ _).symm)
      · refine .trans ?_ (congrArg (Prog.bind · _) (view_eq (X := alone H g ζ) _ _ _ _ _).symm)
        exact congrArg (Prog.bind _) (funext fun y => by
          by_cases h : Passes (image a.2 s) y.2.2 y.1
          exacts [(congrArg (Prog.bind · _) (if_pos h)).trans (if_pos h).symm, (congrArg (Prog.bind · _) (if_neg h)).trans (if_neg h).symm])
  · exact congrArg (Prog.bind _) (funext fun v => congrArg Prog.ret (propext (and_congr_right fun _ => fresh_iff strong _ _ _)))
theorem distinguisher (L : ℕ) (h6 : 6 ≤ L) (hL : L < 2 ^ 16) (strong : Bool) (τ : ℕ) (hτ : τ < 2 ^ 128) : ∃ M : Reduction, M.size ≤ 2 ^ 18 ∧
    ∀ H expandA g ζ N w (B : Player), Starts (.plain H expandA) B N → Short B w → Runs Nothing Prop (library H g ζ) M B (steps g L N w) ∧
      ∀ a b, Gap (.ofReal (N / 2 ^ 512)) (toMlwe (.plain H expandA) strong L B τ a b) (around Nothing Prop (library H g ζ) M B (a, b)) := by
  refine ⟨⟨opening_made.code, .id, (hybridHost_made strong L _ τ hL (threshold_le L) hτ).code, (closing_made strong).code⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel),
    fun H expandA g ζ N w B hN hw => ?_⟩
  have P := plays (H := H) (g := g) (ζ := ζ) (R' := Nothing) (first := opening (alone H g ζ)) (last := closing (alone H g ζ) strong)
    (host := hybridHost (cutCoin (threshold L)) (alone H g ζ) L τ) (b := fun _ => 2)
    (n₃ := fun k => 460000000 + 24 * g + 18 * k + 2 * price g (k + 2 ^ 14))
    (n₂ := fun k => asking g L + L * (686000100 + 10 * g) + 18320000000 + 1358 * g + 10 * k + price g (k + 2 ^ 14))
    (T := steps g L N w + N * 0) (f := 208 * L ^ 2 * (2 ^ 28 + 10 * g) + 2 ^ 7 * w + 2 * price g (w + 2 ^ 14) + 0)
    (opening_made.spec (alone H g ζ) strong τ) ((hybridHost_made strong L _ τ hL (threshold_le L) hτ).spec (alone H g ζ))
    ((closing_made strong).spec (alone H g ζ) τ) (mono_price g _ 10) (attempt_le h6 g w)
    (fun k e => sum_le (by have := ends_le h6 g e; omega)) hN hw
  refine ⟨P.1, fun a b => ?_⟩
  rw [toMlwe_eq (g := g) (ζ := ζ), ← times_gap]
  have G : Gap (N * .ofReal (1 / 2 ^ 512)) (hybrid (chance L) (alone H g ζ) strong L τ B (a, b))
      (hybrid (cutCoin (threshold L)) (alone H g ζ) strong L τ B (a, b)) :=
    Gap.right _ fun y => Gap.left (Gap.serve (o := Sum.isRight) (fun x s => by
      cases x with
      | inl e => exact e.elim
      | inr x =>
        refine Gap.right _ fun mu => Gap.left ?_ _
        unfold respond
        by_cases h : s.2.length < τ
        · rw [if_pos h, if_pos h]; exact simulated_gap (coin_gap L) L _ _ _ mu
        · rw [if_neg h, if_neg h]; exact (Gap.refl _).mono zero_le) (hN y.1) y.2) _
  exact fun σ h s φ hφ => by
    have := Gap.close (Q := Empty) (R := Nothing) G (P.2 (a, b)) σ h s (fun e => e.elim) φ hφ
    rwa [add_zero] at this
theorem mlwe_gap {W : World} {D D' : W.Distinguisher (Vec 6 Fq)} {x : ℝ} (hx : 0 ≤ x) (h : ∀ a b, Gap (.ofReal x) (D a b) (D' a b)) :
    W.mlwe65 D ≤ W.mlwe65 D' + 2 * x := by
  have a := Gap.pr hx (Gap.right W.matrix fun a => Gap.right (sample Stock.key) fun s => h a (image a.2 s)) W.env
  have b := Gap.pr hx (Gap.right W.matrix fun a => Gap.right (sample (unif (Vec 6 Fq))) fun t => (h a t).symm) W.env
  have key : ∀ p q r s : ℝ, p ≤ r + x → s ≤ q + x → p - q ≤ r - s + 2 * x := fun p q r s h h' => by linarith
  exact key _ _ _ _ a b
theorem unforgeable_of (h : Gyre.Online.Unforgeable) : Unforgeable := fun L h6 hL => by
  obtain ⟨M, s, hM⟩ := forger L h6 hL
  have : Nonempty Reduction := ⟨M⟩
  choose! D sD hD using distinguisher L h6 hL
  refine ⟨M, D, s, sD, fun H expandA g ζ N w B hN hB hw => ?_⟩
  have lt {τ} (e : τ < N) : τ < 2 ^ 128 := e.trans_le hN
  have K := hM H expandA g ζ N w B hB hw
  have x : (0 : ℝ) ≤ N / 2 ^ 512 := by positivity
  have sum (strong) : ∑ τ ∈ Finset.range N, (World.plain H expandA).mlwe65 (toMlwe (.plain H expandA) strong L B τ) ≤
      ∑ τ ∈ Finset.range N, (World.plain H expandA).mlwe65 (fun a t => around Nothing Prop (library H g ζ) (D strong τ) B (a, t)) +
        N * (2 * (N / 2 ^ 512)) := by
    refine (Finset.sum_le_sum fun τ e => mlwe_gap x (hD strong τ (lt (Finset.mem_range.1 e)) H expandA g ζ N w B hB hw).2).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e₁ := Gap.pr x (Gap.right ((World.plain H expandA).mldsa true Stock.key L 55).keygen fun k =>
    Gap.left (Gap.served (K.2 k.1) (oracle_short expandA L k.2) []) fun r => ((World.plain H expandA).mldsa true Stock.key L 55).verify k.1 r.1.1 r.1.2
      >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)) (World.plain H expandA).env
  have e₂ := Gap.pr x (Gap.right ((World.plain H expandA).mldsa true Stock.key L 55).keygen fun k =>
    Gap.left (Gap.served (K.2 k.1) (oracle_short expandA L k.2) []) fun r => ((World.plain H expandA).mldsa true Stock.key L 55).verify k.1 r.1.1 r.1.2
      >>= fun v => pure (v ∧ (r.1.1, some r.1.2) ∉ r.2)) (World.plain H expandA).env
  have sq : (N : ℝ) / 2 ^ 512 + N * (2 * (N / 2 ^ 512)) ≤ 3 * N ^ 2 / 2 ^ 512 := by
    have : (N : ℝ) ≤ N ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero N
    rw [show (N : ℝ) / 2 ^ 512 + N * (2 * (N / 2 ^ 512)) = (N + 2 * N ^ 2) / 2 ^ 512 by ring]
    gcongr; linarith
  have U := h H expandA N L B hB h6
  refine ⟨K.1, fun strong τ e => (hD strong τ (lt e) H expandA g ζ N w B hB hw).1, U.1.trans ?_, U.2.trans ?_⟩
  · have := sum false
    change (World.plain H expandA).euf65 true L _ ≤ (World.plain H expandA).euf65 true L _ + _ at e₁
    dsimp only; linarith
  · have := sum true
    change (World.plain H expandA).suf65 true L _ ≤ (World.plain H expandA).suf65 true L _ + _ at e₂
    dsimp only; linarith
theorem steps_le : Steps := fun g h => by
  unfold steps price; norm_num; omega
end Cost.Gyre
