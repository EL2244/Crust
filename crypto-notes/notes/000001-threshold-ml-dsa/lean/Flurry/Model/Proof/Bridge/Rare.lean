import Flurry.Model.Proof.Bridge.Run
/-! # Two states of one party rarely share a life

At fixed tables a potential bounds the chance of two equal lives: the clash itself, the weights of the lives held (each
at least the chance that a new draw meets it) times the draws still to come, and the mean weight of a new life for each
pair of draws to come. Over whole tables the mean weight of a new life is at most 2^-384 + (N + 1) 2^-512. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function MeasureTheory
open scoped ENNReal
variable {W : Scene}

/-! ## A potential with a budget -/
/-- A potential Ψ n of the host's state, n the budget of marked calls still to come, that no answer raises in the mean
once the budget pays for the call, and that grows with the budget, bounds the mean of Ψ 0 at the end. -/
theorem mean_lawWith_le_budget {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : ℕ → σ → ℝ≥0∞}
    {Inv : σ → Prop} {c : Q → Bool} (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hh : ∀ x s n, (c x).toNat ≤ n → Inv s → mean (h x s) (fun r => Ψ (n - (c x).toNat) r.2) ≤ Ψ n s)
    (hm : ∀ m n s, m ≤ n → Ψ m s ≤ Ψ n s) (p : Prog Q R α) {n : ℕ} (hc : Law.Calls c p n) {s : σ} (hs : Inv s) :
    mean (lawWith h p s) (fun r => Ψ 0 r.2) ≤ Ψ n s := by
  induction p generalizing s n with
  | ret a => exact (mean_pure _ _).le.trans (hm 0 n s (Nat.zero_le _))
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hc b hb) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Ψ 0 r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ (n - (c x).toNat) r.2 := mean_mono _ fun r hr => ih r.1 (hc.2 _) (hi x s hs r hr)
      _ ≤ Ψ n s := hh x s n hc.1 hs

/-! ## The potential at fixed tables -/
/-- The chance of one opening, and of one digest. -/
def oneSeed : ℝ≥0∞ := (Fintype.card Seed : ℝ≥0∞)⁻¹
def oneDig : ℝ≥0∞ := (Fintype.card Dig : ℝ≥0∞)⁻¹
theorem oneDig_le : oneDig ≤ oneSeed := by
  rw [oneDig, oneSeed, card_Dig, card_Seed]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
theorem mean_is_seed (b : Seed) : mean (unif Seed) (fun a => ind (a = b)) = oneSeed := by rw [mean_ind_eq, unif_apply]; rfl
theorem mean_is_dig (b : Dig) : mean (unif Dig) (fun a => ind (a = b)) = oneDig := by rw [mean_ind_eq, unif_apply]; rfl
section
variable (f : Tables) (lh : Dig)
/-- The digest of party j's offer on the opening op. -/
def cmAt (j : ℕ) (op : Seed) : Dig := (f (.share lh j op)).1
/-- The weight of a life: at least the chance that a new offer or a new invitation meets it. -/
def weightOf (l : ℕ × Dig) : ℝ≥0∞ := mean (unif Seed) (fun op => ind (cmAt f lh l.1 op = l.2)) + oneDig
/-- The chance that two different openings give party j one digest. -/
def twin (j : ℕ) : ℝ≥0∞ :=
  mean (unif Seed) fun op => mean (unif Seed) fun op' => ind (op' ≠ op ∧ cmAt f lh j op' = cmAt f lh j op)
/-- A bound on the mean weight of a new life, whichever party the attacker names. -/
def meanWeight (W : Scene) : ℝ≥0∞ := oneSeed + oneDig + ∑ i : Seat W, twin f lh (num i)
def load (T : Table W) : ℝ≥0∞ := ∑ k ∈ Finset.range T.next, (T.life k).elim 0 (weightOf f lh)
/-- The clash, the lives held against n draws to come, and the pairs of those draws. -/
def pot (n : ℕ) (T : Table W) : ℝ≥0∞ := ind T.Clash + n * load f lh T + (n.choose 2 : ℕ) * meanWeight f lh W
variable {f lh}
theorem pot_mono {m n : ℕ} (T : Table W) (h : m ≤ n) : pot f lh m T ≤ pot f lh n T := by
  have := Nat.choose_le_choose 2 h
  unfold pot; gcongr
theorem pot_same {T T' : Table W} (fr : Fresh T) (h : Same T T') (n : ℕ) : pot f lh n T' = pot f lh n T := by
  have c : T'.Clash ↔ T.Clash := by simp only [Table.Clash, h.1]
  have l : load f lh T' = load f lh T := by
    unfold load; rw [h.1]
    exact (Finset.sum_subset (Finset.range_mono h.2) fun k _ hk => by
      rw [fr k (by simpa using hk)]; rfl).symm
  rw [pot, pot, c, l]
/-- What a new life adds: it may meet a life that is held, and it weighs against the m draws to come. -/
def added (f : Tables) (lh : Dig) (T : Table W) (m : ℕ) (l : ℕ × Dig) : ℝ≥0∞ :=
  ind (∃ k ∈ Finset.range T.next, T.life k = some l) + m * weightOf f lh l
theorem pot_born {T T' : Table W} {l : ℕ × Dig} (fr : Fresh T) (h : Born T l T') (m : ℕ) :
    pot f lh m T' ≤ pot f lh m T + added f lh T m l := by
  have low {k : ℕ} (e : T.life k = some l) : k ∈ Finset.range T.next := by
    by_contra c; rw [fr k (by simpa using c)] at e; cases e
  have c : T'.Clash → T.Clash ∨ ∃ k ∈ Finset.range T.next, T.life k = some l := by
    rintro ⟨i, j, ne, hs, e⟩
    rw [h.1] at hs e
    by_cases hi : i = T.next
    · subst hi
      rw [update_self, update_of_ne ne.symm] at e
      exact .inr ⟨j, low e.symm, e.symm⟩
    · by_cases hj : j = T.next
      · subst hj
        rw [update_self, update_of_ne hi] at e
        exact .inr ⟨i, low e, e⟩
      · rw [update_of_ne hi] at hs e; rw [update_of_ne hj] at e
        exact .inl ⟨i, j, ne, hs, e⟩
  have w : load f lh T' = load f lh T + weightOf f lh l := by
    unfold load
    rw [h.2, h.1, Finset.sum_range_succ, update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.mem_range.1 hk).ne]
  calc pot f lh m T' ≤ (ind T.Clash + ind (∃ k ∈ Finset.range T.next, T.life k = some l)) +
        m * (load f lh T + weightOf f lh l) + (m.choose 2 : ℕ) * meanWeight f lh W := by
        rw [pot, w]; gcongr; exact (ind_mono c).trans (ind_or_le _ _)
    _ = _ := by unfold pot added; ring
theorem added_le {β : Type} (μ : PMF β) (L : β → ℕ × Dig) (T : Table W) (m : ℕ)
    (meet : ∀ l, mean μ (fun b => ind (l = L b)) ≤ weightOf f lh l)
    (new : mean μ (fun b => weightOf f lh (L b)) ≤ meanWeight f lh W) :
    mean μ (fun b => added f lh T m (L b)) ≤ load f lh T + m * meanWeight f lh W := by
  unfold added
  rw [mean_add, mean_mul]
  gcongr
  refine (mean_ind_exists_le _ _ fun k b => T.life k = some (L b)).trans (Finset.sum_le_sum fun k _ => ?_)
  cases T.life k with
  | none => exact mean_le _ fun _ _ => (ind_neg (by simp)).le
  | some l => simp only [Option.some.injEq]; exact meet l
theorem added_offer (i : Seat W) (T : Table W) (m : ℕ) :
    mean (unif Seed) (fun op => added f lh T m (num i, cmAt f lh (num i) op)) ≤ load f lh T + m * meanWeight f lh W := by
  refine added_le _ _ T m (fun l => le_add_right (mean_mono _ fun op _ => ind_mono ?_)) ?_
  · rintro rfl; rfl
  · calc _ ≤ mean (unif Seed) fun op => (oneSeed + mean (unif Seed) fun op' =>
          ind (op' ≠ op ∧ cmAt f lh (num i) op' = cmAt f lh (num i) op)) + oneDig := by
          refine mean_mono _ fun op _ => add_le_add ?_ le_rfl
          rw [← mean_is_seed op, ← mean_add]
          refine mean_mono _ fun op' _ => (ind_mono fun e => ?_).trans (ind_or_le _ _)
          by_cases c : op' = op
          exacts [.inl c, .inr ⟨c, e⟩]
      _ = oneSeed + oneDig + twin f lh (num i) := by rw [mean_add_const, mean_add, mean_const, twin]; ring
      _ ≤ _ := add_le_add le_rfl (Finset.single_le_sum (f := fun i : Seat W => twin f lh (num i))
          (fun _ _ => bot_le) (Finset.mem_univ i))
theorem added_enter (i : Seat W) (T : Table W) (m : ℕ) :
    mean (unif Dig) (fun nu => added f lh T m (num i, nu)) ≤ load f lh T + m * meanWeight f lh W := by
  refine added_le _ _ T m (fun l => le_add_left ?_) ?_
  · rw [← mean_is_dig l.2]
    exact mean_mono _ fun nu _ => ind_mono (by rintro rfl; rfl)
  · simp only [weightOf]
    rw [mean_add_const, mean_comm]
    refine le_add_right (add_le_add (mean_le _ fun op _ => ?_) le_rfl)
    refine le_trans ?_ oneDig_le
    rw [← mean_is_dig (cmAt f lh (num i) op)]
    exact mean_mono _ fun nu _ => ind_mono Eq.symm
end

/-! ## One step, and a run -/
section
variable (lh : Dig) (a : Rho × Mat) (pair : Pairing W) (sign : Seat W → Bytes → P (Option Bytes)) (f : Tables) (o : GameTables W)
theorem run_pot (d : Draw) (x : Move W) {T : Table W} (fr : Fresh T) (m : ℕ) :
    mean (fixed (both f o) ((run lh a pair sign d x).run T)) (fun r => pot f lh m r.2) ≤
      pot f lh m T + (newLife f lh d x).elim 0 (added f lh T m) := by
  refine mean_le _ fun r hr => ?_
  rcases run_life lh a pair sign d f o x T r hr with s | ⟨l, hl, b⟩
  · exact (pot_same fr s m).le.trans le_self_add
  · rw [Option.mem_def.1 hl]; exact pot_born fr b m
theorem draw_added (μ : PMF Pair) (x : Move W) (T : Table W) (m : ℕ) :
    mean (do pure (← μ, ← unif Seed, ← unif Dig) : PMF Draw) (fun d => (newLife f lh d x).elim 0 (added f lh T m)) ≤
      load f lh T + m * meanWeight f lh W := by
  simp only [mean_bind', mean_pure']
  cases x with
  | offer i => simp only [newLife, Option.elim, mean_const]; exact added_offer i T m
  | enter i x ds e tag τ => simp only [newLife, Option.elim, mean_const]; exact added_enter i T m
  | _ => simp only [newLife, Option.elim, mean_const]; exact bot_le
theorem host_pot (x : Move W) (T : Table W) (n : ℕ) (hn : x.isDraw.toNat ≤ n) (fr : Fresh T) :
    mean (fixed (both f o) (host lh a pair sign x T)) (fun r => pot f lh (n - x.isDraw.toNat) r.2) ≤ pot f lh n T := by
  unfold host
  by_cases hx : x.isDraw = true
  · rw [hx] at hn ⊢
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [if_true, Bool.toNat_true, Nat.add_sub_cancel]
    rw [fixed_sample_bind, mean_bind]
    refine (mean_mono _ fun d _ => run_pot lh a pair sign f o d x fr m).trans ?_
    rw [mean_add, mean_const]
    refine (add_le_add le_rfl (draw_added lh f _ x T m)).trans (le_of_eq ?_)
    unfold pot
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    push_cast; ring
  · have none : ∀ d, newLife f lh d x = none := by
      intro d; cases x <;> first | rfl | exact absurd rfl hx
    simp only [hx, Bool.false_eq_true, if_false, pure_bind]
    refine (run_pot lh a pair sign f o 0 x fr _).trans ?_
    rw [none]
    exact (add_zero _).le.trans (pot_mono T (Nat.sub_le _ _))
end

/-- At fixed tables, two lives meet with a chance of at most the mean weight for each pair of draws. -/
theorem clash_fixed (lh : Dig) (f : Tables) (o : GameTables W) (a : Rho × Mat) (p : Seat W → Seat W → Tag) {w : ℕ}
    (ℬ : Attacker W w) {qD : ℕ} (h : (ℬ a.1 a.2).Calls Move.isDraw qD) :
    fixed (both f o) (played lh (fun _ T => T.Clash) a p ℬ) True ≤ (qD.choose 2 : ℕ) * meanWeight f lh W := by
  have run := mean_lawWith_le_budget (h := fun x T => fixed (both f o) (host lh a (ideal p) noted x T)) (Ψ := pot f lh)
    (Inv := Fresh) (fun x T fr r hr => (host_grows lh a (ideal p) noted f o x T r hr).2 fr)
    (fun x T n hn fr => host_pot lh a (ideal p) noted f o x T n hn fr) (fun _ _ T => pot_mono T) _ h.law
    (s := Table.empty) fun _ _ => rfl
  simp only [played, fixed_bindM, Common.fixed_serve, bind_true]
  refine (mean_mono _ fun r _ => ?_).trans (run.trans (le_of_eq ?_))
  · refine mean_le _ fun _ _ => le_add_right (le_add_right ?_)
    rw [Flurry.fx_pure, ← mean_ind_true, mean_pure]
  · simp [pot, load, Table.empty, Table.Clash]

/-! ## The mean over whole tables -/
/-- Two fresh openings of party i, and whether they differ and give one digest. -/
def twinProg (lh : Dig) (i : Seat W) : Below W Prop := do
  let op ← sample (unif Seed); let op' ← sample (unif Seed)
  let v ← ask (.commit (.piece (.ofFn lh) i) op); let v' ← ask (.commit (.piece (.ofFn lh) i) op')
  pure (op' ≠ op ∧ v'.1 = v.1)
theorem cmAt_fOf (lh : Dig) (g : GameTables W) (i : Seat W) (op : Seed) :
    cmAt (fOf lh g) lh (num i) op = (g (.inr (.commit (.piece (.ofFn lh) i) op))).1 := by
  have s : seat W (num i) = some i := by
    have : In W (num i) := ⟨Nat.le_add_left _ _, i.isLt⟩
    rw [seat, dif_pos this]; rfl
  have e := fixed_read lh g (.share lh (num i) op)
  simp only [read, atOne, s, Option.elim] at e
  exact (congrArg Prod.fst (pure_eq e)).symm
theorem fixed_twin (lh : Dig) (g : GameTables W) (i : Seat W) :
    fixed g (twinProg lh i) True = twin (fOf lh g) lh (num i) := by
  simp only [twinProg, fixed_sample_bind, bind_true, twin, cmAt_fOf]
  refine congrArg _ (funext fun op => congrArg _ (funext fun op' => ?_))
  exact (mean_ind_true _).symm.trans (mean_pure _ _)
theorem lazy_twin (lh : Dig) (i : Seat W) :
    lazy (lawsH (GIn.law (G := W.G))) (twinProg lh i) (fun _ => none) True ≤ oneDig := by
  show ((unif Seed).bind fun op => (unif Seed).bind fun op' => lazy (lawsH (GIn.law (G := W.G)))
    (.ask (.inr (.commit (.piece (.ofFn lh) i) op)) fun v => .ask (.inr (.commit (.piece (.ofFn lh) i) op')) fun v' =>
      .ret (op' ≠ op ∧ v'.1 = v.1)) fun _ => none) True ≤ _
  rw [bind_true]; refine mean_le _ fun op _ => ?_
  rw [bind_true]; refine mean_le _ fun op' _ => ?_
  simp only [lazy]
  rw [bind_true]; refine mean_le _ fun v _ => ?_
  split
  · next v' e =>
    have same : op' = op := by
      by_contra c
      simp [Function.update, c] at e
    rw [← mean_ind_true, mean_pure, ind_neg fun h => h.1 same]; exact bot_le
  · rw [bind_true]
    refine le_trans (mean_mono _ fun v' _ => ?_) (le_of_eq (?_ : mean (unif (Dig × Cover)) (fun v' => ind (v'.1 = v.1)) = oneDig))
    · rw [← mean_ind_true, mean_pure]; exact ind_mono And.right
    · rw [mean_unif_prod]; simp only [mean_const]; exact mean_is_dig _
theorem twin_whole (lh : Dig) (i : Seat W) :
    ∫⁻ g, twin (fOf lh g) lh (num i) ∂whole (lawsH (GIn.law (G := W.G))) ≤ oneDig := by
  simp only [← fixed_twin]
  rw [← law_aside_true, law_aside]; exact lazy_twin lh i

theorem weight_whole (ok : W.Ok) (lh : Dig) :
    ∫⁻ g, meanWeight (fOf lh g) lh W ∂whole (lawsH (GIn.law (G := W.G))) ≤ 2 * oneSeed := by
  have meas (i : Seat W) : Measurable fun g : GameTables W => twin (fOf lh g) lh (num i) := by
    simp only [← fixed_twin]; exact measurable_fixed_true _
  have few : ((W.L.n + 1 : ℕ) : ℝ≥0∞) * oneDig ≤ oneSeed := by
    have n : ((W.L.n + 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ 128 := by
      have := ok.1.2.2.1
      exact_mod_cast (show W.L.n + 1 ≤ 2 ^ 128 by omega)
    have top : (2 : ℝ≥0∞) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [oneDig, oneSeed, card_Dig, card_Seed, show 512 = 128 + 384 from rfl, pow_add,
      ENNReal.mul_inv (.inl (pow_ne_zero _ two_ne_zero)) (.inl top), ← mul_assoc]
    refine le_trans (mul_le_mul' (mul_le_mul' n le_rfl) le_rfl) ?_
    rw [ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) top, one_mul]
  unfold meanWeight
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_finsetSum _ fun i _ => meas i]
  calc _ ≤ oneSeed + oneDig + ∑ _i : Seat W, oneDig := by gcongr with i; exact twin_whole lh i
    _ = oneSeed + ((W.L.n + 1 : ℕ) : ℝ≥0∞) * oneDig := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ oneSeed + oneSeed := add_le_add le_rfl few
    _ = _ := (two_mul _).symm

/-- Two lives are equal only if two fresh openings are, or two answers of 64 bytes. -/
theorem rare_of (ok : W.Ok) : Rare W := by
  intro lh w ℬ qS qD v hA
  have pairs : ((qD.choose 2 : ℕ) : ℝ≥0∞) * 2 ≤ (qD : ℝ≥0∞) ^ 2 := by
    have : qD.choose 2 * 2 ≤ qD ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast this
  have top : (2 : ℝ≥0∞) ^ 384 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  unfold overall Common.Pr
  rw [law_aside_true]
  refine le_trans (ENNReal.toReal_mono (b := (qD : ℝ≥0∞) ^ 2 / 2 ^ 384)
    (ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (pow_ne_zero _ two_ne_zero)) ?_) (le_of_eq ?_)
  · calc _ ≤ ∫⁻ g, (qD.choose 2 : ℕ) * meanWeight (fOf lh g) lh W ∂whole (lawsH (GIn.law (G := W.G))) := by
          refine lintegral_mono fun g => ?_
          simp only [fixed_sample_bind, bind_true]
          refine mean_le _ fun A _ => mean_le _ fun p _ => mean_le _ fun rho _ => ?_
          rw [lower_fixed]
          exact clash_fixed lh _ g (rho, A) p ℬ (hA rho A).2.1
      _ ≤ (qD.choose 2 : ℕ) * (2 * oneSeed) := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
          exact mul_le_mul' le_rfl (weight_whole ok lh)
      _ ≤ _ := by
          rw [← mul_assoc, oneSeed, card_Seed, div_eq_mul_inv]
          exact mul_le_mul' pairs le_rfl
  · rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]

end Flurry.Model.Bridge
