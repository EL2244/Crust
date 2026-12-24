import MoulinMajority.Sealed.Identify.Proof.SeekRare
import MoulinMajority.Sealed.Identify.Proof.Top
import MoulinMajority.Sealed.Proof.TablesTop
/-! # The claims with a search, from the steps -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop
open Shared.Games Moulin.Proof
open scoped ENNReal
set_option exponentiation.threshold 6000
variable {G : Setup} {V I Q α β : Type} {R : Q → Type} {D : Form G V}

def mapping (R : Q → Type) (I : Type) (f : α → β) : Common.Layer I R α I R β where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x _ := .ask (.inl x) fun y => .ret (y, ())
  last a _ := pure (f a)
theorem mapping_run (f : α → β) (A : I → Prog Q R α) : (mapping R I f).run A = fun i => f <$> A i := funext fun i => by
  have (p : Prog Q R α) (t) : Prod.fst <$> ((p.serve (mapping R I f).host ()).bind fun r => .ret (f r.1)).serve (Common.keeps (mapping R I f).ν) t = f <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact this _ _
theorem bounds_map {o : Q → Bool} {A : I → Prog Q R α} {v : Gains} (h : v.Bounds o A) (f : α → β) : v.Bounds o fun i => f <$> A i := by
  rw [← mapping_run, ← under_id v]
  refine (tools.passes _ _ _ _ _ _ _ _ (mapping R I f) o o id fun x _ u => ⟨.ask (.inl x) .ret, rfl, fun k => And.intro u ⟨le_rfl, fun _ => trivial⟩⟩).1 ⟨()⟩ A v 0 (fun i => ?_) h
  show (mapping R I f).Mine o _ (A i) () 0
  induction A i with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih =>
    show ite _ _ _
    split
    · exact ih
    · rename_i u; exact ⟨show (o x).toNat ≤ 0 by simp [u], fun r => show (mapping R I f).Mine o _ (k r) () (0 - (o x).toNat) by rw [Nat.zero_sub]; exact ih r⟩
theorem calls_imp {c c' : Q → Bool} {p : Prog Q R α} (h : Law.Calls c p 0) (u : ∀ x, c' x = true → c x = true) : Law.Calls c' p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    have e : c x = false := by simpa using h.1
    have e' : c' x = false := Bool.eq_false_iff.2 fun w => by simp [u x w] at e
    exact ⟨by simp [e'], fun r => by simpa [e'] using ih r (by simpa [e] using h.2 r)⟩
/-- The steps that other files prove. -/
structure Steps : Prop where
  (drops : Drops) (certified : Certified) (enters : Enters) (tamed : Tamed) (guards : Guards) (turns : Turns)
  short : ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n z, G.Ok → Leaves (·.2.length ≤ 21 * n) (B.traced dec n z)
  tally : ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n z, Tally (!·.isOracle) G.n (B.traced dec n z) 0 fun y k => y.1.2.length ≤ k
variable {dec : Reader G} {B : Cheaters D} {n M : ℕ} {v : Gains}
abbrev clashing (b : Bool) (A : Threshold.Adversary (layered D) (α × List (Read G))) : ℝ :=
  (Game.on (Oracle.law G) (start' D) (model D).answer fun y g => anyOf (Read.test b fun i => (g.state i).1.2.1) y.2).chance A
theorem joined_eq (h : Steps) : B.joined dec n = fun z => Prod.fst <$> B.traced dec n z := funext fun z => (h.drops G V D dec B n z).symm
theorem mono_of (h : Grows v) : Mono v := ⟨h.1, h.2.1, fun n n' μ l m => (h.2.2 n n' μ l m).1⟩
theorem sums_near (h : Steps) (hG : G.Ok) (b : Bounded dec B n M v) : Near (clashing false (B.joined dec n)) (sought v G M) (veiled v G M).1 (veiled v G M).2 := by
  have fits : Fits (B.traced dec n) M := ⟨b.sends, fun z => leaves_imp (h.short G V D dec B n z hG) fun _ u => u.trans b.short, h.tally G V D dec B n⟩
  obtain ⟨tame, gains⟩ := h.tamed G V _ D _ M v hG fits
  have e : clashing false (B.joined dec n) = (Game.on (Oracle.law G) (start' D) (model D).answer
      fun y g => anyOf (Read.test false fun i => (g.state i).1.2.1) y.1.2).chance (B.traced dec n) := by
    rw [joined_eq h, clashing, chance_on, chance_on]
    simp only [Hop.play, serve_map, bind_map_left]
  have a₁ := h.enters G V _ D _ fun o => h.certified G V D dec B n o hG
  have a₂ := toTables G _ v _ (mono_of b.grows) (gains b.bounds) tame
  have a₃ := toLogged G _ v _ (mono_of b.grows) (gains b.bounds) tame
  have a₄ := h.guards G V _ D (B.traced dec n)
  have a₅ := h.turns G _ (calls_imp tame.narrow fun x u => by
    rcases x with _ | _ | _ | _ | _ | ⟨i, x⟩
    any_goals cases u
    cases x <;> simp_all)
  have a₆ := seeks G V _ D _ M v hG fits b.bounds
  rw [e]
  exact (Real.sqrt_le_sqrt a₁).trans (near_up a₂ le_rfl (by dsimp only [veiled]; linarith))
/-- If at each table a win shows a clash or the event E, it costs E and the two kinds of clashes. -/
theorem split_three {A : Threshold.Adversary (layered D) (α × List (Read G))} (W E : α × List (Read G) → Config (layered D) → Prop)
    (h : ∀ o : Table G, ∀ y ∈ (fixed o ((model D).play G.corrupt A)).support, W y.1 y.2 → (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨ E y.1 y.2) :
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (W y g)) A ≤ (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (E y g)) A +
      (clashing false A + clashing true A) := by
  have := countable_oracle (G := G)
  rw [adv_eq', adv_eq']
  simp only [clashing, chance_on, play_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩⟩) ?_
  refine three _ _ _ _ _ fun o => ?_
  simp only [fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases m : y ∈ (fixed o ((model D).play G.corrupt A)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  by_cases w : W y.1 y.2
  swap; · exact le_of_eq_of_le (by show PMF.pure (@decide _ (propDecidable _)) true = 0; simp [w]) zero_le
  refine (PMF.coe_le_one _ _).trans ?_
  rcases h o y m w with ⟨x, mx, u⟩ | u
  · obtain ⟨b, e⟩ := test_true o _ u
    obtain ⟨r, e', u⟩ := any_true o (test_sure o (fun i => (y.2.state i).1.2.1) b) y.1.2
    cases u x mx e
    cases b <;> rw [e', PMF.pure_apply_self]
    exacts [le_add_left le_self_add, le_add_left le_add_self]
  · refine le_add_right (le_of_eq ?_)
    show 1 = PMF.pure (@decide _ (propDecidable _)) true
    rw [@decide_eq_true _ (propDecidable _) u, PMF.pure_apply_self]
theorem joined_fits (h : Steps) (b : Bounded dec B n M v) :
    v.Bounds Threshold.Move.isOracle (B.joined dec n) ∧ Common.Sends Threshold.Move.isOracle (B.joined dec n) M := by
  rw [joined_eq h]; exact ⟨bounds_map b.bounds _, fun z => Law.calls_map.2 (b.sends z)⟩
theorem root_add {a b c : ℝ} (h : a ≤ b + c) : √a ≤ √b + √c := Real.sqrt_le_iff.2 ⟨by positivity, by
  have := Real.sq_sqrt' (x := b); have := Real.sq_sqrt' (x := c); have := le_max_left b 0; have := le_max_left c 0
  nlinarith [mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]⟩
/-- The three parts of the chance. -/
theorem parts (h : Steps) (sure : Sure) (lined : LinedBelow) (carry : Carries) {bad : RunSummary G → Prop} (fine : ∀ y, Fine y → ¬ bad y) {n₀ M₀ S₀}
    (hG : G.Ok) (room : Sessions.Room D.driver n₀ M₀ S₀ M) (reads : Reads D dec) (told : Reported D) (b : Bounded dec B n M v) : ∃ u w : ℝ,
    odds dec B n bad ≤ (u + v.collide 1 (n₀ + own G M) (1 / 2 ^ 512)) + w ∧ Near u (blameError G) (rootTerm v G (n₀ + own G M) M) (addedTerm v G (n₀ + own G M) M) ∧
      Near w (sought v G M) (veiled v G M).1 (veiled v G M).2 := by
  obtain ⟨hv, hM⟩ := joined_fits h b
  refine ⟨_, _, ?_, carry lined G V _ D (B.joined dec n) n₀ M₀ S₀ M v hG room told b.grows hv hM, sums_near h hG b⟩
  have c := clash_le hG true b.grows hv hM (Nat.le_add_left _ n₀) (tally_joined dec B n)
  have := split_three (A := B.joined dec n) (fun y g => bad y.1 ∧ y.1.1 ∈ g.log.pub.1 ∧ Budget g.log) (fun _ g => Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log)
    fun o y m w => ((sure G V D dec B n o hG reads told y m w.2.1).resolve_left fun u => fine _ u w.1).imp_right fun u => ⟨u, w.2.2⟩
  simp only [if_true] at c
  unfold odds; unfold clashing at this ⊢; linarith
theorem added_pos (h : Grows v) (c M : ℕ) : 0 ≤ rootTerm v G c M ∧ 0 ≤ blameError G + addedTerm v G c M := by
  have e₁ (μ : ℝ) (m : 0 ≤ μ) := h.1 c c μ μ le_rfl m le_rfl; have e₂ (μ : ℝ) (m : 0 ≤ μ) := h.2.1 c c M μ le_rfl m
  have m₀ : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have m₁ : (0 : ℝ) ≤ 1 / 2 ^ 384 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  have six : (0 : ℝ) ≤ 6 := by norm_num
  have q (a : ℝ) (k : ℕ) (h : 0 ≤ a) : 0 ≤ a / 2 ^ k := div_nonneg h (pow_nonneg zero_le_two _)
  exact ⟨add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.1) (e₂ _ m₁).2.2.1) (e₁ _ m₁).2.2.1,
    add_nonneg (add_nonneg (mul_nonneg zero_le_two (q _ _ (Nat.cast_nonneg _))) (q _ _ (Nat.cast_nonneg _)))
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.2) (e₂ _ m₁).2.2.2) (e₁ _ m₁).2.2.2)
        (q _ _ (mul_nonneg six (sq_nonneg _)))) (h.2.2 c c _ le_rfl (q _ _ zero_le_one)).2) (q _ _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))⟩
theorem rare_tight (h : Steps) (sure : Sure) (lined : LinedBelow) (carry : Carries) {bad : (G : Setup) → RunSummary G → Prop}
    (fine : ∀ G : Setup, G.Ok → ∀ y, Fine y → ¬ bad G y) : RareTight bad := fun G V D dec B n n₀ M₀ S₀ M v hG room reads told b => by
  intro c
  obtain ⟨u, w, a, x, y⟩ := parts h sure lined carry (fine G hG) hG room reads told b
  have p := (b.grows.2.2 c c (1 / 2 ^ 512) le_rfl (by positivity)).2
  have := near_next (near_le (le_refl (u + v.collide 1 c (1 / 2 ^ 512)))) x p (added_pos b.grows c M).1 (added_pos b.grows c M).2
  refine (root_add a).trans (add_le_add (this.trans (le_of_eq ?_)) y)
  rw [zero_add, add_assoc]
theorem fine_names (G : Setup) (ok : G.Ok) (y : RunSummary G) (f : Fine y) : ¬ ((∃ i ∈ y.2.1.blamed, i ∉ G.corrupt) ∨
    (∃ e ∈ y.2.1.disputes, Disjoint e G.corrupt) ∨ ∃ x ∈ y.2.2.1, ¬ x.2.Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1) := by
  obtain ⟨h1, h2⟩ := MoulinMajority.sure G y.1.committee G.corrupt _ y.2.1 ok (by rw [inter_comm]; exact (ok.2 _).2.1)
    (f.2.1.life .start fun x hx => (f.2.2 x hx).2.grow (subset_univ _))
  rintro (⟨i, hi, e⟩ | ⟨e, he, d⟩ | ⟨x, hx, e⟩)
  exacts [e (h1 i hi), h2 e he d, e (f.2.2 x hx).2]
theorem fine_lasts (G : Setup) (ok : G.Ok) : ∀ y : RunSummary G, Fine y → ¬ (fun (key, p, l, missed) =>
    let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
    K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none) : RunSummary G → Prop) y :=
  fun ⟨key, p, l, missed⟩ ⟨ne, lived, h⟩ => by
  rintro ⟨few, bad⟩
  have big : G.threshold key.committee ≤ #(G.members key.committee) := ((ok.2 key.committee).2.2.resolve_left ne.ne_empty).2.1
  obtain ⟨-, h1, h2⟩ := bounded G key.committee (G.corrupt ∩ G.members key.committee) ((G.corrupt ∪ missed) ∩ G.members key.committee) _ p ok ne
    (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (ok.2 _).2.1)
    (by omega) (lived.life .start fun x hx => (h x hx).2.on (h x hx).1)
  rcases bad with e | ⟨z, e⟩
  · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
  · have := h1 z; rw [e] at this; cases this
theorem dropsLog (h : Steps) : DropsLog := fun G V D dec B n => ⟨h.drops G V D dec B n, fun q M hq hM short => by
  rw [joined_eq h] at hq hM
  exact ⟨gainsGrow.1 q, (tools.meets _ _ _ _ _).1 _ q fun z => Law.calls_map.1 (hq z), fun z => Law.calls_map.1 (hM z), short⟩⟩
variable (h : Steps) (sure : Sure) (lined : LinedBelow) (carry : Carries)
include h sure lined carry
theorem names_tight : NoHonestBlamedTight := rare_tight h sure lined carry fun G ok y f => fine_names G ok y f
theorem lasts_tight : FailedSetsBoundedTight := rare_tight h sure lined carry fine_lasts
theorem classical_of {bad : RunSummary G → Prop} (fine : ∀ y, Fine y → ¬ bad y) {n₀ M₀ S₀ q} (hG : G.Ok) (room : Sessions.Room D.driver n₀ M₀ S₀ M)
    (reads : Reads D dec) (told : Reported D) (b : Bounded dec B n M (.counted q)) : odds dec B n bad ≤ blameError G + classicalTerm G q (n₀ + own G M) M := by
  obtain ⟨u, w, a, x, y⟩ := parts h sure lined carry fine hG room reads told b
  have zero {a b e : ℝ} {x : ℝ} (z : x = 0) (p : 0 ≤ b + e) (u : Near a b x e) : a ≤ b + e := by
    rw [z] at u; exact (Real.sqrt_le_sqrt_iff p).1 (u.trans_eq (add_zero _))
  have x' := zero (by simp [rootTerm, Gains.counted]) (added_pos b.grows _ M).2 x
  have y' := zero (by simp [veiled, Gains.counted]) (add_nonneg (le_max_left ..) (by
    have := (b.grows.2.2 (own G (widened G M)) _ (1 / 2 ^ 512) le_rfl (by positivity)).2
    have := (b.grows.1 (own G (widened G M)) _ (secrets G (widened G M) / 2 ^ 512) _ le_rfl (by positivity) le_rfl).2.2.2
    dsimp only [veiled]; positivity) : 0 ≤ sought (.counted q) G M + (veiled (.counted q) G M).2) y
  refine a.trans ?_
  dsimp only [classicalTerm]; linarith
theorem classical_tight : TrueFindingsClassical := fun G V D dec B n _ _ _ q M hG room reads told hq hM short =>
  classical_of h sure lined carry (fine_names G hG) hG room reads told ((dropsLog h G V D dec B n).2 q M hq hM short)
theorem classical_lasts : FailedSetsClassical := fun G V D dec B n _ _ _ q M hG room reads told hq hM short =>
  classical_of h sure lined carry (fine_lasts G hG) hG room reads told ((dropsLog h G V D dec B n).2 q M hq hM short)
omit sure lined carry in
theorem sound_tight (apart : SureApart) : SoundWithoutBudgetTight := fun G V D dec B n M v hG reads b => by
  obtain ⟨hv, hM⟩ := joined_fits h b
  have c := clash_le hG true b.grows hv hM le_rfl (tally_joined dec B n)
  have := split_three (A := B.joined dec n) (fun y _ => ∃ x ∈ y.1.2.2.1,
    ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.1.committee G.corrupt (G.corrupt ∪ y.1.2.2.2) x.1) (fun _ _ => False) fun o y m ⟨x, mx, w⟩ =>
      .inl ((apart G V D dec B n o hG reads y m).resolve_right fun u => w (u x mx))
  have z := never (B.joined dec n)
  simp only [if_true] at c
  exact (root_add (c := clashing false (B.joined dec n)) (by unfold clashing at this ⊢; linarith)).trans (add_le_add le_rfl (sums_near h hG b))
omit h sure lined carry in
theorem price_pos (g : Grows v) : 0 ≤ sought v G M + (veiled v G M).2 := add_nonneg (le_max_left ..) (by
  have := (g.2.2 (own G (widened G M)) _ (1 / 2 ^ 512) le_rfl (by positivity)).2
  have := (g.1 (own G (widened G M)) _ (secrets G (widened G M) / 2 ^ 512) _ le_rfl (by positivity) le_rfl).2.2.2
  dsimp only [veiled]; positivity)
omit sure lined carry in
theorem sound_classical (apart : SureApart) : SoundClassical := fun G V D dec B n q M hG reads hv hM short => by
  have b := (dropsLog h G V D dec B n).2 q M hv hM short
  have c := clash_le hG true b.grows (joined_fits h b).1 hM le_rfl (tally_joined dec B n)
  have := split_three (A := B.joined dec n) (fun y _ => ∃ x ∈ y.1.2.2.1,
    ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.1.committee G.corrupt (G.corrupt ∪ y.1.2.2.2) x.1) (fun _ _ => False) fun o y m ⟨x, mx, w⟩ =>
      .inl ((apart G V D dec B n o hG reads y m).resolve_right fun u => w (u x mx))
  have z := never (B.joined dec n)
  simp only [if_true] at c
  have y := sums_near h hG b
  rw [show (veiled (.counted q) G M).1 = 0 by simp [veiled, Gains.counted]] at y
  have y' := (Real.sqrt_le_sqrt_iff (price_pos b.grows)).1 (y.trans_eq (add_zero _))
  unfold clashing at this y'
  refine le_trans ?_ (add_le_add c y')
  linarith
omit h sure lined carry in
theorem figures : Figures := fun G e => by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  iterate 6 simp only [classicalTerm, sought, veiled, addedTerm, widened, own, secrets, Gains.counted, e]; norm_num
  simp only [sought, widened, own, Gains.quantum, e]
  refine max_le (by positivity) (le_trans (pow_le_pow_left₀ (by positivity) (add_le_add (root (k := 151) ?_) (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) 2) ?_) <;> norm_num
omit h sure lined carry in
theorem check_small {G : Setup} (r : G.maxRuns ≤ 2 ^ 64) : 0 ≤ checkError G ∧ checkError G ≤ 1 / 2 ^ 265 := by
  have : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast r
  unfold checkError
  exact ⟨by positivity, (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)⟩
omit h sure lined carry in
theorem whole_figures : WholeFigures := by
  refine ⟨fun G e r => ⟨fun v w => ?_, ?_, ?_, fun k => ?_, fun k => ?_, ?_, ?_⟩, fun q d h n μ m => ?_⟩
  · have c : (0 : ℝ) ≤ v.collide 1 (own G (widened G (2 ^ 56))) (1 / 2 ^ 512) := (w.2.2 _ _ _ le_rfl (by positivity)).2
    have u := (w.1 (own G (widened G (2 ^ 56))) _ (secrets G (widened G (2 ^ 56)) / 2 ^ 512) _ le_rfl (by positivity) le_rfl).2.2.2
    have s : (0 : ℝ) ≤ 3 * secrets G (widened G (2 ^ 56)) ^ 2 / 2 ^ 513 := by positivity
    have g : (1 : ℝ) / 2 ^ 186 ≤ (widened G (2 ^ 56) : ℕ) * (G.n : ℝ) / 2 ^ 256 := by simp only [widened, e]; norm_num
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by norm_num) u) s) g) c
  · simp only [Gains.counted, own, e]; norm_num
  · simp only [sought, veiled, widened, own, secrets, Gains.counted, e]; norm_num
  iterate 2
    obtain ⟨a, b⟩ := check_small r
    have c : classicalTerm G (2 ^ 180) (2 ^ 180 + own G (2 ^ 56)) (2 ^ 56) ≤ 1.2 / 2 ^ 147 := by
      simp only [classicalTerm, sought, veiled, addedTerm, widened, own, secrets, Gains.counted, e]; norm_num
    unfold blameError; rw [k]
    exact ⟨le_add_of_nonneg_of_le (mul_nonneg zero_le_two a) (by norm_num),
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b zero_le_two) le_rfl) c).trans (by norm_num)⟩
  iterate 2 simp only [soundTerm, sought, veiled, widened, own, secrets, Gains.counted, e]; norm_num
  have i : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
  simp only [Gains.quantum, Nat.cast_one, i, one_mul]
  have p : (0 : ℝ) ≤ 2 * ((d : ℝ) + h) * (q + h) := by positivity
  have a : (2 * √(2 * ((d : ℝ) + h) * (q + h))) ^ 2 ≤ (2 * √(2 * ((d : ℝ) + h) * (q + h)) + n) ^ 2 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_pow, Real.sq_sqrt p] at a
  calc 8 * ((d : ℝ) + h) * ((q : ℝ) + h) ^ 2 * μ = (2 ^ 2 * (2 * ((d : ℝ) + h) * (q + h))) * (((q : ℝ) + h) * μ) := by ring
    _ ≤ _ := mul_le_mul a (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) m) (by positivity) (by positivity)
end MoulinMajority.Sealed.Identify.Seek
