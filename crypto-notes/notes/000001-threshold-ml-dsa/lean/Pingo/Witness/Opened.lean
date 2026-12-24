import Pingo.Witness.ProgramsWon
import Pingo.Rate.Witness.Rate
import Pingo.Refused.Main
import Common.Tools.Challenge
import Common.Tools.Rounding
import Common.Tools.GaussTail
import JointTest.Proof.CosetMoment

/-! # Pingo: the games with the engine are won under the dealers of the claims

A signature with the nonce zero is valid under each short key: the response is the challenge times the first part of the key, and no hint
is set. Two adversaries form it, with four calls of the hash and no step of an honest party. One finds a short key by search, so its work
has no bound. It wins the games of the claims with a number for the rate, under their own dealers, so these bounds cannot do without the
two advantages. The other adds up the shares in the stores of an active set, and does nothing else that takes work. On the five rows on a ramp with
turns it wins in each model that bears these stores, so there the bound on corrupt parties cannot be raised to the size of an active set. No claim counts work. -/
noncomputable section
namespace Pingo.Witness.Opened
open Classical Finset Real Common Common.Threshold Pingo.Coin Pingo.Looped JointTest Pingo.Ramp Pingo.Witness.Programs
open scoped ENNReal

/-- A key under which the nonce zero signs. -/
def Short (s : Pair) : Prop := size s.1 ≤ 10000 ∧ size s.2 ≤ 1200

theorem signs {s : Pair} (hs : Short s) (A : Mat) (o : Out) : let z := Common.scale (sampleInBall o) (modq s.1)
    size (centred z) < 524288 - 196 ∧
    (fun i => useHint false ((A.app z - Common.scale (sampleInBall o) fun i => ((Common.high (Common.image A s) i).val * 2 ^ 13 : Fq)) i)) = 0 := by
  intro z
  refine ⟨(size_scale_challenge o ((size_centred_modq _).trans hs.1)).trans_lt (by norm_num), ?_⟩
  have e : A.app z - Common.scale (sampleInBall o) (scaleUp (Common.high (Common.image A s))) =
      0 + Common.scale (sampleInBall o) (modq (Common.low (Common.image A s)) - modq s.2) := by
    rw [zero_add, Common.app_scale, ← Common.scale_sub, ← sub_scaleUp_high, Common.image]
    generalize A.app (modq s.1) = u, modq s.2 = v, scaleUp _ = w
    exact congrArg _ (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have l : size (lowBits 0) = 0 := size_eq_zero.2 (funext fun _ => (by decide : (decompose 0).2 = 0))
  have b := size_scale_challenge o ((Common.size_sub _ _).trans
    (add_le_add ((size_centred_modq _).trans (size_low_le (Common.image A s))) ((size_centred_modq _).trans hs.2)))
  refine (funext fun i => (highBits_form _ i).symm).trans ((congrArg highBits e).trans ((highBits_stable (by omega)).trans
    (funext fun _ => (highBits_form ..).trans (by decide : useHint false 0 = 0))))

theorem pr_ge {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : PMF α) (p' : PMF β) (k : α → β → Prog Z V Prop)
    (E : β → Prop) {ε : ℝ} (h0 : 0 ≤ ε) (rare : mean p' (fun b => ind (¬ E b)) ≤ .ofReal ε)
    (h : ∀ g a, ∀ b ∈ p'.support, E b → Under g id (k a b)) :
    1 - ε ≤ (Env.random ν).Pr (.draw p fun a => .draw p' (k a)) := by
  rw [Env.Pr, Env.law_random, ← mean_ind_true]
  have a : mean p' (fun b => ind (E b)) ≤ mean (Common.lazy ν (.draw p fun a => .draw p' (k a)) fun _ => none) ind := by
    simp only [Common.lazy, mean_bind]
    refine (mean_const p _).ge.trans (mean_mono _ fun a _ => mean_mono _ fun b hb => ?_)
    by_cases e : E b
    · refine (ind_pos e).trans_le ((mean_const _ _).ge.trans (mean_mono _ fun x hx => ?_))
      exact (ind_pos (show x from lazy_sure ν _ _ (fun g _ => h g a b hb e) x hx)).ge
    · rw [ind_neg e]; exact zero_le
  have s := congrArg ENNReal.toReal (mean_ind_add_not p' E)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at s
  have r := ENNReal.toReal_le_of_le_ofReal h0 rare
  have t := ENNReal.toReal_mono (mean_ind_ne_top _ id) a
  simp only [id] at t
  linarith

variable {Γ : Family} (κ : Arith Γ)
/-- What an adversary sees at the start. -/
abbrev Start := Public Γ.X × (Party Γ → Option (Signer κ))
/-- The signature with the nonce zero, from a guess at the first part of the key. -/
def opener (find : Start κ → Vec 5 Fq) (m : Bytes) : Adversary (whole κ) (Forgery (types Γ)) := fun v => do
  let mu ← digest (hashW κ) v.1.key.pk (format ([], m)); let o ← hashW κ (mu ++ w1Encode 0); let c ← hashW κ (take 48 o)
  pure ⟨holding v.1, ([], m), take 48 o, Common.scale (sampleInBall c) (find v), fun _ => false⟩
theorem opener_covers (find m) : (⟨4, 0, 0, 0, 0, 0, 0⟩ : Budget).Covers (opener κ find m) := fun v => by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by simp [Move.isOracle, plainStep], fun _ => ⟨by simp [Move.isOracle, plainStep], fun _ =>
    ⟨by simp [Move.isOracle, plainStep], fun _ => ⟨by simp [Move.isOracle, plainStep], fun _ => trivial⟩⟩⟩⟩
/-- A search over all short keys. -/
def search (v : Start κ) : Vec 5 Fq := modq (epsilon fun s : Pair => Short s ∧ Common.image v.1.key.1.2 s = v.1.key.2).1
/-- The sum of the shares in the stores of the set, less a public vector. -/
def gathered (off : Γ.X → Vec 5 Fq) (A : Finset (Party Γ)) (v : Start κ) : Vec 5 Fq :=
  ∑ i ∈ A, (v.2 i).elim 0 (fun x => (x.state.part A).share) - off v.1.more

/-- The game of `Contents.wholeForgery` in a model that bears `g` corrupt parties. -/
def bearing (g : ℕ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) : ℝ := κ.rom.Pr do
  let M : Model (whole κ) := .static fun _ => g
  let (pub, state, shared) ← (whole κ).setup
  let (f, w, B) ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve
    (noting M.answer fun x a w => Contents.bindings (whole κ) (·.plain) (fun i => (w.state i).state.desk) x a)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, ∅)
  pure ((← M.valid w.log 4 f) ∧ ¬ ∃ x : Content Γ, x.msg = f.msg ∧ x.Complete C B)
theorem bearing_f (C A) : bearing κ Γ.row.f C A = Contents.wholeForgery Γ κ C A := rfl

theorem protects {g : ℕ} {C : Finset (Party Γ)} (p : Public Γ.X) (few : #C ≤ g) (lt : #C < Γ.row.T) :
    (Model.static fun _ => g : Model (whole κ)).Protects ⟨p, C.toList.map .corrupt⟩ (strictAt 4) (holding p) := by
  set M : Model (whole κ) := .static fun _ => g
  have hon (h c) : M.Honest (⟨p, C.toList.map .corrupt⟩ : Log (whole κ)) h c ↔ c ∉ C := by
    simp [M, Model.Honest, Log.Party, Model.static, Log.Corrupt]
  refine ⟨.inl rfl, fun k hk => ?_⟩
  obtain rfl : k = holding p := by
    induction hk with
    | first => rfl
    | next _ a ih =>
      subst ih
      obtain ⟨aux, e⟩ := a
      have e' : M.Enough _ (holding p) _ := e
      rw [Model.Enough] at e'
      refine absurd (e'.trans (card_le_card (t := C) fun i hi => ?_)) lt.not_ge
      simpa [hon, Log.Party, Log.Started] using (mem_filter.1 hi).2
  have : #{c ∈ (holding p : Holding (types Γ)).com.parties | ¬ M.Honest (⟨p, C.toList.map .corrupt⟩ : Log (whole κ)) (holding p) c} ≤ #C :=
    card_le_card fun i hi => by simpa [hon] using (mem_filter.1 hi).2
  exact ⟨this.trans_lt lt, this.trans few⟩

theorem hashed {α : Type} {M : Model (whole κ)} {t y k w r}
    (h : ∀ o : Out, o = t (.inl (.other (.fips y))) → Under t id (Prog.serve (α := α) (noting M.answer fun x a w =>
      Contents.bindings (whole κ) (·.plain) (fun i => (w.state i).state.desk) x a) (k o) (w, ∅) >>= r)) :
    Under t id (Prog.serve (noting M.answer fun x a w => Contents.bindings (whole κ) (·.plain) (fun i => (w.state i).state.desk) x a)
      (.ask (.oracle (.inl (.other (.fips y)))) k) (w, ∅) >>= r) := by
  have := h _ rfl
  rwa [← Set.union_empty ∅] at this

/-- The opener wins whenever it finds the first part of a short key under the public vector. -/
theorem opens {g : ℕ} {C : Finset (Party Γ)} (find m) (few : #C ≤ g) (lt : #C < Γ.row.T) {ε : ℝ} (h0 : 0 ≤ ε)
    (rare : mean Γ.deal (fun d => ind (¬ Short d.1)) ≤ .ofReal ε)
    (finds : ∀ a, ∀ d ∈ Γ.deal.support, Short d.1 → ∀ st : Party Γ → Signer κ, (∀ i, (st i).state.part = d.2.2 i) →
      ∃ s, Short s ∧ Common.image a.2 s = Common.image a.2 d.1 ∧
        find (⟨(a, Common.image a.2 d.1), d.2.1⟩, fun i => if i ∈ C then some (st i) else none) = modq s.1) :
    1 - ε ≤ bearing κ g C (opener κ find m) := by
  refine pr_ge _ (unif (Rho × Mat)) Γ.deal _ (fun d => Short d.1) h0 rare fun t a d hd short tapes _ fair _ pages _ => ?_
  obtain ⟨s, hs, e, f⟩ := finds a d hd short
    (fun i => { state := ⟨⟨(a, Common.image a.2 d.1), d.2.1⟩, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩ }) fun _ => rfl
  show Under t id (Prog.serve (noting (Model.static fun _ => g : Model (whole κ)).answer _) (opener κ find m _) (_, ∅) >>= _)
  refine hashed κ fun _ _ => hashed κ fun _ _ => hashed κ fun o ho => hashed κ fun c hc => ?_
  have v := signs hs a.2 c
  rw [e, ← f] at v
  refine ⟨⟨⟨Nat.zero_lt_succ _, ⟨v.1, ?_⟩, by simp [Common.weight]⟩, protects κ _ few lt⟩, fun ⟨x, _, all⟩ => ?_⟩
  · subst_vars
    refine congrArg (take 48) (congrArg (fun y => (t (.inl (.other (.fips y))) : Out)) (congrArg₂ (· ++ ·) rfl (congrArg w1Encode ?_)))
    exact v.2.symm
  · obtain ⟨j, hj⟩ := Witness.Contents.some_honest lt x.L
    exact all j hj

theorem search_finds (C : Finset (Party Γ)) (a : Rho × Mat) (d : Pair × Dealt Γ) (short : Short d.1) (st : Party Γ → Signer κ) :
    ∃ s, Short s ∧ Common.image a.2 s = Common.image a.2 d.1 ∧
      search κ (⟨(a, Common.image a.2 d.1), d.2.1⟩, fun i => if i ∈ C then some (st i) else none) = modq s.1 :=
  have h := epsilon_spec (p := fun s : Pair => Short s ∧ Common.image a.2 s = Common.image a.2 d.1) ⟨_, short, rfl⟩
  ⟨_, h.1, h.2, rfl⟩

/-! ## A key on a ramp is short -/
theorem sum_tail {ι β : Type} [Fintype ι] (p : PMF β) (φ : β → ℤ) {v : ℕ} (hv : 0 < v) {T : ℝ} (hT : 0 ≤ T)
    (law : ∀ g : ℤ → ℝ≥0∞, mean p (fun x => g (φ x)) = mean (gauss √v) g) (wide : 500 * (Fintype.card ι * v : ℝ) ≤ T ^ 2) (n : 0 < Fintype.card ι) :
    mean (indep fun _ : ι => p) (fun x => ind (T ≤ |((∑ i, φ (x i) : ℤ) : ℝ)|)) ≤ .ofReal (2 * exp (-250)) := by
  set W : ℝ := Fintype.card ι * v
  have W0 : 0 < W := by positivity
  have one (e : ℝ) (he : e ^ 2 = 1) : mean (indep fun _ : ι => p) (fun x => ind (T ≤ e * ((∑ i, φ (x i) : ℤ) : ℝ))) ≤ .ofReal (exp (-250)) := by
    refine (Gauss.chernoff _ _ (l := T / W) (K := (T / W) ^ 2 * W / 2) (by positivity) ?_).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    · have e1 (x : ι → β) : ENNReal.ofReal (exp (T / W * (e * ((∑ i, φ (x i) : ℤ) : ℝ)))) = ∏ i, .ofReal (exp (T / W * e * φ (x i))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, Int.cast_sum, mul_sum, mul_sum]
        simp only [mul_assoc]
      simp only [e1]
      rw [JointTest.Proof.mean_indep_prod (fun _ => p) fun _ b => .ofReal (exp (T / W * e * φ b))]
      refine (prod_le_prod' fun i _ => (law fun z => .ofReal (exp (T / W * e * z))).trans_le
        (Gauss.mgf_le (sqrt_pos.2 (by exact_mod_cast hv)).ne' _)).trans_eq ?_
      rw [prod_const, card_univ, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, sq_sqrt (Nat.cast_nonneg _), mul_pow, he]
      congr 2; simp only [W]; ring
    · have : (T / W) ^ 2 * W / 2 - T / W * T = -(T ^ 2 / (2 * W)) := by field_simp; ring
      rw [this, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le _ _ _).trans (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
  simpa using le_abs.1 hx

theorem widths : ∀ ρ ∈ rows, ρ.key = .ramp → let H := ρ.N.descFactorial (ρ.active - 1) / (ρ.active - 1).factorial
    0 < H ∧ 0 < (rampOf ρ).piece.1 ∧ 0 < (rampOf ρ).piece.2 ∧ 500 * (H * (rampOf ρ).piece.1) ≤ (1024 * 10000) ^ 2 ∧
    500 * (H * (rampOf ρ).piece.2) ≤ (1024 * 1200) ^ 2 := by decide +kernel

theorem ramp_short {ρ : Row} (row : ρ ∈ rows) (ramp : ρ.key = .ramp) (shape : Shape) :
    mean ((rampOf ρ).deal ρ shape) (fun d => ind (¬ Short d.2)) ≤ .ofReal (5632 * exp (-250)) := by
  obtain ⟨H, v1, v2, w1, w2⟩ := widths ρ row ramp
  have card : Fintype.card (Sets ρ.N (ρ.active - 1)) = ρ.N.descFactorial (ρ.active - 1) / (ρ.active - 1).factorial := by
    rw [Fintype.card_finset_len, Fintype.card_fin, Nat.choose_eq_descFactorial_div_factorial]
  simp only [Ramp.deal, Ramp.draw, mean_map', mean_bind', mean_pure', Draw.total, mean_const]
  have cut {n} (x : Vec n ℤ) (B : ℕ) (h : ¬ size (fun i => x i / 1024) ≤ B) : ∃ i ∈ univ, (1024 * B : ℝ) ≤ |(x i : ℝ)| := by
    rw [size_le_iff_abs, not_forall] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, mem_univ _, ?_⟩
    have : (1024 * B : ℤ) ≤ |x i| := by
      rw [abs_le] at hi; rw [le_abs]; omega
    exact_mod_cast this
  refine (mean_ind_mono _ (E' := fun s => (∃ i ∈ univ, (1024 * (10000 : ℕ) : ℝ) ≤ |((∑ V, (s V).1 i : ℤ) : ℝ)|) ∨
    ∃ i ∈ univ, (1024 * (1200 : ℕ) : ℝ) ≤ |((∑ V, (s V).2 i : ℤ) : ℝ)|) fun s _ h => ?_).trans ((mean_ind_or_le _ _ _).trans ?_)
  · refine (not_and_or.1 h).imp (fun h => ?_) fun h => ?_
    · simpa only [Prod.fst_sum, Finset.sum_apply] using cut _ _ h
    · simpa only [Prod.snd_sum, Finset.sum_apply] using cut _ _ h
  refine (add_le_add ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun i _ => sum_tail _ (fun x : Pair => x.1 i) v1 (by positivity)
      (fun g => ?_) (by rw [card]; exact_mod_cast w1) (card ▸ H)))
    ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun i _ => sum_tail _ (fun x : Pair => x.2 i) v2 (by positivity)
      (fun g => ?_) (by rw [card]; exact_mod_cast w2) (card ▸ H)))).trans_eq ?_
  · simp only [wide, Gauss.mean_gauss₂, mean_const]; exact Gauss.mean_each_coord _ i g
  · simp only [wide, Gauss.mean_gauss₂, Gauss.mean_each_coord _ i g, mean_const]
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← add_mul, ← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring

theorem given_short {ρ : Row} (row : ρ ∈ rows) (ramp : ρ.key = .ramp) (shape : Shape) (pass)
    (rate : 1 ≤ (((rampOf ρ).deal ρ shape).toOuterMeasure {d | pass d}).toReal * 2) :
    mean ((given ((rampOf ρ).deal ρ shape) pass).map Prod.swap) (fun d => ind (¬ Short d.1)) ≤ .ofReal (1 / 2 ^ 340) := by
  have half : (2 : ℝ≥0∞)⁻¹ ≤ ((rampOf ρ).deal ρ shape).toOuterMeasure {d | pass d} := by
    rw [← ENNReal.toReal_le_toReal (by simp) (event_ne_top _ _)]; simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; linarith
  rw [mean_map]
  refine (mean_law_le (ratioLe_given_of_le half) _).trans ?_
  rw [inv_inv]
  refine (mul_le_mul_right (ramp_short row ramp shape) _).trans ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have : exp (-250) ≤ (10 / 27) ^ 250 := by
    rw [show (-250 : ℝ) = (250 : ℕ) * -1 by norm_num, exp_nat_mul, exp_neg]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith [exp_one_gt_d9]
  refine le_trans (by gcongr) (show (2 * (5632 * (10 / 27) ^ 250) : ℝ) ≤ _ by
    rw [show (340 : ℕ) = 170 + 170 from rfl, pow_add]; norm_num)

/-- The dealers on a ramp of the claims with a number for the rate: the rule for `κ` and the test. -/
def dealers (ρ : Row) : List (Shape × ((Pair × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair → Prop)) :=
  [(Rate.rampRule ρ, AllPass ρ), (Rate.rampRule ρ, Rate.AllRanged ρ), (Ramp.program ρ (1024 * scale ρ), Spreads ρ)]
theorem dealers_short {ρ : Row} (row : ρ ∈ rows) (ramp : ρ.key = .ramp) : ∀ x ∈ dealers ρ,
    mean ((given ((rampOf ρ).deal ρ x.1) x.2).map Prod.swap) (fun d => ind (¬ Short d.1)) ≤ .ofReal (1 / 2 ^ 340) := by
  have r := Rate.rampRate ρ row ramp
  have up {x : ℝ} (h0 : 0 ≤ x) (h : 1 ≤ x * Rate.factor ρ) : 1 ≤ x * 2 := h.trans (mul_le_mul_of_nonneg_left (by linarith [r.2]) h0)
  simp only [dealers, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact given_short row ramp _ _ (up ENNReal.toReal_nonneg r.1)
  · exact given_short row ramp _ _ (up ENNReal.toReal_nonneg (Rate.rangedRate ρ row ramp))
  · exact given_short row ramp _ _ (up ENNReal.toReal_nonneg
      ((Ramp.Proof.same_rate row (Game.Ramp.checks ρ row ramp).2.2.1.1).symm ▸ r.1))

theorem strictly {Γ : Family} (κ : Arith Γ) (C A) {x : ℝ} (h : x ≤ Contents.wholeForgery Γ κ C A) : x ≤ Refused.strictWhole κ C A :=
  h.trans ((Refused.Main.stricter Γ C).2 κ A)

/-- **Control: the advantages are needed on a ramp.** Under each of these dealers, for all points, strings, draws and rules of steering, a search
for a short key wins with four calls of the hash, but for the chance `2⁻³⁴⁰`. -/
theorem ramp_searched {ρ : Row} (row : ρ ∈ rows) (ramp : ρ.key = .ramp) (places tw draws rules) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f)
    (m : Bytes) : ∀ x ∈ dealers ρ,
    let Γ : Family := ⟨ρ, places, tw, draws, Pair, (given ((rampOf ρ).deal ρ x.1) x.2).map Prod.swap, rules⟩
    ∀ κ : Arith Γ, (⟨4, 0, 0, 0, 0, 0, 0⟩ : Budget).Covers (opener κ (search κ) m) ∧
      1 - 1 / 2 ^ 340 ≤ Contents.wholeForgery Γ κ C (opener κ (search κ) m) ∧
      1 - 1 / 2 ^ 340 ≤ Refused.strictWhole κ C (opener κ (search κ) m) := by
  intro x hx Γ κ
  have size := (Coin.Proof.rowSizes.2 ρ row).corrupt
  have won : 1 - 1 / 2 ^ 340 ≤ Contents.wholeForgery Γ κ C (opener κ (search κ) m) :=
    bearing_f κ C _ ▸ opens κ _ m few (show #C < ρ.T by omega) (by positivity) (dealers_short row ramp x hx)
      fun a d _ s st _ => search_finds κ C a d s st
  exact ⟨opener_covers κ _ m, won, strictly κ C _ won⟩

/-- **The same on the row of stock pieces**, with chance one. -/
theorem stock_searched {ρ : Row} (row : ρ ∈ rows) (stock : ρ.key = .stock) (places tw draws rules) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f)
    (m : Bytes) :
    let Γ : Family := ⟨ρ, places, tw, draws, Unit, (given (Rate.stockPieces ρ).deal (AllPass ρ)).map Prod.swap, rules⟩
    ∀ κ : Arith Γ, (⟨4, 0, 0, 0, 0, 0, 0⟩ : Budget).Covers (opener κ (search κ) m) ∧
      Contents.wholeForgery Γ κ C (opener κ (search κ) m) = 1 ∧ 1 ≤ Refused.strictWhole κ C (opener κ (search κ) m) := by
  intro Γ κ
  suffices won : Contents.wholeForgery Γ κ C (opener κ (search κ) m) = 1 from
    ⟨opener_covers κ _ m, won, strictly κ C _ won.ge⟩
  have size := (Coin.Proof.rowSizes.2 ρ row).corrupt
  have ten : Fintype.card (Sets ρ.N ρ.f) = 10 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]; exact (by decide : ∀ ρ ∈ rows, ρ.key = .stock → ρ.N.choose ρ.f = 10) ρ row stock
  refine le_antisymm (Env.pr_le_one _ _) ((sub_zero 1).ge.trans (bearing_f κ C _ ▸ opens κ _ m few (show #C < ρ.T by omega) le_rfl
    (((mean_ind_eq_zero _ _).2 fun d hd => not_not.2 ?_).trans_le zero_le) fun a d _ s st _ => search_finds κ C a d s st))
  obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (support_given_subset he)
  have short (u) := Stock.key_short (show s u ∈ Stock.key.support from fun z => hs (by rw [indep_apply]; exact prod_eq_zero (mem_univ u) z))
  have sum (v : Sets ρ.N ρ.f → ℕ) (h : ∀ u, v u ≤ 4) : ∑ u, v u ≤ 40 := (sum_le_card_nsmul _ _ 4 fun u _ => h u).trans (by simp [ten])
  exact ⟨(congrArg Common.size Prod.fst_sum).trans_le ((size_sum_le _ _).trans ((sum _ fun u => (short u).1).trans (by norm_num))),
    (congrArg Common.size Prod.snd_sum).trans_le ((size_sum_le _ _).trans ((sum _ fun u => (short u).2).trans (by norm_num)))⟩

/-- **The search wins on the two coverings**, with chance one, for all permutations, rules for `κ` and tests of the dealer. The factor for the rate has no
bound there, so this shows a win and no more. -/
theorem cover_searched {ρ : Row} (row : ρ ∈ rows) (turn shape pass places tw draws rules) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (m : Bytes) :
    let Γ : Family := ⟨ρ, places, tw, draws, Unit, (given (listedCover ρ turn shape).deal pass).map Prod.swap, rules⟩
    ∀ κ : Arith Γ, Contents.wholeForgery Γ κ C (opener κ (search κ) m) = 1 := by
  intro Γ κ
  have size := (Coin.Proof.rowSizes.2 ρ row).corrupt
  refine le_antisymm (Env.pr_le_one _ _) ((sub_zero 1).ge.trans (bearing_f κ C _ ▸ opens κ _ m few (show #C < ρ.T by omega) le_rfl
    (((mean_ind_eq_zero _ _).2 fun d hd => not_not.2 ?_).trans_le zero_le) fun a d _ s st _ => search_finds κ C a d s st))
  obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (support_given_subset he)
  have small (u c) : |s u c| ≤ 4 := by
    have : interval (-4) 8 (s u c) ≠ 0 := fun z => hs (by
      rw [Cover.draw, indep_apply]; exact prod_eq_zero (mem_univ u) (by rw [each_apply]; exact prod_eq_zero (mem_univ c) z))
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    rw [← e, abs_le]; omega
  have sum (c) : |(∑ u, s u) c| ≤ 76 := by
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 4 fun u _ => small u c).trans ?_)
    have : (Ramp.masks ρ.N).length ≤ 19 := by unfold Ramp.masks; split_ifs <;> simp
    rw [card_univ, nsmul_eq_mul, show Fintype.card (listedCover ρ turn shape).ι = _ from Fintype.card_fin _]; omega
  exact ⟨size_le_iff_abs.2 fun i => (sum _).trans (by norm_num), size_le_iff_abs.2 fun i => (sum _).trans (by norm_num)⟩

/-- **Control: the bound on corrupt parties is needed.** In each model that bears an active set, an adversary that holds the stores of
this set adds up their shares, takes off the public fraction and wins with four calls of the hash, but for the chance `2⁻³⁴⁰`. On the five
rows on a ramp with turns such a set has fewer than `T` parties. -/
theorem stores_win {ρ : Row} (row : ρ ∈ rows) (ramp : ρ.key = .ramp) (places tw draws rules) {C : Finset (Fin ρ.N)} (many : #C = ρ.active)
    (turns : ρ.active < ρ.T) {g : ℕ} (borne : ρ.active ≤ g) (m : Bytes) : ∀ x ∈ dealers ρ,
    let Γ : Family := ⟨ρ, places, tw, draws, Pair, (given ((rampOf ρ).deal ρ x.1) x.2).map Prod.swap, rules⟩
    ∀ κ : Arith Γ, let A := opener κ (gathered κ (fun φ => (1024 : Fq)⁻¹ • modq φ.1) C) m
      (⟨4, 0, 0, 0, 0, 0, 0⟩ : Budget).Covers A ∧ 1 - 1 / 2 ^ 340 ≤ bearing κ g C A := by
  intro x hx Γ κ
  refine ⟨opener_covers κ _ m, opens κ _ m (show #C ≤ g by omega) (show #C < ρ.T by omega) (by positivity) (dealers_short row ramp x hx)
    fun a d hd s st hst => ⟨d.1, s, rfl, ?_⟩⟩
  obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  refine sub_eq_of_eq_add ((sum_congr rfl fun i hi => ?_).trans (Ramp.Proof.shares row e (support_given_subset he) C many))
  simp only [if_pos hi, Option.elim, hst]; rfl
theorem turns_exist : (rows.filter fun ρ => ρ.key = .ramp ∧ ρ.active < ρ.T).length = 5 := by decide
end Pingo.Witness.Opened
