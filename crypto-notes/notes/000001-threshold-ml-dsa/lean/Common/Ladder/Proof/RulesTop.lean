import Common.Ladder.Proof.RulesSim
import Common.OracleGames.Proof.Chains
/-! # The chain of games for the stock signer, by rules on oracles -/
noncomputable section
namespace Common.Ladder.Rules
open Classical Function Sim Hop
open scoped ENNReal
variable {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat)) (χ : PMF Pair)
  (L : ℕ) {γ : Type} (test : Test γ) (B : Asker V γ)

def realProg : WP V Prop := sample μ >>= fun a => sample χ >>= fun s => (B (pub (a, s))).serve (realStep L (a, s)) [] >>= fun r =>
  test.run hashW (pkOf (pub (a, s))) r.1 >>= fun v => pure (v ∧ test.fresh r.1 r.2)
def nmaProg : WP V Prop := sample μ >>= fun a => sample χ >>= fun s =>
  (Prod.fst <$> (B (pub (a, s))).serve (simHost ν L (pub (a, s))) []) >>= test.run hashW (pkOf (pub (a, s)))
def msisProg (B : Chosen (V := V)) : WP V Prop := sample μ >>= fun a => toMsisStrong ν χ L B a >>= fun x => pure ((x.1, x.2) ≠ 0 ∧
  a.2.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048182 ∧ size (centred x.2) ≤ 1047554)
abbrev dec (p : WP V Prop) : WP V Bool := (fun v => decide v) <$> p
variable {g : (x : Bytes ⊕ Z) → WR V x} {qs : ℕ}
omit [∀ z, Countable (V z)] in
theorem fx_dec (p : WP V Prop) : fx g (dec p) indB = fx g p ind := by
  rw [fx_map]; simp only [indB_decide]
omit [∀ z, Countable (V z)] in
theorem fx_msis (B : Chosen (V := V)) : fx g (dec (msisProg ν μ χ L B)) indB = mean (keys μ χ) fun k => simValue L g B (pub k) fun f T _ =>
    ind (Solves (fun x => g (.inl x)) (pub k) f T) := by
  rw [fx_dec, mean_keys]
  refine (fx_draw _ _ _).trans (mean_congr _ fun a _ => (fx_bind (toMsisStrong ν χ L B a) _ _).trans ?_)
  refine (fx_draw _ _ _).trans (mean_congr _ fun s _ => ?_)
  refine (fx_bind ((B (pub (a, s))).serve (simHost ν L (pub (a, s))) []) _ _).trans ((fx_simHost ν L ..).trans (congrArg _ ?_))
  funext f T l
  refine (fx_bind (recompute (seen ν T) (pkOf (pub (a, s))) f.1 f.2) _ _).trans ?_
  rw [recompute_eq, fx_bind, fx_digest (fx_over ν T), fx_bind, fx_over]
  exact (fx_ret _ _).trans ((fx_ret _ _).trans (fx_ret _ _))
variable {B} (hB : Sends Sum.isLeft B qs) (hχ : ∀ s ∈ χ.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4)
include hB
theorem step_real {p} (hp : ∀ g, fx g p indB = mean (keys μ χ) (redValue L test false (L * qs) g B)) :
    ch ν (dec (realProg μ χ L test B)) ≤ ch ν p + mean μ fun a => ind (1 < Regularity.fine a.2) := by
  refine ch_le' ν fun g => ?_
  rw [hp, fx_dec, mean_keys, ← mean_add]
  simp only [realProg, fx_bind, fx_sample, fx_real, fx_run fx_hashW, fx_pure]
  refine mean_mono _ fun a _ => ?_
  by_cases hA : Regularity.fine a.2 ≤ 1
  · refine le_add_right (mean_mono _ fun s _ => value_le (fun n _ _ t => t.2 = (fun _ => none) ∧ t.1 + L * n ≤ L * qs)
      (fun _ _ _ t r => ?_) (fun _ l _ t f r => ?_) (fun n l _ t msg φ φ' r h => ?_) _ (hB _)
      ⟨rfl, by simp⟩)
    · funext x; simp [semReal, semRed, rdF, r.1]
    · have : rdF (fun x => g (.inl x)) t.2 = fun x => g (.inl x) := by funext x; simp [rdF, r.1]
      rw [this]; exact ind_mono fun w => ⟨w.1, w.2, hA⟩
    · exact real_red (k := (a, s)) hA (r := L * n) (fun x s e b => h x () s ⟨e, b⟩) L t r.1
        (by have := r.2; rw [Nat.mul_succ] at this; omega)
  · rw [ind_pos (not_le.1 hA)]
    exact le_add_left (mean_le _ fun s _ => value_le_const (fun _ _ _ => ind_le_one _) (fun _ _ _ h => realLoop_le h L) _ _ _)
theorem step_boxes {m p p'} (hp : ∀ g, fx g p indB = mean (keys μ χ) (redValue L test true m g B))
    (hp' : ∀ g, fx g p' indB = mean (keys μ χ) (hidValue m L test true g B)) : ch ν p ≤ ch ν p' := by
  refine (ch_le' ν (d := 0) fun g => ?_).trans_eq (add_zero _)
  rw [hp, hp', add_zero]
  refine mean_mono _ fun k _ => value_le (fun _ _ s t => s.1 = t.1 ∧ rdF (fun x => g (.inl x)) s.2 = rdL (fun x => g (.inl x)) t.2)
    (fun _ _ _ _ r => r.2) (fun _ l s t f r => ?_) (fun n l s t msg φ φ' r h => ?_) _ (hB _) ⟨rfl, rfl⟩
  · rw [r.2]; exact le_rfl
  · exact red_hid (digestF_length ..) (fun x s t e e' => h x s t ⟨e, e'⟩) L s t r.1 r.2
include hχ in
theorem step_sim {p} (hp : ∀ g, fx g p indB = mean (keys μ χ) (hidValue (L * qs) L test false g B)) :
    ch ν p ≤ ch ν (play (simFirst μ χ) (simStep ν L) (simLast ν test) B) + ch ν (prefixed μ χ) := by
  refine (ch_le ν (d := 0) fun g => ?_).trans_eq (add_zero _)
  rw [hp, add_zero, fx_simPlay, prefixed, fx_bind, fx_sample, ← mean_add, mean_keys, mean_keys]
  refine mean_mono _ fun a _ => mean_mono _ fun s hs => ?_
  rw [fx_map, fx_hashW, indB_decide]
  by_cases c : take 64 (g (.inl (pkOf (pub (a, s))).encode)) = (pkOf (pub (a, s))).encode.take 64
  · rw [ind_pos c]
    exact le_add_left (value_le_const (fun _ _ _ => ind_le_one _) (fun _ _ _ h => hidLoop_le h L _) _ _ _)
  by_cases hA : Regularity.fine a.2 ≤ 1
  · refine le_add_right (value_le (fun n _ t T => rdL (fun x => g (.inl x)) (view false t.2) = rdL (fun x => g (.inl x)) T ∧
      t.1 + L * n ≤ L * qs) (fun _ _ _ _ r => r.1) (fun _ l t T f r => ?_) (fun n l t T msg φ φ' r h => ?_) _ (hB _)
      ⟨rfl, by simp⟩)
    · rw [fx_simLast, indB_decide, r.1]; exact ind_mono fun w => ⟨w, c⟩
    · exact hid_sim (k := (a, s)) hA (hχ s hs) (r := L * n) (fun x t T e b => h x t T ⟨e, b⟩) T L t r.1
        (by have := r.2; rw [Nat.mul_succ] at this; omega)
  · exact (value_le_const (c := 0) (fun _ _ _ => (ind_neg fun w => hA w.2.2).le) (fun _ _ _ h => hidLoop_le h L _) _ _ _).trans
      zero_le
variable {S : (Bytes → Out) → Pub → Bytes × γ → Written → Prop} (hS : ∀ {H p f l T}, Clash H (pkOf p) l ∨ Fine H (pkOf p) l T →
  wins test (rdL H T) p f l → Clear H (pkOf p) f l → test.val H (pkOf p) f ∨ S H p f T)
include hS
theorem step_end {p p'} (hp : ∀ g, fx g p indB ≤ mean (keys μ χ) fun k => simValue L g B (pub k) fun f T l =>
      ind (wins test (rdL (fun x => g (.inl x)) T) (pub k) f l ∧ Clear (fun x => g (.inl x)) (pkOf (pub k)) f l))
    (hp' : ∀ g, (mean (keys μ χ) fun k => simValue L g B (pub k) fun f T _ =>
      ind (S (fun x => g (.inl x)) (pub k) f T)) ≤ fx g p' indB) :
    ch ν p ≤ ch ν (dec (nmaProg ν μ χ L test B)) + ch ν p' := by
  refine (ch_le ν (d := 0) fun g => (hp g).trans (le_trans ?_ (add_le_add_left (add_le_add_right (hp' g) _) _))).trans_eq
    (add_zero _)
  have e : fx g (dec (nmaProg ν μ χ L test B)) indB = mean (keys μ χ) fun k => simValue L g B (pub k) fun f _ _ =>
      ind (test.val (fun x => g (.inl x)) (pkOf (pub k)) f) := by
    rw [fx_dec, mean_keys]
    refine (fx_draw _ _ _).trans (mean_congr _ fun a _ => (fx_draw _ _ _).trans (mean_congr _ fun s _ => ?_))
    refine (fx_bind (Prod.fst <$> (B (pub (a, s))).serve (simHost ν L (pub (a, s))) []) _ _).trans
      ((fx_map _ _ _).trans ((fx_simHost ν L ..).trans (congrArg _ ?_)))
    funext f T l; exact fx_run fx_hashW ..
  rw [e, add_zero, ← mean_add]
  refine mean_mono _ fun k _ => ?_
  unfold simValue
  rw [← value_add fun mu T φ φ' => simLoop_add _ mu T φ φ' L]
  refine value_le (fun _ l T T' => T = T' ∧ (Clash (fun x => g (.inl x)) (pkOf (pub k)) l ∨
    Fine (fun x => g (.inl x)) (pkOf (pub k)) l T')) (fun _ _ _ _ r => r.1 ▸ rfl) (fun _ l T T' f r => ?_)
    (fun n l T T' msg φ φ' r h => ?_) _ (hB _) ⟨rfl, .inr fun _ h => nomatch h⟩
  · obtain ⟨rfl, r⟩ := r
    exact (ind_mono fun w => hS r w.1 w.2).trans (ind_or_le _ _)
  · obtain ⟨rfl, r⟩ := r
    exact sim_keeps L r fun x T' e => h _ _ _ ⟨rfl, e⟩
include hχ in
theorem chain {v : Gains} (hv : v.Bounds Sum.isLeft B) {p'} (hp' : ∀ g, (mean (keys μ χ) fun k => simValue L g B (pub k)
      fun f T _ => ind (S (fun x => g (.inl x)) (pub k) f T)) ≤ fx g p' indB) {P : ℝ}
    (hP : (ch ν (dec (nmaProg ν μ χ L test B))).toReal + (ch ν p').toReal ≤ P) :
    (ch ν (dec (realProg μ χ L test B))).toReal ≤ stockBound v L qs P + (mean μ fun a => ind (1 < Regularity.fine a.2)).toReal := by
  obtain ⟨r0, a0, b0⟩ := red_chance ν μ χ L test false (L * qs) B
  obtain ⟨r1, a1, b1⟩ := red_chance ν μ χ L test true (L * qs) B
  obtain ⟨h1, c1, d1⟩ := hid_chance ν μ χ (L * qs) L test true B
  obtain ⟨h0, c0, d0⟩ := hid_chance ν μ χ (L * qs) L test false B
  obtain ⟨e, ce, de⟩ := end_chance ν μ χ L test B
  have n1 := red_near ν μ χ L test (L * qs) hv hB
  have n2 := hid_near ν μ χ (L * qs) L test hv hB
  have n3 := sim_collide ν μ χ L test hv hB
  rw [a0, a1] at n1; rw [c1, c0] at n2; rw [chance_on, ce] at n3
  have s0 := toReal_le_add (ch_ne_top _ _) (mean_ind_ne_top _ _) (step_real ν μ χ L test hB b0)
  have s1 := ENNReal.toReal_mono (ch_ne_top _ _) (step_boxes ν μ χ L test hB b1 d1)
  have s2 := toReal_le_add (ch_ne_top _ _) (ch_ne_top _ _) (step_sim ν μ χ L test hB hχ d0)
  have s3 := toReal_le_add (ch_ne_top _ _) (ch_ne_top _ _) (step_end ν μ χ L test hB hS de hp')
  have s4 := ENNReal.toReal_le_of_le_ofReal (by positivity) (ch_prefixed ν μ χ)
  refine s0.trans (add_le_add_left (chains.2.2.2 _ _ _ _ ENNReal.toReal_nonneg (chains.2.2.1 _ _ _ _ _ _ _
    (add_le_add_left (s1.trans (chains.2.2.2 _ _ _ _ ENNReal.toReal_nonneg (chains.2.2.1 _ _ _ _ _ _ _
      (add_le_add_left ?_ _) le_rfl n2))) _) le_rfl n1)) _)
  exact s2.trans (add_le_add (n3.trans (add_le_add_left (s3.trans hP) _)) s4)
end Common.Ladder.Rules
namespace Common.Ladder
open Classical Rules Sim Hop

theorem chosen_rules {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (μ : PMF (Rho × Mat))
    (χ : PMF Pair) (L qs : ℕ) (B : Chosen (V := V)) (v : Gains) (hχ : ∀ s ∈ χ.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4)
    (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B qs) (P : ℝ) :
    let W : World := { World.romWith ν with matrix := sample μ }
    let e := (mean μ fun a => ind (1 < Regularity.fine a.2)).toReal
    W.nma true χ 55 (toKeyOnly ν L B) ≤ P → (W.mldsa true χ L 55).euf W.env B ≤ stockBound v L qs P + e ∧
      (W.mldsa true χ L 55).suf W.env B ≤ stockBound v L qs (P + W.msis65 (toMsisStrong ν χ L B)) + e := by
  intro W e hP
  have ho : @Eq (Sim.Host ν) (W.mldsa true χ L 55).oracle (realStep L) := by funext k x l; cases x <;> rfl
  have game (strong : Bool) : W.env.Pr (do
      let k ← (W.mldsa true χ L 55).keygen; let r ← (B k.1).serve ((W.mldsa true χ L 55).oracle k.2) []
      pure ((← (W.mldsa true χ L 55).verify k.1 r.1.1 r.1.2) ∧ fresh strong r.1 r.2)) =
      (ch ν (dec (realProg μ χ L (stock strong) B))).toReal :=
    (congrArg (fun o : Sim.Host ν => (World.romWith ν).env.Pr (sample μ >>= fun a => sample χ >>= fun s =>
      (B (a, image a.2 s)).serve (o (a, s)) [] >>= fun r => accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) r.1.1 r.1.2 >>=
        fun v => pure (v ∧ fresh strong r.1 r.2))) ho).trans (pr_eq_ch ν (realProg μ χ L (stock strong) B))
  have nma : W.nma true χ 55 (toKeyOnly ν L B) = (ch ν (dec (nmaProg ν μ χ L (stock false) B))).toReal :=
    pr_eq_ch ν (nmaProg ν μ χ L (stock false) B)
  have msis : W.msis65 (toMsisStrong ν χ L B) = (ch ν (dec (msisProg ν μ χ L B))).toReal := pr_eq_ch ν (msisProg ν μ χ L B)
  rw [nma] at hP
  rw [msis]
  refine ⟨(game false).le.trans (Rules.chain ν μ χ L (stock false) hB hχ forged hv (p' := pure false) (fun g => ?_) ?_),
    (game true).le.trans (Rules.chain ν μ χ L (stock true) hB hχ forged hv (fun g => ?_) (add_le_add_left hP _))⟩
  · exact le_trans (mean_le _ fun k _ => value_le_const (c := 0) (fun _ _ _ => (ind_neg fun w => nomatch w.1).le)
      (fun _ _ _ h => simLoop_le h L) _ _ _) zero_le
  · rwa [show (ch ν (pure false)).toReal = 0 by simp [ch, lazy_pure], add_zero]
  · rw [fx_msis]; simp only [true_and, le_refl]
theorem chosenMessageRules : ChosenMessageRules := fun Z V _ ν μ χ L qs B v hχ hv hB => by
  have h := chosen_rules ν μ χ L qs B v hχ hv hB _ le_rfl
  rwa [mean_ind] at h
theorem stockFromLatticesRules : StockFromLatticesRules := fun Z V _ ν L qs B v hv hB => by
  obtain ⟨h1, h2⟩ := chosen_rules ν (unif _) Stock.key L qs B v key_short hv hB _
    ((keyOnlyForgery (.romWith ν) true Stock.key 55 (toKeyOnly ν L B)).1 (worlds.2.1 Z V ν).1)
  exact ⟨h1.trans (add_le_add_right irregular_le _), h2.trans (add_le_add_right irregular_le _)⟩

/-! ## Sizes -/
theorem grow_zero {e p : ℝ} (h : 0 ≤ p + e) : grow 0 e p = p + e := by rw [grow, add_zero, Real.sq_sqrt h]
theorem grow_le {x e p d : ℝ} (hd : 0 < d) (h : 0 ≤ p + e) : grow x e p ≤ (1 + d) * (p + e) + (1 + 1 / d) * x ^ 2 := by
  have s := Real.sq_sqrt h
  rw [grow]
  generalize √(p + e) = a at s
  have : 2 * a * x ≤ d * a ^ 2 + 1 / d * x ^ 2 := by
    have := div_nonneg (sq_nonneg (d * a - x)) hd.le
    rw [show (d * a - x) ^ 2 / d = d * a ^ 2 + 1 / d * x ^ 2 - 2 * a * x by field_simp; ring] at this
    linarith
  rw [← s]; nlinarith
set_option exponentiation.threshold 1000 in
theorem grow_twice {x e x' e' p c c' : ℝ} (hp : 0 ≤ p) (c0 : 0 ≤ c) (c1 : 0 ≤ c') (e0 : 0 ≤ e) (e1 : 0 ≤ e')
    (hc : c + c' ≤ 3 / 2 ^ 210) (hx : x ^ 2 ≤ 1 / 2 ^ 400) (he : e ≤ 1 / 2 ^ 400) (hx' : x' ^ 2 ≤ 1 / 2 ^ 400)
    (he' : e' ≤ 1 / 2 ^ 400) : grow x e (grow x' e' (p + c + c')) ≤ (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 208 := by
  have a := grow_le (x := x') (e := e') (p := p + c + c') (d := 1 / 2 ^ 102) (by positivity) (by positivity)
  have b := grow_le (x := x) (e := e) (p := grow x' e' (p + c + c')) (d := 1 / 2 ^ 102) (by positivity)
    (add_nonneg (sq_nonneg _) e0)
  generalize grow x' e' (p + c + c') = y at a b
  generalize x ^ 2 = u at *
  generalize x' ^ 2 = u' at *
  norm_num at a b hc hx he hx' he' ⊢
  linarith
set_option exponentiation.threshold 1000 in
theorem stockRulesSize : StockRulesSize := fun p hp => by
  have h : (1 : ℝ) / 2 ^ 6142 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  unfold stockBound
  generalize (1 : ℝ) / 2 ^ 6142 = ε at h h0
  simp only [Gains.counted, Gains.quantum]
  push_cast
  constructor
  · rw [grow_zero (p := p + _ + _) (by norm_num; positivity), grow_zero (by norm_num; positivity)]
    norm_num at h ⊢; linarith
  · refine grow_twice hp (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
    · rw [max_eq_left (by norm_num)]
      generalize hs : √_ = s
      have s1 : s ≤ 14143 / 10000 * (2 ^ 100 + 2 ^ 64) := hs ▸ Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
      have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
      refine (add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (add_le_add_left (mul_le_mul_of_nonneg_left s1 zero_le_two) _) 2) (by positivity)) _).trans (by norm_num)
    · rw [Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
    · norm_num at h ⊢; linarith
    · rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
    · norm_num at h ⊢; linarith
end Common.Ladder
