import Cost.Proof.Short.Laws
import ShortLived.Main
import Cost.Proof.Recipe.Self
/-! # The one-signer bound with the samplers on whole numbers -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
open Common.Ladder ShortLived.Plan ShortLived.Hints
open scoped ENNReal
variable {S : Signer} {W : Widths} {eS μ : ℝ}

/-- The reduction to MLWE, with the samplers on whole numbers. -/
def keyProg (W : Widths) (A : Adversary S) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let x ← ahead S
  let y : Pair × (Fin S.cap → Pair) ← sample (keyLaw W fun k : Fin S.cap => ShortLived.kept S x.2 k)
  onImage A a x (b + Common.image a.2 y.1) y.2
/-- The reduction to SelfTargetMSIS, on hints from the distribution that f gives. -/
def sisOn (f : (Fin S.cap → Fin 256 → ℤ) → PMF (Fin S.cap → Pair)) (A : Adversary S) (a : Rho × Mat) (t : Vec 6 Fq) : World.rom.Prog World.Target := do
  let x ← ahead S
  let hs ← sample (f fun k => ShortLived.kept S x.2 k)
  played true A a x t hs >>= found a t
theorem pr_le_mul_add {Q : Type} {R : Q → Type} (E : Env Q R) {p p' : Prog Q R Prop} {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (e : ∀ s, win E.answer p s ≤ .ofReal k * (win E.answer p' s + .ofReal ε)) : E.Pr p ≤ k * (E.Pr p' + ε) := by
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_ofReal hk, ← ENNReal.toReal_ofReal hε, ← ENNReal.toReal_add (law_ne_top E p') ENNReal.ofReal_ne_top,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨law_ne_top E p', ENNReal.ofReal_ne_top⟩)) ?_
  rw [law_true, law_true]
  refine (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (e s) _).trans (le_of_eq ?_)
  simp only [mul_left_comm _ (ENNReal.ofReal k), mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem win_bind_le_mul_add {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {k ε : ℝ≥0∞} {P : α → Prop}
    {p : Prog Q R α} (hp : Leaves P p) {f f' : α → Prog Q R Prop} (s : σ)
    (e : ∀ a t, P a → win h (f a) t ≤ k * (win h (f' a) t + ε)) : win h (p >>= f) s ≤ k * (win h (p >>= f') s + ε) := by
  rw [win_bind, win_bind]
  calc _ ≤ ∑' r, lawWith h p s r * (k * (win h (f' r.1) r.2 + ε)) := ENNReal.tsum_le_tsum fun r => by
        by_cases hr : r ∈ (lawWith h p s).support
        · exact mul_le_mul_right (e _ _ (lawWith_leaves hp s r hr)) _
        · rw [(PMF.apply_eq_zero_iff _ r).2 hr, zero_mul]; exact zero_le
    _ = _ := by
        simp only [mul_left_comm _ k, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem win_mean {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (f : α → Prog Q R Prop) (s : σ) :
    win h (sample p >>= f) s = mean p fun a => win h (f a) s := win_sample_bind h p f s
theorem real_le (key : KeyNear) (r : Ranges W S.B S.cap) (A : Adversary S) : Pr (fixedGame S W .real A) ≤
    1.0036 * (World.rom.Pr (do let a ← World.rom.matrix; keyProg W A a (Common.image a.2 (← sample Stock.key))) + 1 / 2 ^ 200) := by
  rw [← rom_pr]
  have same : Common.Ladder.Same (do let a ← World.rom.matrix; keyProg W A a (Common.image a.2 (← sample Stock.key)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S
          let y ← sample (Stock.key.bind fun u => (keyLaw W fun k : Fin S.cap => ShortLived.kept S x.2 k).map fun y => (u + y.1, y.2))
          onImage A a x (Common.image a.2 y.1) y.2) := by
    refine Same.right _ fun a => (Same.sample_comm Stock.key (ahead S) fun u x =>
      sample (keyLaw W fun k : Fin S.cap => ShortLived.kept S x.2 k) >>= fun y =>
        onImage A a x (Common.image a.2 u + Common.image a.2 y.1) y.2).trans (Same.right _ fun x => ?_)
    refine .symm ((Same.sample_bind Stock.key _ _).trans (Same.right _ fun u => (Same.sample_map _ _ _).trans ?_))
    simp only [image_add']
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left (same.pr World.rom.env).ge _) (by norm_num))
  refine pr_le_mul_add World.rom.env (by norm_num) (by positivity) fun s => win_bind_le_mul_add _ (leaves_all _) _ fun a s _ =>
    win_bind_le_mul_add _ (ahead_light S) _ fun x s hx => ?_
  refine (same_win _ (real_same A a x (Common.image a.2)) s).trans_le ?_
  exact (win_mean ..).trans_le ((key W S.B S.cap _ r (fun k => light_kept hx k) (kept_under hx) _ fun _ => win_le_one ..).trans_eq
    (congrArg (fun z => ENNReal.ofReal 1.0036 * (z + .ofReal (1 / 2 ^ 200))) (win_mean ..).symm))
theorem hints_of_key {n : ℕ} (cs : Fin n → Fin 256 → ℤ) (G : (Fin n → Pair) → ℝ≥0∞) :
    mean (keyLaw W cs) (fun y => G y.2) = mean (hintLaw W cs) G := by
  simp only [keyLaw, mean_bind', mean_pure', mean_const]
theorem uniform_le (hint : HintsNear) (r : Ranges W S.B S.cap) (A : Adversary S) :
    World.rom.Pr (do let a ← World.rom.matrix; keyProg W A a (← sample (unif _))) ≤ Pr (fixedGame S W .dummy A) + 1 / 2 ^ 203 := by
  rw [← rom_pr]
  have same : Common.Ladder.Same (do let a ← World.rom.matrix; keyProg W A a (← sample (unif _)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let b ← sample (unif (Vec 6 Fq))
          let y : Pair × (Fin S.cap → Pair) ← sample (keyLaw W fun k : Fin S.cap => ShortLived.kept S x.2 k)
          onImage A a x (b + Common.image a.2 y.1) y.2) :=
    Same.right _ fun a => Same.sample_comm (unif (Vec 6 Fq)) (ahead S) fun b x =>
      sample (keyLaw W fun k : Fin S.cap => ShortLived.kept S x.2 k) >>= fun y => onImage A a x (b + Common.image a.2 y.1) y.2
  have same' : Common.Ladder.Same (fixedGame S W .dummy A)
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let t ← sample (unif (Vec 6 Fq))
          let y ← sample (realHints W fun k : Fin S.cap => ShortLived.kept S x.2 k)
          onImage A a x t y.2) :=
    Same.right _ fun a => Same.right _ fun x => Same.right (sample (unif (Vec 6 Fq))) fun t => real_same A a x fun _ => t
  refine (same.pr World.rom.env).trans_le (le_trans ?_ (add_le_add_left (same'.pr World.rom.env).ge _))
  refine pr_le_add_const World.rom.env (by positivity) fun s => win_bind_le_add_const _ _ _ _ fun a _ =>
    win_bind_le_add_const _ _ _ _ fun x _ => ?_
  refine (win_uniform_le (k := 1) (q := (hintLaw W fun k : Fin S.cap => ShortLived.kept S x.1.2 k).map fun h => (0, h)) _ x.2 (onImage A a.1 x.1)
    (Common.image a.1.2) fun G => by rw [hints_of_key, mean_map, one_mul]).trans ?_
  rw [one_mul]
  refine win_bind_le_add_const _ _ _ _ fun t _ => ?_
  have := (mean_le_add_excess (hintLaw W fun k : Fin S.cap => ShortLived.kept S x.1.2 k) _ (φ := fun h => win World.rom.env.answer (onImage A a.1 x.1 t.1 h) t.2)
    fun _ => win_le_one ..).trans (add_le_add_right ((excess_comm _ _).trans_le (hint W S.B S.cap _ r)) _)
  rw [mean_map] at this
  exact (win_mean ..).trans_le ((mean_map _ (fun h => ((0 : Pair), h)) fun y => win World.rom.env.answer (onImage A a.1 x.1 t.1 y.2) t.2).trans_le
    (this.trans_eq (congrArg (· + _) (win_mean ..).symm)))
theorem win_draw_le {Q α β γ σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) {l l' : α → PMF β} {ε : ℝ≥0∞}
    (e : ∀ a, excess (l a) (l' a) ≤ ε) (f : α → β → Prog Q R γ) (g : γ → Prog Q R Prop) (s : σ) :
    win h ((p >>= fun a => sample (l a) >>= f a) >>= g) s ≤ win h ((p >>= fun a => sample (l' a) >>= f a) >>= g) s + ε := by
  simp only [LawfulMonad.bind_assoc]
  refine win_bind_le_add_const _ _ _ _ fun x _ => ?_
  rw [win_mean, win_mean]
  exact (mean_le_add_excess _ _ fun _ => win_le_one ..).trans (add_le_add_right (e _) _)
theorem sis_le (hint : HintsNear) (r : Ranges W S.B S.cap) (A : Adversary S) :
    World.rom.stmsis65 (toSis W A) ≤ World.rom.stmsis65 (sisOn (hintLaw W) A) + 1 / 2 ^ 203 := by
  have same (a t) : Common.Ladder.Same (toSis W A a t) (sisOn (fun cs => (realHints W cs).map Prod.snd) A a t) :=
    Same.right (ahead S) fun x => .symm ((Same.sample_map (realHints W fun k : Fin S.cap => ShortLived.kept S x.2 k) Prod.snd
      fun hs => played true A a x t hs >>= found a t).trans ((Same.sample_bind _ _ _).trans (Same.right _ fun _ => (Same.sample_bind _ _ _).trans
      (Same.right _ fun _ => Same.sample_pure _ _))))
  refine (stmsis_same (W := .rom) same).trans_le (pr_le_add_const World.rom.env (by positivity) fun s => win_bind_le_add_const _ _ _ _ fun a _ =>
    win_bind_le_add_const _ _ _ _ fun t _ => ?_)
  exact win_draw_le _ (ahead S) (fun x => hint W S.B S.cap (fun k => ShortLived.kept S x.2 k) r)
    (fun x hs => played true A a.1 x t.1 hs >>= found a.1 t.1) _ _
theorem bound (hint : HintsNear) (key : KeyNear) (fit : S.Fit W eS μ) (r : Ranges W S.B S.cap) (A : Adversary S) (m : ℕ) (v : Rules)
    (hm : ∀ a, Leaves (fun r => r.2.length ≤ m) (A a)) (hv : v.Bounds Move.isHash A) {k : ℝ} (hk : (1 + eS) ^ (S.cap + 1) * 1.0036 ≤ k) :
    chance S A ≤ v.set 1 (4 * S.cap + 8 * m + 4) S.cap (S.cap * μ) + k *
      (World.rom.mlwe65 (keyProg W A) + World.rom.stmsis65 (sisOn (hintLaw W) A) + 1 / 2 ^ 199) := by
  have h1 := setsRules S W eS μ fit A m v hm hv
  have h2 := laws_step S W eS μ fit A
  rw [ahead_step S W A, keeps_step S W eS μ fit A] at h2
  have h3 := real_le key r A
  have h4 := uniform_le hint r A
  have h5 := ends S W A
  have h6 := sis_le hint r A
  have split : World.rom.Pr (do let a ← World.rom.matrix; keyProg W A a (Common.image a.2 (← sample Stock.key))) =
      World.rom.mlwe65 (keyProg W A) + World.rom.Pr (do let a ← World.rom.matrix; keyProg W A a (← sample (unif _))) := by
    simp only [World.mlwe65, World.mlwe, lwe, World.Pr]; ring
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have e : (1 : ℝ) / 2 ^ 200 + 1 / 2 ^ 203 + 1 / 2 ^ 203 ≤ 1 / 2 ^ 199 := by norm_num
  have pos : 0 ≤ World.rom.Pr (do let a ← World.rom.matrix; keyProg W A a (Common.image a.2 (← sample Stock.key))) := ENNReal.toReal_nonneg
  rw [split] at h3 pos
  have a := h3.trans (mul_le_mul_of_nonneg_left (show _ ≤ World.rom.mlwe65 (keyProg W A) + World.rom.stmsis65 (sisOn (hintLaw W) A) + 1 / 2 ^ 199 by
    linarith) (by norm_num))
  have b := h2.trans (mul_le_mul_of_nonneg_left a k0)
  have c := mul_le_mul_of_nonneg_right hk (show 0 ≤ World.rom.mlwe65 (keyProg W A) + World.rom.stmsis65 (sisOn (hintLaw W) A) + 1 / 2 ^ 199 by
    have : (0 : ℝ) ≤ 1 / 2 ^ 200 := by positivity
    linarith)
  rw [mul_assoc] at c; linarith
end Cost.Short
