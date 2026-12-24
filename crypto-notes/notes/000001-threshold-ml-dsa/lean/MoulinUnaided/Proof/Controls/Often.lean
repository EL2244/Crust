import MoulinUnaided.Proof.Controls.Chances
import MoulinUnaided.Witness.Main
import Common.Tools.Encoding
/-! # The events of the witnesses and controls are not rare -/
noncomputable section
namespace MoulinUnaided.Controls
open Common Common.Threshold Moulin Finset Classical Function Middle
open Rates (Inner kept_of test_chance filter_chance one_le_mean)
open IdealSigner (Oracle)
open scoped ENNReal

variable {g : Table} {α : Type}
theorem chain {p : PMF α} {φ ψ : α → ℝ≥0∞} {n : ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ n * ψ a) : mean p φ ≤ n * mean p ψ :=
  (mean_mono _ h).trans_eq (mean_mul ..)
theorem step {n m : ℕ} {x y : ℝ≥0∞} (h : x ≤ m * y) : n * x ≤ (n * m : ℕ) * y := by
  rw [Nat.cast_mul, mul_assoc]; exact mul_le_mul_right h _
theorem ind_le {p : Prop} {a : ℝ≥0∞} (h : p → 1 ≤ a) : ind p ≤ a := by
  by_cases x : p; exacts [(ind_pos x).trans_le (h x), (ind_neg x).trans_le zero_le]
theorem of_one_le {n : ℕ} {x y : ℝ} (h : x ≤ n * y) (hx : 1 ≤ x) {m : ℕ} (hm : n ≤ 2 ^ m) (hy : 0 ≤ y) : 1 / 2 ^ m ≤ y := by
  rw [div_le_iff₀' (by positivity)]
  exact (hx.trans h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hy)
theorem sure : (Env.random Oracle.law).Pr (pure True) = 1 := by rw [Env.Pr, Env.law_random]; simp [lazy]
theorem often_moves : 1 / 2 ^ 16 ≤ chance [] Trial.Moves := by
  refine of_one_le (random_le (7 * (2048 * 2 * 2)) fun g => ?_) sure.ge (by decide) ENNReal.toReal_nonneg
  rw [trial_eq]
  refine (PMF.coe_le_one ..).trans (test_chance.trans (step (chain fun s hs => ind_le fun t => (keying_chance (authOf s <$> unif F)).2.trans
    (step (chain fun x _ => ind_le fun k => (keying_chance (unif Auth)).1.trans (mul_le_mul_right ?_ _))))))
  exact mean_mono _ fun x' _ => le_mean _ fun b _ => ind_mono fun h => ⟨⟨kept_of hs t k.1, k.2⟩, h⟩

/-! ## The first challenge -/
/-- The challenge for the best offset is not 0 and passes the filter. -/
def first (s : Pair) (x : Keying) (y : Vec 5 Fq × Vec 6 Fq) (ok : Prop) : Prog Oracle Oracle.Answer Prop := do
  let A ← call (Oracle.expandA x.sd.rho); let k := keyOf x.sd (maskedImage A s x.κ)
  let mu ← digest (call <| Oracle.hash ·) ⟨k.1, A, k.2⟩ []
  let o ← call (Oracle.hash (take 48 (← call (Oracle.hash (hashPoint A mu (phase (A.app y.1 + y.2)) 0)))))
  pure (ok ∧ sampleInBall o ≠ 0 ∧ Moulin.Filter (sampleInBall o))
def Unread (T : (z : Oracle) → Option z.Answer) : Prop := ∀ y : Bytes, y.length = 48 → T (.hash y) = none
theorem lazy_ge {z : Oracle} {k : z.Answer → Prog Oracle Oracle.Answer Prop} {T} {a n : ℝ≥0∞} (hz : ∀ y : Bytes, y.length = 48 → .hash y ≠ z)
    (hT : Unread T) (h : ∀ v T', Unread T' → a ≤ n * mean (lazy Oracle.law (k v) T') ind) : a ≤ n * mean (lazy Oracle.law (.ask z k) T) ind := by
  unfold lazy; split
  · exact h _ _ hT
  · rw [mean_bind, ← mean_mul]; exact le_mean _ fun v _ => h v _ fun y hy => (update_of_ne (hz y hy) ..).trans (hT y hy)
attribute [local irreducible] ranked sampleInBall take w1Encode PK.encode Moulin.Filter in
theorem first_chance (s x y ok) : ind ok ≤ (18 : ℕ) * mean (lazy Oracle.law (first s x y ok) fun _ => none) ind := by
  have ne {y y' : Bytes} (h : y.length = 48) (h' : y'.length ≠ 48) : Oracle.hash y ≠ .hash y' := fun e => h' (Oracle.hash.inj e ▸ h)
  refine lazy_ge nofun (fun _ _ => rfl) fun A T hT => lazy_ge (fun _ h => ne h (by rw [PK.length_encode]; decide)) hT fun _ T hT =>
    lazy_ge (fun _ h => ne h (by rw [List.append_nil, length_take64]; decide)) hT fun _ T hT =>
    lazy_ge (fun _ h => ne h (by rw [hashPoint, List.length_append, length_take64, length_w1Encode]; decide)) hT fun o T hT => ?_
  refine ind_le fun k => filter_chance.trans (mul_le_mul_right (le_of_eq ?_) _)
  show _ = mean (lazy _ (.ask (Oracle.hash (take 48 o)) _) T) ind
  unfold lazy
  rw [hT _ (length_take48 o), mean_bind]
  exact mean_congr _ fun v _ => (ind_congr (and_iff_right k).symm).trans (mean_pure ..).symm
attribute [local irreducible] ranked hashPoint sampleInBall take Moulin.Filter in
theorem pick_first {s x b ok} (h : Hop.eval g (first s x (nonce (Batch.tries b 0)) ok)) :
    ok ∧ ∃ p, pickOf g (key g s x) b [] = some p ∧ p.c ≠ 0 := by
  refine ⟨h.1, ?_⟩
  simp only [pickOf, pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]
  rw [pick, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each, Hop.eval_each, firstPassing, List.finRange_succ, List.find?_cons_of_pos]
  · exact ⟨_, rfl, h.2.1⟩
  · exact decide_eq_true h.2.2

/-! ## Drawing the noise, the mask and the key of the cell row anew -/
def redraw (b : Batch) (u : Coin × Fp) (v : F) : Batch := ⟨b.M, b.Δ, fun a => if a = 0 then
  { b.tries a with E := u.1.E, r := u.2, Δ := (b.tries a).Δ + (Pi.single .cell v, 0, 0) } else b.tries a⟩
theorem redraw_zero (b u v) : (redraw b u v).tries 0 =
    { b.tries 0 with E := u.1.E, r := u.2, Δ := (b.tries 0).Δ + (Pi.single .cell v, 0, 0) } := by
  simp only [redraw, if_true]
theorem mean_unif_update {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] {i : Fintype (ι → A)} (j : ι) (φ : (ι → A) → ℝ≥0∞) :
    mean (unif (ι → A)) φ = mean (unif (ι → A)) fun f => mean (unif A) fun a => φ (update f j a) := by
  have e (ψ : (ι → A) → ℝ≥0∞) : mean (unif (ι → A)) ψ = mean (unif ({k // k ≠ j} → A)) fun f => mean (unif A) fun a =>
      ψ ((Equiv.funSplitAt j A).symm (a, f)) := by rw [← mean_unif_congr (Equiv.funSplitAt j A).symm, mean_unif_prod, mean_comm]
  rw [e, e]
  refine mean_congr _ fun f _ => ((mean_congr _ fun a _ => mean_congr _ fun a' _ => congrArg φ ?_).trans
    (mean_const _ (mean (unif A) fun a => φ ((Equiv.funSplitAt j A).symm (a, f))))).symm
  funext k; by_cases h : k = j <;> simp [h, Equiv.funSplitAt, Equiv.piSplitAt]
theorem mean_redraw (φ : Batch → ℝ≥0∞) : mean (Batch.law .small) φ =
    mean (Batch.law .small) fun b => mean (unif (Coin × Fp)) fun u => mean (unif F) fun v => φ (redraw b u v) := by
  simp only [Batch.law, mean_bind', mean_pure']
  rw [mean_each_update _ 0, mean_each_update _ 0 fun β => mean _ fun _ => mean _ fun _ => _]
  simp only [mean_bind', mean_pure']
  refine (mean_unif_prod _).trans (Eq.trans (mean_congr _ fun blk _ => (mean_unif_update 0 _).trans (mean_congr _ fun cs _ => ?_)) (mean_unif_prod _).symm)
  rw [mean_comm]; refine mean_congr _ fun d _ => ?_
  rw [mean_comm]; refine mean_congr _ fun β _ => ?_
  rw [mean_comm (p' := unif (Coin × Fp))]; refine mean_congr _ fun u _ => ?_
  refine (mean_unif_shift (fun v : F => ((0 : Auth), (0 : Fin 982 → F), (Pi.single 0 (0, Pi.single .cell v, 0, 0) :
    Slot → (Fin 768 → Fp) × Keys AttemptRow))) _).trans (mean_congr _ fun w _ => mean_congr _ fun v _ => congrArg φ ?_)
  simp only [redraw, Prod.fst_add, Prod.snd_add, add_zero, Batch.mk.injEq, true_and]
  funext ⟨i, j⟩
  by_cases h : (i, j) = 0
  · cases h; simp [show ((0 : Fin 8), (0 : Fin 4)) = 0 from rfl]
  · rw [if_neg h]
    by_cases hi : i = 0
    · have : j ≠ 0 := fun e => h (Prod.ext hi e)
      subst hi; simp [this, h]
    · simp [hi, h]
theorem cell_chance (a : F) : 1 ≤ (2 : ℕ) * mean (unif F) fun v => ind (a + v ≠ 0) := one_le_mean _ (by
  rw [show ({v | a + v ≠ 0} : Finset F) = univ.erase (-a) by ext; simp [add_eq_zero_iff_eq_neg'], card_erase_of_mem (mem_univ _), card_univ]
  have : 1 < Fintype.card F := Fintype.one_lt_card
  omega)
/-- A key generation whose key is kept, and a first challenge that passes. -/
def firstRun : Prog Oracle Oracle.Answer Prop := do
  let s ← sample Stock.key; let x ← sample (law₀ s); let b ← sample (Batch.law .small)
  first s x (nonce (b.tries 0)) (KeyTest s ∧ Inner x.κ ∧ Short x)
attribute [local irreducible] pickOf first Moulin.Accepts linearForm cross gram Coin.E in
theorem often_rejected : 1 / 2 ^ 28 ≤ chance [] Trial.Rejected := by
  have a : 1 ≤ (7 * (2048 * 2 * 18) : ℕ) * (Env.random Oracle.law).Pr firstRun := by
    have : (1 : ℝ≥0∞) ≤ (7 * (2048 * 2 * 18) : ℕ) * lazy Oracle.law firstRun (fun _ => none) True := by
      rw [← mean_ind_true]
      refine le_trans (test_chance.trans (step (chain fun s _ => ind_le fun t => (keying_chance (authOf s <$> unif F)).2.trans
        (step (le_trans (chain fun x _ => ?_) (mul_le_mul_right (mean_bind ..).ge _)))))) (mul_le_mul_right (mean_bind ..).ge _)
      exact ((mean_const (Batch.law .small) _).symm.trans_le (chain fun b _ => (ind_mono fun k => And.intro t k).trans
        (first_chance s x (nonce (b.tries 0)) _))).trans (mul_le_mul_right (mean_bind ..).ge _)
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Env.law_random] at this
  have b := random_le (p := firstRun) (q := Trial.Rejected <$> trial []) (160 * 2) fun g => by
    rw [trial_eq, ← mean_ind_true]
    refine (mean_bind ..).trans_le (chain fun s hs => (mean_bind ..).trans_le (chain fun x hx => (mean_bind ..).trans_le ?_))
    rw [show ∀ φ : Keying → Batch → ℝ≥0∞, _ = _ from fun φ => mean_comm law₁ (Batch.law .small) φ, mean_redraw fun b => mean law₁ _]
    refine chain fun b _ => ?_
    have n : NoDraw (first s x (nonce (b.tries 0)) (KeyTest s ∧ Inner x.κ ∧ Short x)) := by unfold first; exact fun _ _ _ _ _ => trivial
    refine (congrArg (mean · ind) (Hop.fixed_eval g n)).trans_le ((mean_pure ..).trans_le (ind_le fun h => ?_))
    obtain ⟨⟨t, k, sh⟩, p, hp, h₀⟩ := pick_first h
    rw [mean_unif_prod, mean_comm, ← mean_mul]
    refine le_mean _ fun r _ => (reject_chance (linearForm p.c (cross .small (b.tries 0).x s) (gram .small s) : ℤ) r).trans
      (step (chain fun u _ => ind_le fun no => (cell_chance ((b.tries 0).Δ.1 .cell)).trans (mul_le_mul_right ?_ _)))
    refine mean_mono _ fun v _ => le_mean _ fun x' _ => ind_mono fun c => ⟨⟨kept_of hs t k, sh⟩, p, ?_, h₀, ?_, ?_⟩
    · exact (by unfold pickOf; rw [redraw_zero]; rfl : pickOf g _ (redraw b (u, r) v) [] = _).trans hp
    · simpa [tr, redraw] using c
    · simp only [Trial.Accepts, tr, redraw_zero]; exact no
  refine of_one_le (n := 7 * (2048 * 2 * 18) * (160 * 2)) (le_of_eq rfl) ?_ (by decide) ENNReal.toReal_nonneg
  rw [Nat.cast_mul, mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))

/-! ## One path on which the attempt passes -/
theorem accepts_at : Accepts .small ((2 ^ 42 : ℕ) : Fp) 0 := by
  have e (n : ℕ) (h : n ≤ 2 ^ 42) : (((2 ^ 42 : ℕ) : Fp) - n).val = 2 ^ 42 - n := by
    rw [← Nat.cast_sub h, ZMod.val_cast_of_lt (by unfold Moulin.P; omega)]
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, mul_zero, zero_add]
  rw [e _ (by decide), e _ (by decide)]; decide
open Witness in
attribute [local irreducible] pick ranked sampleInBall take Moulin.Witness.answer in
theorem passes_pos (msg) : 0 < chance msg Trial.Passes := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
  let u : Coin := (fun i => if i = 11 then ⟨2514429550063, by decide⟩ else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
  let b : Batch := ⟨0, 0, fun _ => ⟨0, u.E, 0, 0, 0, 0⟩⟩
  have hb : b ∈ (Batch.law .small).support := by
    refine mem_bind (fun _ => (((default, fun _ => source), fun _ => (u, 0)), 0))
      (mem_each fun _ => mem_bind _ (mem_unif _) (mem_bind 0 (mem_each fun _ => zero_dither _) (mem_pure _))) (mem_bind 0 (mem_unif _) ?_)
    have (j : Fin 4) : Block.nonce (default, fun _ => source) j = 0 := Prod.ext (funext fun _ => by
      simp [Block.nonce, Moulin.slice, Block.mixed, source_value]) (funext fun _ => by simp [Block.nonce, Moulin.slice, Block.mixed, source_value])
    simp only [this]; exact mem_pure _
  have h₁ : keying0 ∈ law₁.support := by
    have := zero_keying
    simp only [Keying.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this ⊢
    obtain ⟨w, hw, M, -, r⟩ := this
    exact ⟨w, hw, M, mem_unif _, r⟩
  have n : nonce (b.tries 0) = 0 := Prod.ext (funext fun _ => by simp [nonce, IdealSigner.Attempt.make, liftVec, modP, b, lift_zero])
    (funext fun _ => by simp [nonce, IdealSigner.Attempt.make, liftVec, modP, b, lift_zero])
  have ok : (tr table msg 0 keying0 keying0 b).Passes := by
    have sh : Short keying0 := ⟨fun _ => by simp [keying0], fun _ => by simp [keying0]⟩
    refine ⟨⟨⟨⟨bits_zero, fun c => ?_⟩, sh⟩, sh⟩, pick0 0, ?_, ?_, ?_⟩
    · show (maskedImage 0 0 0 c).val < _; rw [Witness.image_zero]; simp [q]
    · show pickOf .. = _
      simp only [pickOf, pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call, n, Prod.fst_zero, Prod.snd_zero, app_zero, add_zero, phase_zero]
      exact pick_table ..
    · have : linearForm (pick0 0).c (cross .small 0 0) (gram .small 0) = 0 := by simp [linearForm, cross, gram, paired, elt, Poly.mul, sides]
      simp only [Trial.Accepts, tr, b, this, show u.E = 2 ^ 42 by decide +kernel, Int.cast_zero, zero_add, add_zero]
      exact accepts_at
    · simp only [Trial.Bounds, tr, n, show A0 table keying0 = 0 from rfl, Common.image_zero, Prod.fst_zero, Prod.snd_zero, modq_zero, scale_zero, add_zero,
        zero_add, app_zero, phase_zero, show low 0 = 0 from funext fun _ => by simp [low_form, modpm], sub_zero, centred_zero, size_zero]
      refine ⟨short _, Nat.zero_le _, ?_⟩
      rw [show PK.of (keying0.sd.rho, 0) 0 = ⟨key0.1, 0, key0.2⟩ from congrArg (PK.mk key0.1 0 <| high ·) (funext fun _ => by simp [reduceQ]), hints_zero]
      simp [weight]
  rw [PMF.mem_support_iff, trial_eq, ← pos_iff_ne_zero]
  have up {α : Type} {p : PMF α} {φ : α → ℝ≥0∞} (a) (h : a ∈ p.support) (h' : 0 < φ a) : 0 < mean p φ :=
    lt_of_lt_of_le (by exact ENNReal.mul_pos h h'.ne') (ENNReal.le_tsum a)
  exact up 0 zero_key (up _ zero_keying (up _ h₁ (up _ hb (by rw [ind_pos ok]; exact one_pos))))
theorem often : Often := ⟨often_moves, often_rejected, passes_pos⟩
end MoulinUnaided.Controls
