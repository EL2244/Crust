import Common.Ladder.Proof.Verify
import Common.Tools.Mean
import Common.Tools.Ring
import Common.Tools.RingSlots
/-! # The problems of `Common/Hardness` are not won for free

A bound by an advantage says nothing if the problem is easier than its name. A reduction only gains from an easier problem, so no
proof of a bound would fail. These controls test clauses of MLWE, MSIS, SelfTargetMSIS with two calls, forgery, IND-CCA, PRFs and
collisions: a solver that does not read its instance loses, a replay loses, and a broken primitive falls. `Witness/OneOracle` has the
published SelfTargetMSIS and a winning solver. The signer shares `challengeOf`, which `Fips204` ties to the standard. -/
noncomputable section
namespace Common.Ladder.Problems
open Classical Finset Function Negacyclic
open scoped ENNReal

/-! ## Statements -/
/-- MLWE: a distinguisher that does not read the sample has no advantage, and a known secret shows, in both its parts. -/
def BlindMlwe : Prop := ∀ W : World, (∀ χ (D : Rho × Mat → W.Prog Prop), W.mlwe χ (fun a _ => D a) = 0) ∧
  ∀ s : Pair, 1 / 2 ≤ W.mlwe (pure s) fun a t => pure (t = a.2.app (modq s.1) + modq s.2)
/-- A solver of MSIS that fixes `x` with no look at the matrix, and then takes any `u`. -/
def fitted (B : Rho → P (Vec 5 Fq)) (u : Rho × Mat → Vec 5 Fq → Vec 6 Fq) (a : Rho × Mat) : P (Vec 5 Fq × Vec 6 Fq) := do
  let x ← B a.1; pure (x, u a x)
/-- MSIS: such a solver wins with at most the share of short values of one coefficient, about 1/4 at ML-DSA-65's bound. One wins for
sure at the bound `(q - 1)/2`, and a long `x` never counts. -/
def BlindMsis : Prop := (∀ (b₁ b₂ : ℕ) B u, World.rom.msis b₁ b₂ (fitted B u) ≤ (2 * b₂ + 1) / q) ∧
  (∀ B u, World.rom.msis65 (fitted B u) ≤ 0.26) ∧
  World.rom.msis 4190208 4190208 (fitted (fun _ => pure 1) fun a x => -a.2.app x) = 1 ∧
  ∀ (W : World) (y : Rho × Mat → Vec 5 Fq × Vec 6 Fq), (∀ a, 1048182 < size (centred (y a).1)) → W.msis65 (fun a => pure (y a)) = 0
/-- The chance that the solver's challenge is zero. -/
def zeroChallenge (W : World) (B : Rho × Mat → W.Prog World.Target) : ℝ := W.Pr do
  let y ← B (← W.matrix); pure ((← challengeOf W.hash y.1 y.2.1).2 = 0)
/-- SelfTargetMSIS: a solver that does not read `t` wins with at most the same share, under 0.18 at ML-DSA-65's bound, unless its
challenge is zero. A long `z` never counts, nor does a `μ` of another length. -/
def BlindStmsis : Prop := ∀ W : World,
  (∀ (b₁ b₂ : ℕ) B, W.stmsis b₁ b₂ (fun a _ => B a) ≤ (2 * b₂ + 1) / q + zeroChallenge W B) ∧
  (∀ B, W.stmsis65 (fun a _ => B a) ≤ 0.18 + zeroChallenge W B) ∧
  ∀ y : World.Target, 724481 < size (centred y.2.2) ∨ y.1.length ≠ 64 → W.stmsis65 (fun _ _ => pure y) = 0
/-- A scheme that signs with one bit and accepts both. -/
def either : SigScheme Empty fun _ => Unit :=
  ⟨Unit, Unit, Bool, pure ((), ()), fun _ _ => pure (some false), fun _ _ _ => pure True⟩
/-- Asks for a signature on the empty message, and outputs `b` on `m`. -/
def after (m : Bytes) (b : Bool) : either.Forger (Bytes × Bool) := fun _ => .ask (.inr []) fun _ => pure (m, b)
/-- Forgery: a replay wins neither game, a second signature wins the strong game alone, and a new message wins both. -/
def Replays : Prop := either.euf .closed (after [] false) = 0 ∧ either.suf .closed (after [] false) = 0 ∧
  either.euf .closed (after [] true) = 0 ∧ either.suf .closed (after [] true) = 1 ∧
  either.euf .closed (after [0] false) = 1 ∧ either.suf .closed (after [0] false) = 1
/-- A scheme whose key is a bit, which each signature shows. The forgers below do not read the public key. -/
def leaky : SigScheme Empty fun _ => Unit :=
  ⟨Bool, Bool, Bool, (fun k => (k, k)) <$> sample (unif Bool), fun k _ => pure (some k), fun k _ s => pure (s = k)⟩
/-- Asks once, and uses the answer on another message. -/
def reuse : leaky.Forger (Bytes × Bool) := fun _ => .ask (.inr []) fun s => pure ([0], s.getD false)
/-- The signer's answers reach the forger: with one request it wins for sure, and a guess wins half of the time. The count of
requests is met at one and not at zero. -/
def Answers : Prop := leaky.euf .closed reuse = 1 ∧ leaky.suf .closed reuse = 1 ∧
  leaky.euf .closed (fun _ => pure ([0], false)) = 1 / 2 ∧ ∀ k, (reuse k).Calls Sum.isRight 1 ∧ ¬ (reuse k).Calls Sum.isRight 0
/-- A KEM whose decapsulation ignores the first bit of the ciphertext. -/
def bendy : Kem Empty (fun _ => Unit) Bool :=
  ⟨Unit, Unit, Bool × Bool, pure ((), ()), fun _ => (fun k => ((false, k), k)) <$> sample (unif Bool), fun _ c => pure c.2⟩
/-- IND-CCA: under each KEM the challenge itself gets no key, and a changed ciphertext that keeps the key is seen. -/
def Capsules : Prop :=
  (∀ (Q K : Type) (R : Q → Type) [Fintype K] [Nonempty K] (kem : Kem Q R K) (E : Env Q R),
    kem.cca E (fun x => .ask (.inr x.2.1) fun r => pure (r = some x.2.2)) = 0) ∧
  bendy.cca .closed (fun x => .ask (.inr (true, x.2.1.2)) fun r => pure (r = some x.2.2)) = 1 / 2
/-- A PRF: a constant function is seen, and the same test does not see a function that gives its key at its one point. A collision needs two
inputs with one value. -/
def Functions : Prop := let D : Prog (Empty ⊕ Unit) (Two (fun _ => Unit) fun _ => Bool) Prop := .ask (.inr ()) fun y => pure (y = false)
  prf (K := Bool) .closed (fun _ _ => pure false) D = 1 / 2 ∧ prf (K := Bool) .closed (fun k _ => pure k) D = 0 ∧
  collision .closed (fun _ : Bool => pure ()) (pure (false, false)) = 0 ∧
  collision .closed (fun _ : Bool => pure ()) (pure (false, true)) = 1 ∧
  collision .closed (fun x : Bool => pure x) (pure (false, true)) = 0

/-! ## Proofs -/
section
variable {Q : Type} {R : Q → Type}
theorem pr_eq_one (E : Env Q R) {p : Prog Q R Prop} (e : ∀ s, ∀ r ∈ (lawWith E.answer p s).support, r.1) : E.Pr p = 1 := by
  simp only [pr_eq, fun s => win_eq_one E.answer (e s), mul_one, PMF.tsum_coe, ENNReal.toReal_one]
theorem pr_eq_zero (E : Env Q R) {p : Prog Q R Prop} (e : ∀ s, ∀ r ∈ (lawWith E.answer p s).support, ¬ r.1) : E.Pr p = 0 := by
  simp only [pr_eq, fun s => win_eq_zero E.answer (e s), mul_zero, tsum_zero, ENNReal.toReal_zero]
theorem mem_sample {α σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : PMF α} {s r} :
    r ∈ (lawWith h (sample p) s).support ↔ r.1 ∈ p.support ∧ r.2 = s := by
  rw [lawWith_sample, PMF.mem_support_map_iff]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨ha, rfl⟩, fun ⟨ha, e⟩ => ⟨r.1, ha, e ▸ rfl⟩⟩
theorem pr_pure (a : Prop) : Env.closed.Pr (pure a) = if a then 1 else 0 := by
  rw [pr_eq]; simp only [win_pure, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; split_ifs <;> simp
theorem size_half {n : ℕ} (v : Vec n Fq) : size (centred v) ≤ 4190208 := size_le_iff.2 fun i => by
  have := ZMod.natAbs_valMinAbs_le (v i); simpa [q, centred] using this
/-- The host of random oracles. -/
def tables (ν : (z : Q) → PMF (R z)) : (x : Q) → ((z : Q) → Option (R z)) → PMF (R x × ((z : Q) → Option (R z))) :=
  (Env.random ν).answer
theorem pr_random (ν : (z : Q) → PMF (R z)) (p : Prog Q R Prop) :
    (Env.random ν).Pr p = (win (tables ν) p fun _ => none).toReal := by
  rw [pr_eq]; exact congrArg _ (mean_pure _ (win (Env.random ν).answer p))
end
/-- A value that a shift of the argument moves by any amount is uniform. -/
theorem slide {M : Type} [Fintype M] [AddGroup M] (L : M → Fq) (v : Fq → M) (h : ∀ r m, L (v r + m) = r + L m)
    (g : Fq → ℝ≥0∞) : mean (unif M) (fun m => g (L m)) = mean (unif Fq) g := by
  rw [← mean_const (unif Fq) (mean (unif M) fun m => g (L m))]
  have e (r : Fq) : mean (unif M) (fun m => g (L m)) = mean (unif M) fun m => g (r + L m) := by
    rw [← mean_unif_equiv (Equiv.addLeft (v r)) fun m => g (L m)]; simp only [Equiv.coe_addLeft, h]
  rw [mean_congr _ fun r _ => e r, mean_comm]
  refine (mean_congr _ fun m _ => ?_).trans (mean_const _ _)
  exact mean_unif_equiv (Equiv.addRight (L m)) g
theorem short_share (b : ℕ) : mean (unif Fq) (fun y => ind (y.valMinAbs.natAbs ≤ b)) ≤ (2 * b + 1 : ℕ) / q := by
  have := mean_unif_set {y : Fq | y.valMinAbs.natAbs ≤ b} (2 * b + 1) (by
    refine (Set.encard_le_encard (t := ((Icc (-b : ℤ) b).image fun z : ℤ => (z : Fq) : Finset Fq)) fun y hy => ?_).trans ?_
    · simp only [coe_image, Set.mem_image, mem_coe, mem_Icc]
      have : y.valMinAbs.natAbs ≤ b := hy
      exact ⟨y.valMinAbs, ⟨by omega, by omega⟩, ZMod.coe_valMinAbs y⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast card_image_le.trans (by rw [Int.card_Icc]; omega))
  rwa [ZMod.card] at this
theorem share_real (b : ℕ) : (((2 * b + 1 : ℕ) : ℝ≥0∞) / q).toReal = (2 * b + 1) / q := by
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; push_cast; rfl

theorem blindMlwe : BlindMlwe := fun W => by
  refine ⟨fun χ D => sub_eq_zero.2 ?_, fun k => ?_⟩
  · exact ((Same.right _ fun a => Same.sample_const _ _).trans (Same.right _ fun a => Same.sample_const _ _).symm).pr _
  · have one : W.env.Pr (do let a ← W.matrix; (pure (image a.2 (← sample (pure k)) = a.2.app (modq k.1) + modq k.2) : W.Prog Prop)) = 1 :=
      pr_eq_one _ fun s r hr => by
        simp only [mem_bind, mem_pure, mem_sample] at hr
        obtain ⟨a, -, x, ⟨hx, -⟩, rfl⟩ := hr
        rw [(PMF.mem_support_pure_iff _ _).1 hx]; rfl
    have few : W.env.Pr (do let a ← W.matrix; (pure ((← sample (unif (Vec 6 Fq))) = a.2.app (modq k.1) + modq k.2) : W.Prog Prop)) ≤ 1 / 2 := by
      rw [pr_eq]
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le W.env.start fun s _ => ?_)
      rw [win_bind]
      refine mean_le (lawWith W.env.answer W.matrix s) fun r _ => ?_
      rw [win_sample_bind]; simp only [win_pure]
      refine (mean_ind_eq (unif (Vec 6 Fq)) _).trans_le ?_
      rw [unif_apply, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact ENNReal.inv_le_inv.2 (by exact_mod_cast Fintype.one_lt_card (α := Vec 6 Fq))
    show 1 / 2 ≤ _ - _
    erw [one]; linarith

theorem app_share {x : Vec 5 Fq} (hx : x ≠ 0) (b : ℕ) :
    mean (unif Mat) (fun A => ind (size (centred (-A.app x)) ≤ b)) ≤ (2 * b + 1 : ℕ) / q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  let c : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), i.modNat)
  refine le_trans (mean_ind_mono _ fun A _ h => size_le_iff.1 h c) ?_
  refine (slide (fun A : Mat => (-A.app x) c) (fun r _ j k => if j = i.divNat ∧ k = 0 then -(r * (x i)⁻¹) else 0)
    (fun r A => ?_) fun y => ind (y.valMinAbs.natAbs ≤ b)).trans_le (short_share b)
  simp only [Pi.neg_apply, Mat.app, c, modNat_pair]
  simp only [Pi.add_apply (ι := Fin 6), Pi.add_apply (ι := Fin 5)]
  have e (j : Fin 5) : ringMul (fun k => if j = i.divNat ∧ k = 0 then -(r * (x i)⁻¹) else 0) x j i.modNat =
      if j = i.divNat then -r else 0 := by
    split_ifs with hj
    · subst hj
      rw [ringMul, sum_eq_single i.modNat]
      · have : x i ≠ 0 := hi
        simp only [le_refl, if_true, sub_self, and_self, pair_div_mod]; field_simp
      · intro e _ he
        have : i.modNat - e ≠ 0 := sub_ne_zero.2 he.symm
        simp [this]
      · simp
    · simp [ringMul, hj]
  simp only [add_ringMul, sum_add_distrib, e, sum_ite_eq', mem_univ, if_true]
  ring
theorem blindMsis : BlindMsis := by
  have main (b₁ b₂ : ℕ) (B u) : World.rom.msis b₁ b₂ (fitted B u) ≤ (2 * b₂ + 1) / q := by
    have : World.rom.msis b₁ b₂ (fitted B u) = (Env.random fun _ : Bytes => unif Out).Pr
        (sample (unif (Rho × Mat)) >>= fun a => B a.1 >>= fun x => pure ((x, u a x) ≠ 0 ∧ a.2.app x + u a x = 0 ∧
          size (centred x) ≤ b₁ ∧ size (centred (u a x)) ≤ b₂)) := by
      refine congrArg (Env.random fun _ : Bytes => unif Out).Pr (congrArg (Prog.draw _) (funext fun a => ?_))
      exact bind_assoc (B a.1) _ _
    rw [this, pr_random, win_sample_bind, ← share_real]
    refine ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [q])) ((mean_unif_prod _).trans_le (mean_le _ fun rho _ => ?_))
    simp only [win_bind, win_pure]
    refine (mean_comm (unif Mat) (lawWith _ (B rho) _) _).trans_le (mean_le _ fun r _ => ?_)
    by_cases h : r.1 = 0
    · refine le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun A _ w => w.1 ?_) (zero_le)
      have := w.2.1; rw [h, app_zero, zero_add] at this; rw [h, this]; rfl
    · exact (mean_ind_mono _ fun A _ w => eq_neg_of_add_eq_zero_right w.2.1 ▸ w.2.2.2).trans (app_share h b₂)
  refine ⟨main, fun B u => (main _ _ B u).trans (by norm_num [q]), pr_eq_one _ fun s r hr => ?_, fun W y l => pr_eq_zero _ fun s r hr => ?_⟩
  · obtain ⟨a, -, hr⟩ := mem_bind.1 hr
    obtain rfl := mem_pure.1 hr
    exact ⟨fun e => absurd (show (1 : Fq) = 0 from congrFun (congrArg Prod.fst e) 0) (by decide), add_neg_cancel _, size_half _, size_half _⟩
  · simp only [pure_bind, mem_bind, mem_pure] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact fun w => absurd w.2.2.1 (not_le.2 (l _))

theorem scale_share {o : Out} (ho : sampleInBall o ≠ 0) (w : Vec 6 Fq) (z : Vec 6 Fq) (b : ℕ) :
    mean (unif (Vec 6 Fq)) (fun t => ind (size (centred (w - (z - scale (sampleInBall o) t))) ≤ b)) ≤ (2 * b + 1 : ℕ) / q := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ho
  have u : ((sampleInBall o k : ℤ) : Fq) ≠ 0 := by
    have h1 := natAbs_sampleInBall_le o k
    have h0 : sampleInBall o k ≠ 0 := hk
    rcases (by omega : sampleInBall o k = 1 ∨ sampleInBall o k = -1) with e | e <;> simp [e]
  let c : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), k)
  refine le_trans (mean_ind_mono _ fun t _ h => size_le_iff.1 h c) ?_
  refine (slide (fun t : Vec 6 Fq => (w - (z - scale (sampleInBall o) t)) c)
    (fun r => Pi.single (finProdFinEquiv ((0 : Fin 6), (0 : Fin 256))) (r * ((sampleInBall o k : ℤ) : Fq)⁻¹))
    (fun r t => ?_) fun y => ind (y.valMinAbs.natAbs ≤ b)).trans_le (short_share b)
  have e : scale (sampleInBall o) (Pi.single (finProdFinEquiv ((0 : Fin 6), (0 : Fin 256)))
      (r * ((sampleInBall o k : ℤ) : Fq)⁻¹) : Vec 6 Fq) c = r := by
    simp only [scale, c, modNat_pair, divNat_pair]
    rw [ringMul, sum_eq_single 0]
    · simp only [Fin.zero_le, if_true, sub_zero, Pi.single_eq_same]; field_simp
    · intro e _ he
      rw [Pi.single_eq_of_ne (fun h => he (congrArg Prod.snd (finProdFinEquiv.injective h))), mul_zero]
    · simp
  simp only [scale_add, Pi.sub_apply, Pi.add_apply, e]
  ring
theorem blindStmsis : BlindStmsis := fun W => by
  have main (b₁ b₂ : ℕ) (B) : W.stmsis b₁ b₂ (fun a _ => B a) ≤ (2 * b₂ + 1) / q + zeroChallenge W B := by
    let core : W.Prog ((Rho × Mat) × World.Target × Out) := do
      let a ← W.matrix; let y ← B a; let o ← W.hash (y.1 ++ w1Encode y.2.1); pure (a, y, ← W.hash (take 48 o))
    have e1 : W.stmsis b₁ b₂ (fun a _ => B a) = W.env.Pr (sample (unif (Vec 6 Fq)) >>= fun t => core >>= fun r =>
        pure (r.2.1.1.length = 64 ∧ size (centred r.2.1.2.2) ≤ b₁ ∧ size (centred ((fun k => (523776 * (r.2.1.2.1 k).val : Fq)) -
          (r.1.2.app r.2.1.2.2 - scale (sampleInBall r.2.2) t))) ≤ b₂)) := by
      simp only [core, bind_assoc, pure_bind]
      refine Eq.trans ?_ ((Same.sample_comm _ _ _).pr _).symm
      simp only [World.stmsis, challengeOf, bind_assoc, pure_bind]; rfl
    have e2 : zeroChallenge W B = W.env.Pr (core >>= fun r => pure (sampleInBall r.2.2 = 0)) := by
      simp only [core, zeroChallenge, challengeOf, bind_assoc, pure_bind]; rfl
    rw [e1, e2, add_comm]
    refine pr_le_add_const _ (by positivity) fun s => ?_
    rw [win_sample_bind, ← share_real, ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [q]))]
    simp only [win_bind _ core, win_pure]
    refine (mean_comm (unif (Vec 6 Fq)) (lawWith _ core s) _).trans_le (le_trans (mean_mono _ fun r _ => ?_) (mean_add_const _ _ _).le)
    by_cases h : sampleInBall r.1.2.2 = 0
    · rw [if_pos h]; exact (mean_ind_le_one _ _).trans le_self_add
    · exact ((mean_ind_mono _ fun t _ w => w.2.2).trans (scale_share h _ _ b₂)).trans le_add_self
  refine ⟨main, fun B => (main _ _ B).trans (add_le_add_left (by norm_num [q]) _), fun y l => pr_eq_zero _ fun s r hr => ?_⟩
  simp only [pure_bind, mem_bind, mem_pure] at hr
  obtain ⟨a, -, t, -, c, -, rfl⟩ := hr
  exact fun w => l.elim (fun l => absurd w.2.1 (not_le.2 l)) fun l => l w.1

theorem replays : Replays :=
  have two {m : Bytes} {b : Bool} (h : (m, some b) ≠ ([], some false)) : True ∧ (m, some b) ∉ [([], some false)] :=
    ⟨trivial, fun k => h (List.mem_singleton.1 k)⟩
  ⟨(pr_pure _).trans (if_neg (by simp)), (pr_pure _).trans (if_neg fun h => h.2 List.mem_cons_self),
    (pr_pure _).trans (if_neg (by simp)), (pr_pure _).trans (if_pos (two (by decide))),
    (pr_pure _).trans (if_pos (by simp)), (pr_pure _).trans (if_pos (two (by decide)))⟩

theorem coin_half (f : Bool → Prop) (h : f false ↔ ¬ f true) :
    Env.closed.Pr (sample (unif Bool) >>= fun b => pure (f b)) = 1 / 2 := by
  have half : ∀ b : Bool, unif Bool b = 2⁻¹ := fun b => by simp
  rw [pr_eq]
  refine (congrArg ENNReal.toReal ((mean_congr Env.closed.start fun s _ => ?_).trans (mean_const _ 2⁻¹))).trans (by simp)
  simp only [win_sample_bind, tsum_fintype, Fintype.sum_bool, win_pure, half]
  by_cases t : f true <;> simp [t, h]
theorem coin_sure (f : Bool → Prop) (h : ∀ b, f b) : Env.closed.Pr (sample (unif Bool) >>= fun b => pure (f b)) = 1 :=
  pr_eq_one _ fun s r hr => by
    obtain ⟨a, -, hr⟩ := mem_bind.1 hr
    obtain rfl := mem_pure.1 hr
    exact h _
theorem answers : Answers :=
  ⟨coin_sure (fun k => k = k ∧ ([0] : Bytes) ∉ [[]]) (by simp),
    coin_sure (fun k => k = k ∧ (([0] : Bytes), some k) ∉ [([], some k)]) (by simp),
    coin_half (fun k => false = k ∧ ([0] : Bytes) ∉ []) (by simp),
    fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, fun h => absurd h.1 (by decide)⟩⟩
theorem capsules : Capsules := by
  refine ⟨fun Q K R _ _ kem E => ?_, ?_⟩
  · have z (f : kem.CT × K → K → K) : E.Pr (do
        let k ← kem.keygen; let c ← kem.encaps k.1; let u ← sample (unif K); pure (none = some (f c u))) = 0 :=
      pr_eq_zero _ fun s r hr => by
        simp only [mem_bind, mem_pure] at hr
        obtain ⟨_, -, _, -, _, -, rfl⟩ := hr; exact nofun
    simp only [Kem.cca, Prog.via, if_true]
    exact (congrArg₂ (· - ·) (z fun c _ => c.2) (z fun _ u => u)).trans (sub_self 0)
  · have real : Env.closed.Pr (sample (unif Bool) >>= fun k => sample (unif Bool) >>= fun _ => pure (some k = some k)) = 1 :=
      ((Same.right _ fun _ => Same.sample_const _ _).pr _).trans (coin_sure _ fun _ => rfl)
    have ideal : Env.closed.Pr (sample (unif Bool) >>= fun k => sample (unif Bool) >>= fun u => pure (some k = some u)) = 1 / 2 := by
      have half : ∀ b : Bool, unif Bool b = 2⁻¹ := fun b => by simp
      rw [pr_eq]
      refine (congrArg ENNReal.toReal ((mean_congr Env.closed.start fun s _ => ?_).trans (mean_const _ 2⁻¹))).trans (by simp)
      simp only [win_sample_bind, tsum_fintype, Fintype.sum_bool, win_pure, half]
      simp [← add_mul, ENNReal.inv_two_add_inv_two]
    have ne (k : Bool) : (true, k) ≠ (false, k) := nofun
    refine (congrArg₂ (· - ·) (Eq.trans ?_ real) (Eq.trans ?_ ideal)).trans (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2) <;>
      exact congrArg Env.closed.Pr (congrArg (Prog.draw _) (funext fun k => congrArg (Prog.draw _) (funext fun u =>
        by dsimp only [Prog.bind, Prog.via]; erw [if_neg (ne k)]; rfl)))
theorem functions : Functions := by
  unfold Functions; intro D
  have ideal : Env.closed.Pr (aside (fun _ => unif Bool) D) = 1 / 2 := by
    refine Eq.trans ?_ (coin_half (· = false) (by simp))
    have : aside (fun _ : Unit => unif Bool) D = sample (unif Bool) >>= fun b => pure (b = false) := rfl
    rw [this]
  refine ⟨?_, ?_, (pr_pure _).trans (if_neg (by simp)), (pr_pure _).trans (if_pos (by simp)),
    (pr_pure _).trans (if_neg (by simp))⟩
  · exact (congrArg₂ (· - ·) (coin_sure (fun _ => false = false) fun _ => rfl) ideal).trans (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)
  · exact (congrArg₂ (· - ·) (coin_half (· = false) (by simp)) ideal).trans (sub_self _)
end Common.Ladder.Problems
