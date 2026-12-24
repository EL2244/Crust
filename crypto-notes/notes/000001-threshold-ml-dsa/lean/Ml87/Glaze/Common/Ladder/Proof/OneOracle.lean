import Ml87.Glaze.Common.Ladder.Proof.Merge
import Ml87.Glaze.Common.Tools.Encoding
import Ml87.Glaze.Common.Tools.Challenge
-- A copy of `Common.Ladder.Proof.OneOracle` at the constants of ML-DSA-87, with the lemmas of `Common.Ladder.Proof.Law` and `Common.Ladder.Proof.Ring` that it needs.
/-! # From the two hash calls to the one oracle -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {n m : ℕ} (hp : Law.Calls o p n) (e : n ≤ m) : Law.Calls o p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) e
  | ask x k ih => exact ⟨hp.1.trans e, fun r => ih r (hp.2 r) (by omega)⟩
theorem calls_bind {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (hp : Law.Calls o p n)
    (hf : ∀ a, Law.Calls o (f a) m) : Law.Calls o (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact calls_mono (hf a) (by omega)
  | draw p k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => calls_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
theorem win_le_one (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R Prop) (s : σ) : win h p s ≤ 1 := PMF.coe_le_one _ _
theorem win_sample_bind (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (f : α → Prog Q R Prop) (s : σ) :
    win h (sample p >>= f) s = ∑' a, p a * win h (f a) s := by
  simp only [win, lawWith_sample_bind, PMF.map_bind, PMF.bind_apply]
theorem pr_eq (E : Env Q R) (p : Prog Q R Prop) : E.Pr p = (∑' s, E.start s * win E.answer p s).toReal := by
  rw [Env.Pr, law_true]
theorem scale_neg {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) : scale c (-v) = -scale c v := by
  rw [← zero_sub, scale_sub, Common.scale_zero, zero_sub]
theorem natAbs_sampleInBall_le (o : Out) (k) : (sampleInBall o k).natAbs ≤ 1 := by
  have := sampleInBall_abs o k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem sum_natAbs_sampleInBall (o : Out) : ∑ k, (sampleInBall o k).natAbs ≤ 60 := by
  have := sampleInBall_sum o; simp only [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem serve_bind' (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [bind_def, Prog.bind, Prog.serve] at *; simp only [ih]
  | ask x k ih => simp only [bind_def, Prog.bind, Prog.serve, bind_bind] at *; simp only [ih]
theorem calls_serve_one {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls (fun _ => true) (h x s) 1)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls (fun _ => true) p n) (s : σ) : Law.Calls (fun _ => true) (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    have h1 : 1 ≤ n := hp.1
    exact calls_mono (calls_bind (hh x s) fun r => ih r.1 (hp.2 r.1) r.2) (by simp; omega)
theorem win_eq_mean (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R Prop) (s : σ) :
    win h p s = mean (lawWith h p s) fun r => ind r.1 := by rw [win, ← mean_ind_true, mean_map]
/-- The host of random oracles. -/
def randomHost {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) :
    (x : Z) → ((z : Z) → Option (V z)) → PMF (V x × ((z : Z) → Option (V z))) := (Env.random ν).answer
theorem pr_random {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (Env.random ν).Pr p = (win (randomHost ν) p fun _ => none).toReal := by
  rw [pr_eq]; exact congrArg _ (mean_pure _ (win (Env.random ν).answer p))
theorem win_random {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (T : (z : Z) → Option (V z)) :
    win (randomHost ν) p T = mean (lazy ν p T) ind := by
  rw [mean_ind_true, ← lawWith_random]; rfl
theorem pr_one (κ : PMF Chal) (p : One Prop) :
    (Env.random fun _ : Point => κ).Pr p = (win (oneHost κ) p fun _ => none).toReal := pr_random _ p

theorem merged_calls (x : Bytes) (T : Tab) : Law.Calls (fun _ => true) (merged x T) 1 := by
  unfold merged
  split
  · trivial
  · intro o _
    show Law.Calls _ (match parse x with | none => _ | some (mu, w1) => _) 1
    split
    · trivial
    · exact ⟨le_rfl, fun _ _ _ => trivial⟩
theorem challengeOf_calls (mu : Bytes) (w1 : Vec 8 (ZMod 16)) : Law.Calls (fun _ => true) (challengeOf (M := P) call mu w1) 2 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
theorem parse_append {mu : Bytes} (h : mu.length = 64) (w1 : Vec 8 (ZMod 16)) : parse (mu ++ w1Encode w1) = some (mu, w1) := by
  cases e : parse (mu ++ w1Encode w1) with
  | none => unfold parse at e; rw [dif_pos ⟨(mu, w1), h, rfl⟩] at e; cases e
  | some y =>
    obtain ⟨h1, h2⟩ := parse_spec e
    obtain ⟨e1, e2⟩ := List.append_inj h2 (h.trans h1.symm)
    rw [e1, w1Encode_injective e2]

/-- The solver and the two calls that give its challenge. -/
def core (p : P World.Target) : P (World.Target × Chal) := do
  let y ← p; let r ← challengeOf call y.1 y.2.1; pure (y, r.2)
/-- The condition of the problem with two calls. -/
def Solved (ζ : ℕ) (A : Mat) (t : Vec 8 Fq) (r : World.Target × Chal) : Prop := r.1.1.length = 64 ∧
  size (centred r.1.2.2) ≤ ζ ∧ size (centred (spread r.1.2.1 - (A.app r.1.2.2 - scale r.2 t))) ≤ ζ
/-- The challenge comes from the table's two entries. -/
theorem core_linked (p : P World.Target) {s : Tab × Tab'} (hs : Fresh s) : ∀ r ∈ (lawWith both (core p) s).support,
    ∃ o o', r.2.1 (r.1.1.1 ++ w1Encode r.1.1.2.1) = some o ∧ r.2.1 (take 64 o) = some o' ∧ r.1.2 = sampleInBall o' := by
  intro r hr
  simp only [core, challengeOf, lawWith_bind, lawWith_call, lawWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hr
  obtain ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩ := hr
  obtain ⟨f1, e1, -⟩ := both_step (fresh_end p hs a ha) hb
  obtain ⟨-, e2, keep⟩ := both_step f1 hc
  exact ⟨b.1, c.1, keep _ _ e1, e2, by simp only⟩
/-- The last step of the published game. -/
def check (ζ : ℕ) (A : Mat) (t : Vec 8 Fq) (r : World.Target × Chal) : One Prop := do
  let u := spread r.1.2.1 - (A.app r.1.2.2 + scale r.2 t)
  pure (size (centred u) ≤ ζ ∧ size (centred r.1.2.2) ≤ ζ ∧ size r.2 ≤ ζ ∧ (← call (r.1.1, u + A.app r.1.2.2 + scale r.2 t)) = r.2)

theorem point_le {ζ n : ℕ} (hζ : 1 ≤ ζ) (A : Mat) (t : Vec 8 Fq) {p : P World.Target} (hp : Law.Calls (fun _ => true) p n) :
    win (randomHost fun _ : Bytes => unif Out) (Solved ζ A (-t) <$> core p) (fun _ => none) ≤
      win (oneHost ballLaw) ((core p).serve merged (fun _ => none) >>= fun r => check ζ A t r.1) (fun _ => none) +
        ((n + 2) * (0 + (n + 2)) : ℕ) / 2 ^ 512 := by
  have hs : Fresh (fun _ => none, fun _ => none) := fun _ _ _ _ => rfl
  have hc : Law.Calls (fun _ => true) (core p) (n + 2) :=
    calls_bind hp fun y => calls_bind (m := 0) (challengeOf_calls _ _) fun _ => trivial
  have e1 : win (randomHost fun _ : Bytes => unif Out) (Solved ζ A (-t) <$> core p) (fun _ => none) =
      mean (lawWith both (core p) (fun _ => none, fun _ => none)) fun r => ind (Solved ζ A (-t) r.1) := by
    rw [win_random, ← both_exact _ hs, mean_map, lawWith_map, mean_map]
  have e2 : win (oneHost ballLaw) ((core p).serve merged (fun _ => none) >>= fun r => check ζ A t r.1) (fun _ => none) =
      mean (lawWith both (core p) (fun _ => none, fun _ => none)) fun r => win (oneHost ballLaw) (check ζ A t r.1) r.2.2 := by
    rw [win_bind, lawWith_serve]
    exact mean_map (lawWith both (core p) (fun _ => none, fun _ => none)) (fun r => ((r.1, r.2.1), r.2.2))
      fun r => win (oneHost ballLaw) (check ζ A t r.1.1) r.2
  rw [e1, e2]
  refine (mean_le_add_bad _ (B := fun r => ¬ Good r.2) (fun _ => ind_le_one _) fun r hr hg => ?_).trans
    (add_le_add le_rfl (bad_le _ hc hs (fun _ _ _ _ h => by cases h) (by simp [Few])))
  by_cases hw : Solved ζ A (-t) r.1
  swap
  · simp [ind_neg hw]
  obtain ⟨o, o', h1, h2, h3⟩ := core_linked p hs r hr
  obtain ⟨o'', h4, h5⟩ := not_not.1 hg _ _ o (parse_append hw.1 _) h1
  obtain rfl : o' = o'' := Option.some.inj (h2.symm.trans h4)
  rw [ind_pos hw, check, win_bind, lawWith_call, show spread r.1.1.2.1 - (A.app r.1.1.2.2 + scale r.1.2 t) +
    A.app r.1.1.2.2 + scale r.1.2 t = spread r.1.1.2.1 by abel, oneHost_some _ h5]
  refine ((mean_pure _ _).trans ?_).ge
  rw [win_pure, if_pos]
  refine ⟨?_, hw.2.1, ?_, by simp only [h3]⟩
  · have := hw.2.2; rwa [scale_neg, sub_neg_eq_add] at this
  · rw [h3]; exact size_le_iff.2 fun k => (natAbs_sampleInBall_le _ k).trans hζ

theorem toOne_eq (B : Rho × Mat → Vec 8 Fq → P World.Target) (ζ : ℕ) (A : Mat) (t : Vec 8 Fq) :
    (do let (mu, u, z, c) ← toOne B A t
        pure (size (centred u) ≤ ζ ∧ size (centred z) ≤ ζ ∧ size c ≤ ζ ∧ (← call (mu, u + A.app z + scale c t)) = c) : One Prop) =
      sample (unif Rho) >>= fun rho => (core (B (rho, A) (-t))).serve merged (fun _ => none) >>= fun r => check ζ A t r.1 := by
  simp only [toOne, core, bind_assoc, serve_bind', pure_bind]
  rfl

theorem oneOracle : OneOracle := by
  intro ζ n B hζ hB
  refine ⟨?_, fun A t => ?_⟩
  · have real : World.rom.stmsis ζ ζ B = (mean (unif Mat) fun A => mean (unif (Vec 8 Fq)) fun t => mean (unif Rho) fun rho =>
        win (randomHost fun _ : Bytes => unif Out) (Solved ζ A (-t) <$> core (B (rho, A) (-t))) fun _ => none).toReal := by
      have : World.rom.stmsis ζ ζ B = (Env.random fun _ : Bytes => unif Out).Pr
          (sample (unif (Rho × Mat)) >>= fun a => sample (unif (Vec 8 Fq)) >>= fun t => Solved ζ a.2 t <$> core (B a t)) := by
        simp only [core, map_bind, map_pure]; rfl
      rw [this, pr_random, win_sample_bind]
      simp only [win_sample_bind]
      refine congrArg _ ((mean_unif_prod _).trans ((mean_comm ..).trans (congrArg _ (funext fun A => ?_))))
      refine (mean_comm ..).trans ?_
      exact (mean_unif_equiv (Equiv.neg _) fun t => mean (unif Rho) fun rho =>
        win (randomHost fun _ : Bytes => unif Out) (Solved ζ A t <$> core (B (rho, A) t)) fun _ => none).symm
    have one : stmsisOne ballLaw ζ (toOne B) = (mean (unif Mat) fun A => mean (unif (Vec 8 Fq)) fun t => mean (unif Rho) fun rho =>
        win (oneHost ballLaw) ((core (B (rho, A) (-t))).serve merged (fun _ => none) >>= fun r => check ζ A t r.1)
          fun _ => none).toReal := by
      simp only [stmsisOne, toOne_eq]
      rw [pr_one, win_sample_bind]
      simp only [win_sample_bind]; rfl
    have e : (((n : ℝ) + 2) ^ 2 / 2 ^ 512) = (((n + 2) * (0 + (n + 2)) : ℕ) / 2 ^ 512 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]; push_cast; ring
    rw [real, one, e]
    refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => win_le_one ..)
      (by finiteness) ?_
    simp only [← mean_add_const]
    exact mean_mono _ fun A _ => mean_mono _ fun t _ => mean_mono _ fun rho _ => point_le hζ A t (hB _ _)
  · rw [toOne, sample_bind]
    intro rho _
    refine calls_bind (calls_serve_one merged_calls (hB _ _) _) fun ⟨⟨mu, w1, z⟩, T⟩ => ?_
    exact calls_bind (m := 0) (calls_serve_one merged_calls (challengeOf_calls mu w1) T) fun _ => trivial
end Common.Ladder
