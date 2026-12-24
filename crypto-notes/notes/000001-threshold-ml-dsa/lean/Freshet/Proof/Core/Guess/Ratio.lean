import Freshet.Proof.Core.Guess.Wrap
/-! # The ratio step

The two simulating adversaries, with slot `n`'s point drawn as the signer draws it or uniformly, differ in one draw at
most, made once. Where the image of a nonce is at most `1 + e` times as likely as a uniform point, the reduction's chance
against the first is at most `1 + e` times its chance against the second; the other matrices have a share at most `δ`. -/
noncomputable section
namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **A ratio along a run.** Two hosts whose steps keep, for every continuation, a factor `Ψ` of the state that is at
least one, serve every program within the factor of the first state. -/
theorem oddsAt_serve_ratio {Q α σ : Type} {R : Q → Type} {k k' : (x : Q) → σ → Prg (R x × σ)} (Ψ : σ → ℝ≥0∞)
    (hΨ : ∀ s, 1 ≤ Ψ s)
    (step : ∀ x s (G G' : R x × σ → Prg Prop) T, (∀ r T', oddsAt (G r) T' ≤ Ψ r.2 * oddsAt (G' r) T') →
      oddsAt (k x s >>= G) T ≤ Ψ s * oddsAt (k' x s >>= G') T)
    (p : Prog Q R α) (s : σ) (fin' : α × σ → Prg Prop) (T : Tab fun _ : Bytes => Out) :
    oddsAt (p.serve k s >>= fin') T ≤ Ψ s * oddsAt (p.serve k' s >>= fin') T := by
  induction p using Prog.induction_do generalizing s T with
  | hp a =>
    simp only [serve_pure, pure_bind]
    exact le_mul_of_one_le_left' (hΨ s)
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    rw [oddsAt_sample, oddsAt_sample, ← mean_mul]
    exact mean_mono _ fun b _ => ih b s T
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact step x s (fun r => (f r.1).serve k r.2 >>= fin') (fun r => (f r.1).serve k' r.2 >>= fin') T
      fun r T' => ih r.1 r.2 T'
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The simulating adversary, run by the reductions' host and the signer of `ShortLived` together. -/
def c2 (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) (D : ZMod 512 → PMF S.X) (x : Move S.X S.Off)
    (u : WS × (Sim × ShortLived.State S)) : Prg (x.Reply × (WS × (Sim × ShortLived.State S))) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (wrap S n a D x u.1).serve (comp a o₀) u.2

/-- The reduction's output from the end of the run. -/
def outN (r : (Bytes × Salt × Sig) × WS × (Sim × ShortLived.State S)) : Bytes × List Sig :=
  if r.2.2.1.stopped then ([], []) else
    (formatted (if r.2.1.stop then junk else r.1).2.1 (if r.2.1.stop then junk else r.1).1,
      [(if r.2.1.stop then junk else r.1).2.2])

/-- **The reduction's game against the simulating adversary, as one host.** -/
theorem odds_embed_advN (n : ℕ) (o₀ : S.Off) (𝒜 : Adversary S) (D : Rho × Mat → ZMod 512 → PMF S.X) :
    oddsAt (ShortLived.game S (embed o₀ (advN S n 𝒜 D))) (fun _ => none) =
      mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
        oddsAt ((𝒜 a).serve (c2 n a o₀ (D a)) (WS.start, Sim.start, ⟨s, none, 0, fun _ => none⟩) >>= fun r =>
          winsWith S call a (outN r) r.2.2.2.t r.2.2.2.sessions) (fun _ => none) := by
  unfold ShortLived.game
  rw [oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  unfold embed embedWith advN
  simp only [serve_seq, serve_pure, LawfulMonad.bind_assoc, pure_bind]
  rw [serve_serve_pair, serve_serve_pair]
  simp only [bind_map_left]
  rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem leaves_map_of {Q α β : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (p : Prog Q R α)
    (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  rw [← bind_pure_comp]; exact ShortLived.Steps.leaves_seq h fun a ha => ha

theorem leaves_serve_fst' {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop}
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R β) (hp : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact ShortLived.Steps.leaves_seq' (h x s) fun r => ih r.1 (hp r.1) r.2

/-- Slot `n`'s draw: the only step where the law `D` is read. -/
def IsDraw (n : ℕ) (x : Move S.X S.Off) (w : WS) : Prop := ∃ g, x = .show n g ∧ w.key.isSome ∧ w.nG = none

/-- Away from slot `n`'s draw, the simulating adversary's step does not read `D` and keeps slot `n`'s rotation. -/
theorem wrap_other (n : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (w : WS) (h : ¬ IsDraw n x w) :
    (∀ D D' : ZMod 512 → PMF S.X, wrap S n a D x w = wrap S n a D' x w) ∧
    ∀ D, Leaves (fun r => r.2.nG = w.nG) (wrap S n a D x w) := by
  cases x with
  | hash y => exact ⟨fun _ _ => rfl, fun D => leaves_map _ fun _ => rfl⟩
  | key r o =>
    refine ⟨fun _ _ => rfl, fun D => ShortLived.Steps.leaves_seq' _ fun rep => ?_⟩
    cases rep <;> rfl
  | «show» k g =>
    by_cases hk : k = n
    · subst hk
      have hp : ¬ (w.key.isSome ∧ w.nG = none) → ∀ D : ZMod 512 → PMF S.X, wrap S k a D (.show k g) w = pure (none, w) := by
        intro hc D
        rcases hkey : w.key with _ | t <;> rcases hg : w.nG with _ | g0
        · simp [wrap, hkey, hg]
        · simp [wrap, hkey, hg]
        · exact absurd ⟨by simp [hkey], hg⟩ hc
        · simp [wrap, hkey, hg]
      have hc : ¬ (w.key.isSome ∧ w.nG = none) := fun c => h ⟨g, rfl, c.1, c.2⟩
      exact ⟨fun D D' => by rw [hp hc D, hp hc D'], fun D => by rw [hp hc D]; rfl⟩
    · refine ⟨fun D D' => by simp [wrap, hk], fun D => ?_⟩
      simp only [wrap, if_neg hk]
      split
      · rfl
      · exact ShortLived.Steps.leaves_seq' _ fun rep => by split <;> rfl
  | bind k msg w1 =>
    refine ⟨fun _ _ => rfl, fun D => ?_⟩
    simp only [wrap]
    split
    · split
      · exact ShortLived.Steps.leaves_seq' _ fun _ => ShortLived.Steps.leaves_seq' _ fun _ =>
          ShortLived.Steps.leaves_seq' _ fun _ => rfl
      · rfl
    · exact ShortLived.Steps.leaves_seq' _ fun _ => rfl
  | answer k =>
    refine ⟨fun _ _ => rfl, fun D => ?_⟩
    simp only [wrap]
    split
    · split <;> rfl
    · split
      · rfl
      · exact ShortLived.Steps.leaves_seq' _ fun _ => rfl

/-- The factor: `1 + e` until slot `n` is shown, `1` after. -/
def Ψn (e : ℝ) (u : WS × (Sim × ShortLived.State S)) : ℝ≥0∞ := if u.1.nG.isNone then .ofReal (1 + e) else 1

theorem one_le_Ψn {e : ℝ} (he : 0 ≤ e) (u : WS × (Sim × ShortLived.State S)) : 1 ≤ Ψn e u := by
  unfold Ψn; split
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact le_rfl

/-- **Each step keeps the factor.** -/
theorem c2_ratio (n : ℕ) (a : Rho × Mat) (o₀ : S.Off) {e : ℝ} (he : 0 ≤ e)
    (hr : ∀ g, RatioLe (.ofReal (1 + e)) (realD S a g) (unifD S a g)) (x : Move S.X S.Off)
    (u : WS × (Sim × ShortLived.State S)) (G G' : x.Reply × (WS × (Sim × ShortLived.State S)) → Prg Prop)
    (T : Tab fun _ : Bytes => Out) (hG : ∀ r T', oddsAt (G r) T' ≤ Ψn e r.2 * oddsAt (G' r) T') :
    oddsAt (c2 n a o₀ (realD S a) x u >>= G) T ≤ Ψn e u * oddsAt (c2 n a o₀ (unifD S a) x u >>= G') T := by
  by_cases hd : IsDraw n x u.1
  · obtain ⟨g, rfl, hkey, hg⟩ := hd
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hkey
    have hc : ∀ D : ZMod 512 → PMF S.X, c2 n a o₀ D (.show n g) u =
        sample (D g) >>= fun x => pure (some x, ({ u.1 with nG := some g } : WS), u.2) := by
      intro D
      simp only [c2, wrap, if_true, ht, hg, serve_seq, serve_sample, serve_pure, map_eq_bind_pure_comp,
        LawfulMonad.bind_assoc, pure_bind, Function.comp]
    rw [hc, hc]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    rw [oddsAt_sample, oddsAt_sample]
    have hΨ : Ψn e u = .ofReal (1 + e) := by simp [Ψn, hg]
    rw [hΨ]
    calc mean (realD S a g) (fun x => oddsAt (pure (some x, ({ u.1 with nG := some g } : WS), u.2) >>= G) T)
        ≤ mean (realD S a g) (fun x => oddsAt (pure (some x, ({ u.1 with nG := some g } : WS), u.2) >>= G') T) := by
          refine mean_mono _ fun x _ => ?_
          have := hG (some x, ({ u.1 with nG := some g } : WS), u.2) T
          simpa [Ψn] using this
      _ ≤ _ := (hr g).mean_le _
  · obtain ⟨hD, hL⟩ := wrap_other n a x u.1 hd
    have he' : c2 n a o₀ (realD S a) x u = c2 n a o₀ (unifD S a) x u := by simp only [c2, hD (realD S a) (unifD S a)]
    rw [he', oddsAt_seq, oddsAt_seq, ← mean_mul]
    refine mean_mono _ fun r hr' => ?_
    have hl : Leaves (fun r : x.Reply × (WS × (Sim × ShortLived.State S)) => r.2.1.nG = u.1.nG)
        (c2 n a o₀ (unifD S a) x u) := by
      unfold c2
      exact leaves_map_of _ _ (leaves_serve_fst' (comp a o₀) _ (hL (unifD S a)) u.2)
    have hn := lawWith_leaves hl T r hr'
    have hΨ : Ψn e r.1.2 = Ψn e u := by simp [Ψn, hn]
    rw [← hΨ]; exact hG r.1 r.2
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **The ratio step.** The reduction's chance against the simulating adversary with slot `n`'s point drawn as the
signer draws it is at most `1 + e` times its chance with a uniform point, plus `δ`. -/
theorem chance_real_le (n : ℕ) (o₀ : S.Off) (𝒜 : Adversary S) {e δ : ℝ} (he : 0 ≤ e) (hnear : ImageNear S e δ)
    (hδ : 0 ≤ δ) :
    ShortLived.chance S (embed o₀ (advN S n 𝒜 (realD S))) ≤
      (1 + e) * ShortLived.chance S (embed o₀ (advN S n 𝒜 (unifD S))) + δ := by
  unfold ShortLived.chance
  rw [pr_eq, pr_eq, odds_embed_advN, odds_embed_advN]
  set X : (Rho × Mat → ZMod 512 → PMF S.X) → Rho × Mat → ℝ≥0∞ := fun D a => mean S.share fun s =>
    oddsAt ((𝒜 a).serve (c2 n a o₀ (D a)) (WS.start, Sim.start, ⟨s, none, 0, fun _ => none⟩) >>= fun r =>
      winsWith S call a (outN r) r.2.2.2.t r.2.2.2.sessions) (fun _ => none) with hX
  set good : Mat → Prop := fun A => ∀ g, RatioLe (.ofReal (1 + e)) (S.nonce.map fun y => S.form (image A (rotP g y)))
    ((unif (Vec 6 Fq)).map S.form) with hgood
  have step : ∀ a, X (realD S) a ≤ .ofReal (1 + e) * X (unifD S) a + (if good a.2 then 0 else 1) := by
    intro a
    by_cases hg : good a.2
    · rw [if_pos hg, add_zero, hX]
      dsimp only
      rw [← mean_mul]
      refine mean_mono _ fun s _ => ?_
      have := oddsAt_serve_ratio (Ψn e) (one_le_Ψn he)
        (fun x u G G' T hG => c2_ratio n a o₀ he (fun g => hg g) x u G G' T hG) (𝒜 a)
        (WS.start, Sim.start, ⟨s, none, 0, fun _ => none⟩)
        (fun r => winsWith S call a (outN r) r.2.2.2.t r.2.2.2.sessions) (fun _ => none)
      simpa [Ψn, WS.start] using this
    · rw [if_neg hg]
      exact le_add_left (mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
  calc (mean (unif (Rho × Mat)) (X (realD S))).toReal
      ≤ (mean (unif (Rho × Mat)) fun a => .ofReal (1 + e) * X (unifD S) a + (if good a.2 then 0 else 1)).toReal := by
        refine ENNReal.toReal_mono ?_ (mean_mono _ fun a _ => step a)
        refine ne_top_of_le_ne_top (b := .ofReal (1 + e) + 1) (by simp) ?_
        refine mean_le _ fun a _ => add_le_add (mul_le_of_le_one_right' ?_) (by split <;> simp)
        exact mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _
    _ ≤ (1 + e) * (mean (unif (Rho × Mat)) (X (unifD S))).toReal + δ := by
        rw [mean_add, mean_mul]
        have hb : mean (unif (Rho × Mat)) (fun a => if good a.2 then (0 : ℝ≥0∞) else 1) ≤ .ofReal δ := by
          rw [mean_unif_prod]
          refine le_trans (le_of_eq ?_) hnear
          show (mean (unif Rho) fun _ => mean (unif Mat) fun b => if good b then (0 : ℝ≥0∞) else 1) = _
          rw [mean_const]
        have hX1 : mean (unif (Rho × Mat)) (X (unifD S)) ≤ 1 :=
          mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top hX1))
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal hδ hb
end Freshet.Core.Guess
