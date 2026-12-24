import Moulin.Proof.Chain.DitherAll
import Moulin.Proof.Chain.GateGuard
import Moulin.Proof.Signer.U.Plan
open Common Common.Hop Shared.Games.Lifted Shared.Gauss Moulin.Proof.Test
noncomputable section
namespace Moulin.Proof.Firm
namespace Told
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither Moulin.Proof.Chain.Dither.OnCore
open scoped ENNReal

def bit (good : Bool) (b : Bool) (σ : Pair × State) : Common.P Bool := pure (b && σ.2.named.isSome && decide (Guard good σ))
theorem told_eq (C m good) : told C m good = Game.on (fun _ : Bytes => unif Out) OnCore.start (OnCore.host C m) (bit good) := rfl
variable (g : Bytes → Out)
theorem bit_lost (b σ) (d : Dead σ) : fixed g (bit true b σ) true = 0 := by
  obtain ⟨n, e, bad⟩ := d
  rw [bit, decide_eq_false fun h : Guard true σ => bad ((h n e).2 rfl), Bool.and_false]
  exact PMF.pure_apply_of_ne _ _ (by decide)
theorem mean_bit (κ : Row → Pair → Mat → Kernel) (good b j) :
    mean (filled κ j) (fun σ => fixed g (bit good b σ) true) = fixed g (bit good b j) true := by
  obtain ⟨s, A, T, _ | n, t, set⟩ := j
  · exact mean_pure _ _
  · rw [mean_named, fillT, mean_map]
    exact (mean_congr _ fun _ _ => (rfl : _ = fixed g (bit good b (s, ⟨A, T, some n, t, set⟩)) true)).trans (mean_const _ _)
theorem told_le (T : Tools) (C : Caps) (m m' : Mode) (κ κ' : Row → Pair → Mat → Kernel) (W : Weight)
    (one : ∀ n k, 1 ≤ W n k) (top : W 0 0 ≠ ⊤)
    (step : ∀ g (cls : Class) rho A s u, Good cls A → Dither.Step (κ cls.row s A) (κ' cls.row s A) W
      (ans (code C m s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C m' s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)) (B : Mat → Prog Proof.Chain.Ask Proof.Chain.Ask.Reply Bool) :
    (told C m true).chance B ≤ (W 0 0).toReal * (told C m' true).chance B := by
  have a := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) OnCore.start (OnCore.host C m) (bit true) B
  have b := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) OnCore.start (OnCore.host C m') (bit true) B
  have := a.2.2 (play OnCore.start (OnCore.host C m) (bit true) B) (play OnCore.start (OnCore.host C m') (bit true) B)
    (pure false) (W 0 0) 0 top ENNReal.zero_ne_top fun g => by
    rw [a.1 g, b.1 g, ← Core.avg_mul]
    refine le_add_right (le_add_right (Core.avg_mono_on fun y hy => ?_))
    simp only [OnCore.start, fixed_bind', fixed_sample', fixed_pure', PMF.mem_support_bind_iff] at hy
    obtain ⟨A, -, s, -, hy⟩ := hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    have := val_fill (h := run C m g) (h' := run C m' g)
      (fin := fun o σ => fixed g (bit true o σ) true) (fin' := fun o σ => fixed g (bit true o σ) true)
      (filled κ) (filled κ') (fun j => W j.2.tries.blocks.length j.2.tries.mus.length) OnCore.Inv Dead (stay C m g) (bit_lost g)
      (fun o j _ => by rw [mean_bit, mean_bit]; exact le_mul_of_one_le_left' (one _ _)) ?_ (B A)
      (s, State.start A (image A s)) ⟨fun _ => rfl, List.nodup_nil, rfl⟩
    · rwa [State.start, mean_unnamed, mean_unnamed] at this
    rintro x F F' dead H ⟨s, A, T, n, t, set⟩ ⟨empty, k, (rfl : T = image A s)⟩
    cases x with
    | f y => rw [mean_f, mean_f]; exact H _ _ ⟨empty, k, rfl⟩
    | opens cls rho =>
      rcases n with _ | n
      · obtain rfl := empty rfl
        have := H (some (image A s)) (s, ⟨A, image A s, some (cls, rho), ⟨[], []⟩, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_empty, mean_unnamed, run_opens, mean_pure] using this
      · have := H none (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named, run_named, mean_pure] using this
    | use u =>
      rcases n with _ | n
      · have := H none (s, ⟨A, image A s, none, t, set⟩) ⟨empty, k, rfl⟩
        simpa only [mean_unnamed, run_unnamed, mean_pure] using this
      simp only [mean_named, run_use, mean_map]
      by_cases G : Good n.1 A
      · refine step g n.1 n.2 A s u G (fun o => F (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩))
          (fun o => F' (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩)) (fun v t set k => ?_) t set k
        have := H v (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named] using this
      · refine le_trans (mean_le _ fun _ _ => mean_le _ fun o _ => ?_) zero_le
        exact (dead (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩) ⟨n, rfl, G⟩).le
  rw [told_eq, told_eq, a.2.1, b.2.1]
  simpa [lazy_pure] using this
end Told
open Shared.Games Common Moulin.Proof.Chain Moulin.Proof.Chain.Dither Moulin.Proof.Firm.Told
theorem dithers (T : Tools) : Dithers := fun C B => by
  have := told_le T C .real .split Dither.unseen (fun _ _ _ => stripped) (ditherWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_dithered)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (split_step C) B
  rwa [ditherWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_dithered)] at this
open Common.Hop (leaves_bind) in
open Shared.Gauss.Core.Mix (leaves_any) in
theorem guards (T : Tools) : Guards := fun C B => by
  unfold told start
  refine on_last T _ (unif Mat) _ _ _ _ B (fun A => ∃ cls, ¬ Good cls A) (fun A (σ : Pair × State) => σ.2.A = A)
    (fun A => ?_) (fun A x σ i => ?_) (fun A o σ good i => ?_) matrices (by unfold eMatrix; positivity)
  · exact leaves_any _ fun s => rfl
  · exact leaves_bind (reply_keeps _ x σ.2) fun y e => e.trans i
  · have all (cls : Class) : Good cls σ.2.A := by
      by_contra e
      exact good ⟨cls, i ▸ e⟩
    have e : Guard false σ ↔ Guard true σ := by simp only [Guard, all, implies_true]
    rw [decide_eq_decide.2 e]
end Moulin.Proof.Firm
