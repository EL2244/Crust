import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Ml87.Glaze.Common.KeyOnly.Proof.Swap
import Ml87.Glaze.Common.Ladder.Proof.ForgerySpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Glaze.Common.Regularity.Proof.Plan
import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Glaze.Common.Regularity.Proof.MeanIdeal
import Ml87.Glaze.Common.Regularity.Proof.CellsBall
import Ml87.Glaze.Common.Tools.Verify
import Ml87.Glaze.Common.KeyOnly.Proof.Stages
import Ml87.Glaze.Common.KeyOnly.Proof.UnguardedSpec
import Ml87.Glaze.Common.KeyOnly.Proof.Top
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Common.Hops.Proof.PassMeets
import Ml87.Glaze.Common.Ladder.Proof.Each
import Ml87.Glaze.Common.LowBits.Proof.Prog
import Ml87.Glaze.Common.Tools.Encoding
import Ml87.Glaze.Common.Regularity.Proof.CellsRound
import Ml87.Glaze.Common.KeyOnly.Proof.Unguarded
import Ml87.Glaze.Common.Ladder.Proof.Forgery
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Common.KeyOnly.Proof.Halves
import Ml87.Glaze.Common.Ladder.Proof.Law
import Ml87.Glaze.Common.KeyOnly.Proof.Wrap
import Ml87.Glaze.Common.KeyOnly.Proof.Varying
import Ml87.Glaze.Common.KeyOnly.Proof.HalvesSpec
import Ml87.Glaze.Common.Tools.Law
-- A copy of `JointTest.Proof.FailsState`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # An event on the last state of a signer -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {F : Signer} {C : Caps} {good : Key → Prop} {α : Type}

theorem calls_map {Q β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (f : α → β) (h : Law.Calls o p n) :
    Law.Calls o (f <$> p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A bound under each fixed function holds under the random oracle. -/
theorem law_le {p p' : P Prop} {b : ℝ≥0∞} (h : ∀ g, fixed (V := fun _ => Out) g p True ≤ fixed (V := fun _ => Out) g p' True + b) :
    law p (fun _ => none) True ≤ law p' (fun _ => none) True + b := by
  have := Whole.lift (fun _ : Bytes => unif Out) p p' (pure False) (pure False) 1 b fun g => by
    simpa only [fixed_false, add_zero, one_mul] using h g
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero] at this
  simpa only [← Ladder.law_eq_lazy] using this
theorem law_le_const {p : P Prop} {b : ℝ≥0∞} (h : ∀ g, fixed (V := fun _ => Out) g p True ≤ b) : law p (fun _ => none) True ≤ b := by
  have := law_le (p := p) (p' := pure False) (b := b) fun g => by rw [fixed_false, zero_add]; exact h g
  rwa [show law (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), zero_add] at this
variable (E : F.State → Prop) (k : Key)
theorem near_state (A : Forger F) {w N : ℕ} {v : Gains} (hε : 0 ≤ C.ε) (step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) N) (bounds : v.Bounds Sum.isLeft fun _ : Unit => A) :
    Near (Pr (A.serve (host F C k) (F.start, []) >>= fun r => pure (E r.2.1)))
      (Pr (A.serve (writing F C k) (F.start, [], fun _ => none) >>= fun r => pure (E r.2.1)))
      (v.freshX 1 (((C.m + 2) * w + 7) * (N + 2)) C.Q C.ε) (v.freshE 1 (((C.m + 2) * w + 7) * (N + 2)) C.Q C.ε) := by
  let last : Last F := fun _ s => pure (decide (E s.2.1))
  have st := steps_relaying C step last fun _ _ => trivial
  refine near_bare C A (first := pure ((), k, F.start, [])) (host := relaying F C) (last := last)
    (p := fun b => if b then A.serve (writing F C k) (F.start, [], fun _ => none) >>= fun r => pure (E r.2.1)
      else A.serve (host F C k) (F.start, []) >>= fun r => pure (E r.2.1)) false (fun b g => ?_) ⟨k, F.start, []⟩
    (profile_relaying C last) ⟨fun _ => trivial, st.host, st.last⟩ hε sends bounds
  cases b <;> simp only [chanceAt, pure_bind, Ladder.lawWith_bind, run_false, run_true, mean_bind, KeyOnly.mean_map', last,
    Ladder.lawWith_pure, mean_pure, decide_eq_true_iff, Bool.false_eq_true, if_false, if_true, fixed_bind, bind_true, fixed_pure, pure_true]
/-- **An event on the last state.** -/
theorem state_le (fresh : Fresh F C good) (hk : good k) {w q m : ℕ} (hε : 0 ≤ C.ε)
    (step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w) (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α)
    (hq : Law.Calls Sum.isLeft A q) (hm : Law.Calls Sum.isRight A m) {b : ℝ≥0∞}
    (bound : ∀ ball (β : Type) (D : Prog F.Call (Shown F) β),
      mean (lawWith (detached F C ball k) D (F.start, 0)) (fun r => ind (E r.2.1)) ≤ b) :
    law (A.serve (hostAll F C k) (F.start, []) >>= fun r => pure (E r.2.1)) (fun _ => none) True ≤
      b + .ofReal ((q + ((C.m + 2) * w + 7) * (m + 2)) * C.Q * C.ε) := by
  let A' : Forger F := (fun _ => ([], ⟨[], 0, fun _ => false⟩)) <$> A
  have near := near_state (C := C) E k A' (N := m) hε step
    (fun _ => calls_map _ (by convert hm using 1; funext x; cases x <;> rfl))
    (Hop.Pass.meetsCounted _ q fun _ => calls_map _ hq)
  have e {σ : Type} (h : (x : Bytes ⊕ F.Call) → F.State × σ → P (Two (fun _ => Out) F.Reply x × F.State × σ)) (s) :
      (A'.serve h s >>= fun r => pure (E r.2.1)) = A.serve h s >>= fun r => pure (E r.2.1) := by
    rw [serve_map, bind_map_left]
  rw [e, e] at near
  have one : law (A.serve (hostAll F C k) (F.start, []) >>= fun r => pure (E r.2.1)) (fun _ => none) True ≤
      law (A.serve (host F C k) (F.start, []) >>= fun r => pure (E r.2.1)) (fun _ => none) True + 0 :=
    law_le fun g => by rw [add_zero, fixed_bind, fixed_bind, run_same g fresh hk]
  have two : law (A.serve (writing F C k) (F.start, [], fun _ => none) >>= fun r => pure (E r.2.1)) (fun _ => none) True ≤ b :=
    law_le_const fun g => by
      simp only [fixed_bind, fixed_writing, bind_true, KeyOnly.mean_map', fixed_pure, pure_true]
      exact bound _ _ _
  have pos : 0 ≤ (q + ((C.m + 2) * w + 7) * (m + 2) : ℝ) * C.Q * C.ε := by positivity
  simp only [Near, Gains.counted, add_zero, Nat.cast_one, one_mul] at near
  have le := (Real.sqrt_le_sqrt_iff (add_nonneg ENNReal.toReal_nonneg (by positivity))).1 near
  push_cast at le
  refine (one.trans (add_zero _).le).trans ((ENNReal.ofReal_toReal (law_top _)).ge.trans ((ENNReal.ofReal_le_ofReal le).trans ?_))
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg pos, ENNReal.ofReal_toReal (law_top _)]
  gcongr
end JointTest.Proof
