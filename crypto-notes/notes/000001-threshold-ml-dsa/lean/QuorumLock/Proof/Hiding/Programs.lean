import QuorumLock.Proof.Hiding.Payloads
import QuorumLock.Proof.Hiding.Dealt
import Shared.QueryTrees.Prog
/-! # From deterministic adversaries to programs -/
open Finset
open scoped BigOperators ENNReal Classical
namespace QuorumLock
open Shared.QueryTrees
open Common (Prog Env lawWith)

variable {P : Params}

instance : Finite (Vote P) :=
  .of_injective (fun v : Vote P => (v.salt, v.row, v.check, v.ct)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
instance : Finite (Answer P) :=
  .of_injective (fun a : Answer P => (a.salt, a.out, a.mults, a.vote)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
noncomputable instance : Fintype (Answer P) := Fintype.ofFinite _

theorem runWith_pair {W σ I O α : Type} (step : W → σ → I → O × σ) (w : W) : ∀ (A : Alg I O α) (s : σ),
    runWith (fun (s : W × σ) x => ((step s.1 s.2 x).1, s.1, (step s.1 s.2 x).2)) A (w, s) = runWith (step w) A s
  | .ret _, _ => rfl
  | .ask _ k, _ => runWith_pair step w (k _) _

theorem law_drawThen {W σ I O : Type} (μ : PMF W) (s₀ : σ) (step : W → σ → I → O × σ) (A : Alg I O Prop) :
    (drawThen μ s₀ step).law A.toProg True = Ex μ fun w => ind (runWith (step w) A.decided s₀ = true) := by
  simp only [← Ex_ind_true, Env.law, drawThen, Ex_bind, Ex_map]
  refine Ex_congr _ fun w => ?_
  rw [Ex_lawWith_pure (fun (s : W × σ) x => ((step s.1 s.2 x).1, s.1, (step s.1 s.2 x).2)) ind A (w, s₀), runWith_pair,
    runWith_decided]

theorem Ex_world (f : World P → ℝ≥0∞) : Ex (World.draw P) f =
    Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
      Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Honest → P.Seed)) fun seed => f ⟨φ, H, T, seed⟩ := by
  simp only [World.draw, bind, pure, Ex_bind, Ex_pure]; rfl

theorem Ex_coins (f : Coins P → ℝ≥0∞) : Ex (Coins.draw P) f =
    Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
      Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Label → P.Salt × P.Payload)) fun e => f ⟨φ, H, T, e⟩ := by
  simp only [Coins.draw, bind, pure, Ex_bind, Ex_pure]; rfl

theorem law_real (A : Alg (Query P) (Answer P) Prop) : (real P).law A.toProg True = treeReal A.decided := by
  rw [real, law_drawThen, Ex_world]; rfl
theorem law_ideal (A : Alg (Query P) (Answer P) Prop) : (ideal P).law A.toProg True = treeIdeal A.decided := by
  rw [ideal, law_drawThen, Ex_coins]; rfl
theorem law_swapped (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (A : Alg (Query P) (Answer P) Prop) :
    (swapped P π).law A.toProg True = treeReal (swapTree π A.decided) := by
  rw [swapped, law_drawThen, Ex_world]; simp only [runWith_swap]; rfl

theorem spanBound_nonneg' (Fc K r N f g D : ℕ) : 0 ≤ spanBound Fc K r N f g D := by
  unfold spanBound boundOne boundTwo; split_ifs
  · exact le_rfl
  · exact le_min (by positivity) (by positivity)

theorem spanSum_nonneg (Fc K N f g Q : ℕ) : 0 ≤ spanSum Fc K N f g Q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (spanBound_nonneg' ..)

theorem loss_nonneg (Qh Qm : ℕ) : 0 ≤ loss P Qh Qm :=
  add_nonneg (by positivity) (spanSum_nonneg ..)

theorem ofReal_spanSum (Q : ℕ) : ENNReal.ofReal (spanSum (Fintype.card P.F) P.K P.N P.f P.g Q) = spanTerm P Q := by
  rw [spanSum, spanTerm, ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (spanBound_nonneg' ..)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; rfl

theorem ofReal_natCast_div (a n : ℕ) (hn : 0 < n) : ENNReal.ofReal ((a : ℝ) / n) = a * (n : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]

theorem ofReal_loss (Qh Qm : ℕ) : ENNReal.ofReal (loss P Qh Qm) =
    Qh * (Fintype.card P.F : ℝ≥0∞)⁻¹ + Qh * (Fintype.card P.Seed : ℝ≥0∞)⁻¹ + spanTerm P Qm := by
  rw [loss, ENNReal.ofReal_add (by positivity) (spanSum_nonneg ..), ENNReal.ofReal_add (by positivity) (by positivity),
    ofReal_natCast_div _ _ Fintype.card_pos, ofReal_natCast_div _ _ Fintype.card_pos, ofReal_spanSum]

theorem ofReal_one_count (Q : ℕ) (hQ : Q < Fintype.card P.F) :
    ENNReal.ofReal (Q / (Fintype.card P.F - Q) + Q / 2 ^ 255 + spanSum (Fintype.card P.F) P.K P.N P.f P.g Q) =
      Q * ((Fintype.card P.F - Q : ℕ) : ℝ≥0∞)⁻¹ + Q * (2 : ℝ≥0∞)⁻¹ ^ 255 + spanTerm P Q := by
  have e := ofReal_natCast_div Q (2 ^ 255) (by positivity)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ENNReal.inv_pow] at e
  rw [← Nat.cast_sub hQ.le, ENNReal.ofReal_add (by positivity) (spanSum_nonneg ..),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_natCast_div _ _ (Nat.sub_pos_of_lt hQ), e, ofReal_spanSum]

theorem isHash_iff (q : Query P) : q.isHash = true ↔ q.HashCall := by cases q <;> simp [Query.isHash, Query.HashCall]
theorem isMult_iff (q : Query P) : q.isMult = true ↔ q.MultCall := by cases q <;> simp [Query.isMult, Query.MultCall]

theorem tree_loss (hP : P.Valid) (B : Alg (Query P) (Answer P) Bool) {Qh Qm : ℕ}
    (h1 : B.Bound (fun q => q.isHash = true) Qh) (h2 : B.Bound (fun q => q.isMult = true) Qm) :
    treeReal B ≤ treeIdeal B + ENNReal.ofReal (loss P Qh Qm) ∧ treeIdeal B ≤ treeReal B + ENNReal.ofReal (loss P Qh Qm) := by
  simpa only [ofReal_loss, add_assoc] using tree_hiding P B Qh Qm hP.1 hP.2.1 hP.2.2
    (h1.of_imp fun q => (isHash_iff q).2) (h2.of_imp fun q => (isMult_iff q).2)

theorem hiding_core : Hiding := fun P A Qh Qm hP h1 h2 =>
  abs_Pr_sub_le _ _ A _ (loss_nonneg ..) fun B hB => by
    rw [law_real, law_ideal]
    exact tree_loss hP _ (bound_decided (bound_of_calls _ A _ h1 B hB)) (bound_decided (bound_of_calls _ A _ h2 B hB))

theorem hiding_one_count_core : HidingOneCount := fun P A Q hP hS hQ h =>
  abs_Pr_sub_le _ _ A _ (add_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast hQ.le)))
    (by positivity)) (spanSum_nonneg ..)) fun B hB => by
    rw [law_real, law_ideal, ofReal_one_count Q hQ]
    simpa only [add_assoc] using tree_hiding_one_count P _ Q hP.1 hP.2.1 hP.2.2 hS
      ((bound_decided (bound_of_calls _ A _ h B hB)).of_imp fun q => by simp [isHash_iff, isMult_iff])

theorem payloads_hidden_core : PayloadsHiddenByCount := fun P A π Qh Qm hP h1 h2 hl =>
  abs_Pr_sub_le _ _ A _ (mul_nonneg zero_le_two (loss_nonneg ..)) fun B hB => by
    have b1 := bound_decided (bound_of_calls _ A _ h1 B hB)
    have b2 := bound_decided (bound_of_calls _ A _ h2 B hB)
    have e := treeIdeal_swap B.decided π (by have := hP.1; have := hP.2.1; unfold Params.D; omega)
      fun s g => (hl s g).imp_right fun h => bound_decided (bound_of_calls _ A _ h B hB)
    have x := tree_loss hP _ b1 b2
    have y := tree_loss hP _ (swapTree_bound π _ (fun q => by cases q <;> rfl) _ _ b1)
      (swapTree_bound π _ (fun q => by cases q <;> rfl) _ _ b2)
    rw [e] at y
    rw [law_real, law_swapped, two_mul, ENNReal.ofReal_add (loss_nonneg ..) (loss_nonneg ..), ← add_assoc, ← add_assoc]
    exact ⟨x.1.trans (add_le_add y.2 le_rfl), y.1.trans (add_le_add x.2 le_rfl)⟩

theorem runWith_undeal (c : Coins P) : ∀ (B : Alg (DealtQuery P) (Answer P) Bool) (st : Payloads P × SimState P),
    runWith (idealDealtStep c) B st = runWith (idealStep c) (undeal B) st
  | .ret _, _ => rfl
  | .ask (.inr _) k, _ => runWith_undeal c (k _) _
  | .ask (.inl q) k, _ => by cases q <;> exact runWith_undeal c (k _) _

theorem law_idealDealt (A : Alg (DealtQuery P) (Answer P) Prop) :
    (idealDealt P).law A.toProg True = treeIdeal (undeal A.decided) := by
  rw [idealDealt, law_drawThen, Ex_coins]; simp only [runWith_undeal]; rfl

theorem Ex_realDealt (H : P.Slot × P.Msg → Fin P.K → P.F) (T : P.Input → P.Salt × P.Payload) (seed : P.Honest → P.Seed) :
    ∀ (A : Alg (DealtQuery P) (Answer P) Prop) (st : State P),
      Ex (lawWith (realDealt P).answer A.toProg (⟨0, H, T, seed⟩, st)) (fun r => ind r.1) = dealtRun H T seed A.decided st
  | .ret a, st => by simp [Alg.toProg, lawWith, Alg.decided, Alg.bind, dealtRun]
  | .ask (.inr (s, Ψ)) k, st => by
    simp only [Alg.toProg, lawWith, Alg.decided, Alg.bind, dealtRun, Ex_bind, realDealt]
    split_ifs
    · rw [Ex_map]; exact Ex_congr _ fun Φ => Ex_realDealt H T seed (k _) _
    · rw [Ex_pure]; exact Ex_realDealt H T seed (k _) _
  | .ask (.inl q) k, st => by
    cases q <;>
    · simp only [Alg.toProg, lawWith, Alg.decided, Alg.bind, dealtRun, Ex_bind, realDealt, Ex_pure]
      exact Ex_realDealt H T seed (k _) _

theorem law_realDealt (A : Alg (DealtQuery P) (Answer P) Prop) :
    (realDealt P).law A.toProg True = treeDealt A.decided := by
  simp only [← Ex_ind_true, Env.law, Ex_bind, Ex_map]
  have : (realDealt P).start = (unif _).bind fun H => (unif _).bind fun T => (unif _).bind fun seed =>
      PMF.pure ((⟨0, H, T, seed⟩ : World P), ({} : State P)) := rfl
  rw [this]
  refine (Ex_bind (β := World P × State P) _ _ _).trans (Ex_congr _ fun H => ?_)
  refine (Ex_bind (β := World P × State P) _ _ _).trans (Ex_congr _ fun T => ?_)
  refine (Ex_bind (β := World P × State P) _ _ _).trans (Ex_congr _ fun seed => ?_)
  exact (Ex_pure (α := World P × State P) _ _).trans (Ex_realDealt H T seed A {})

theorem hiding_dealt_core : HidingDealt := fun P A Qh Qm hP h1 h2 =>
  abs_Pr_sub_le _ _ A _ (loss_nonneg ..) fun B hB => by
    rw [law_realDealt, law_idealDealt, treeDealt_eq hP.1 hP.2.1]
    refine tree_loss hP _ (undeal_bound _ (fun _ _ => by simp [Query.isHash]) _ _ ?_)
      (undeal_bound _ (fun _ _ => by simp [Query.isMult]) _ _ ?_)
    · exact (bound_decided (bound_of_calls _ A _ h1 B hB)).of_imp fun q => by cases q <;> simp
    · exact (bound_decided (bound_of_calls _ A _ h2 B hB)).of_imp fun q => by cases q <;> simp

theorem loss_at_field_core : LossAtField := fun P Q hP hF hK hS hN hQ => by
  have h := span_sum Q P.N P.f P.g hQ hP.1 hP.2.1 hN
  have hQ' : (Q : ℝ) ≤ 2 ^ 192 := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  rw [loss, hF, hK, hS]
  have h3 : spanSum (Common.q ^ 9) 5 P.N P.f P.g Q ≤ Q * (2 : ℝ)⁻¹ ^ 256 := by
    refine le_trans h ?_
    have : (Q : ℝ) / 2 ^ 192 ≤ 1 := (div_le_one (by positivity)).2 hQ'
    calc (2 : ℝ)⁻¹ ^ 112 * ((Q : ℝ) / 2 ^ 192) ^ 2 ≤ (2 : ℝ)⁻¹ ^ 112 * ((Q : ℝ) / 2 ^ 192) := by
          rw [sq]; gcongr; exact mul_le_of_le_one_left (by positivity) this
      _ = (Q : ℝ) * ((2 : ℝ)⁻¹ ^ 112 / 2 ^ 192) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) h0
  have h4 : ((Common.q ^ 9 : ℕ) : ℝ)⁻¹ + ((2 ^ 256 : ℕ) : ℝ)⁻¹ + (2 : ℝ)⁻¹ ^ 256 ≤ (2 ^ 206)⁻¹ := by norm_num
  calc _ ≤ Q * (((Common.q ^ 9 : ℕ) : ℝ)⁻¹ + ((2 ^ 256 : ℕ) : ℝ)⁻¹ + (2 : ℝ)⁻¹ ^ 256) := by
        rw [mul_add, mul_add, ← div_eq_mul_inv, ← div_eq_mul_inv]; linarith
    _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h4 h0

end QuorumLock
