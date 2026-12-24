import Quantum.Lift.Statement.Played
import Quantum.Lift.Proof.Lattices
import Quantum.Lift.Proof.Prf
import Quantum.Hybrid.Proof.Rule
/-! # The shared games by Born's rule, and the stock signer at bounded depth -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Common.Threshold MeasureTheory
open scoped ENNReal
variable {I Q G α : Type} {R : Q → Type} {RG : G → Type}

theorem playedBy {game : (I → Prog Q R α) → Prog G RG Prop} {o : Q → Bool} {c : Code I R α Unit RG Prop}
    (e : ∀ p, game p = c.run p ()) (pw : Law.Pointwise o (fun _ => true) 1 c.host) : PlayedBy game o c := by
  refine ⟨e, pw, fun A j q d h u => ?_⟩
  have m : (A.inside c).Meets (fun _ => false) (Law.Plain (fun _ => true) · j) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => (plain_served pw v s).mono (mul_one j).le) _⟩
  refine ⟨m, fun E M => ?_⟩
  have s : Alike (c.run A.shadow ()) ((A.inside c).shadow ()) := by
    refine (congrArg (Alike _) (shadow_after (c.first ()) _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve c.last (u.2 y.1) (fun f v => stays_plain pw v) _ _
  have b := born Unit G Prop RG E _ M (A.inside c) _ j q d 0 () (fun a => if a then 1 else 0) m
  rw [tsum_eq_single True fun a ha => by rw [if_neg fun t => ha (eq_true t), mul_zero], if_pos trivial, mul_one] at b
  rw [e, law_same ⟨M⟩ (same_alike s)]
  exact b
theorem thresholdPlayed : ThresholdPlayed := fun τ O α RO S M C win => playedBy (fun p => by
    simp only [Model.game, Model.play, thresholdCode, Code.run, bind_map_left]
    exact Law.bind_assoc _ _ _) fun x s hx => by
  cases x with
  | oracle y => exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => simp [Move.isOracle] at hx
theorem forgery_pw (Γ : SigScheme Q R) (fresh) : Law.Pointwise Sum.isLeft (fun _ => true) 1 (forgeryCode Γ fresh).host := fun x s hx => by
  cases x with
  | inl y => exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | inr _ => simp at hx
theorem forgery_run (Γ : SigScheme Q R) (fresh) (B) : (forgeryCode Γ fresh).run B () = Γ.keygen >>= fun k =>
    (B k.1).serve (Γ.oracle k.2) [] >>= fun r => (· ∧ fresh r.1 r.2) <$> Γ.verify k.1 r.1.1 r.1.2 := by
  simp only [forgeryCode, Code.run, bind_map_left]
  refine bind_congr fun k => ?_
  rw [Prf.serve_key (fun k : Γ.PK × Γ.SK => Γ.oracle k.2) (B k.1) k [], bind_map_left]
theorem forgeryPlayed : ForgeryPlayed := fun Q R Γ =>
  ⟨playedBy (fun _ => rfl) (forgery_pw Γ _), playedBy (fun _ => rfl) (forgery_pw Γ _), fun E B => by
    rw [forgery_run, forgery_run]
    exact ⟨by simp only [SigScheme.euf, map_eq_pure_bind], by simp only [SigScheme.suf, map_eq_pure_bind]⟩⟩
theorem classicalPlays : ClassicalPlays := fun _ _ _ _ _ p _ _ hp =>
  ⟨⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun z => after (p z) .ret⟩,
    ⟨by simp [mass], fun z => caps_after.2 (Law.calls_iff.1 (hp z))⟩,
    fun _ => ⟨by simp [mass], fun z => caps_after.2 (Law.calls_iff.1 (hp z))⟩, funext fun z => (shadow_after _ _ _).trans (Common.bind_ret _)⟩
theorem loggedFails : LoggedFails := fun h => by
  obtain ⟨f, -, e⟩ := h.2.1 () (0 : ℕ) rfl
  cases f with
  | ret _ => cases e
  | draw _ _ => cases e
  | ask x k =>
    have := congrFun (eq_of_heq (Prog.ask.inj e).2) true
    cases hk : k true <;> rw [hk] at this <;> cases this

theorem collide_le (q d h n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ (sharp q d h).collide 1 n γ ∧
    (sharp q d h).collide 1 n γ ≤ 4 * (2 * √(2 * d * q) + √(n + h)) ^ 2 * (q + (n + h)) * γ := by
  refine ⟨by simp only [sharp, Hybrid.factor, collisionBound]; positivity, (min_le_right _ _).trans ?_⟩
  have s := (Hybrid.shape q d (n + h) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2
  rw [Nat.cast_add] at s
  rw [Nat.cast_one, show max (2 * (1 : ℝ) - 1) 0 = 1 by norm_num, one_mul, one_mul, one_mul]
  exact mul_le_mul_of_nonneg_right s hγ
set_option exponentiation.threshold 1000 in
theorem collide_depth : (sharp (2 ^ 128) (2 ^ 64) (2 ^ 128)).collide 1 ((2 * 1000 + 3) * 2 ^ 64 + 7) (1 / 2 ^ 512) ≤ 3 / 2 ^ 187 := by
  refine (collide_le _ _ _ _ (by positivity)).2.trans ?_
  generalize hs : √(2 * _ * _) = s
  generalize ht : √(_ + _) = t
  have s1 : s ≤ 1415 / 1000 * 2 ^ 96 := hs ▸ Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have t1 : t ≤ 2 ^ 65 := ht ▸ Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have t0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have u : (2 * s + t) ^ 2 ≤ (2 * (1415 / 1000 * 2 ^ 96) + 2 ^ 65) ^ 2 := by gcongr
  generalize (2 * s + t) ^ 2 = y at u
  norm_num at u ⊢
  linarith
set_option exponentiation.threshold 1000 in
theorem grow_depth {x e x' e' p c : ℝ} (hp : 0 ≤ p) (c0 : 0 ≤ c) (c1 : c ≤ 3 / 2 ^ 187) (e0 : 0 ≤ e) (e1 : 0 ≤ e') (hx : x ^ 2 ≤ 1 / 2 ^ 400)
    (he : e ≤ 1 / 2 ^ 400) (hx' : x' ^ 2 ≤ 1 / 2 ^ 400) (he' : e' ≤ 1 / 2 ^ 400) :
    grow x e (grow x' e' (p + c + 1 / 2 ^ 512)) + 1 / 2 ^ 395 ≤ (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 185 := by
  have a := grow_le (x := x') (e := e') (p := p + c + 1 / 2 ^ 512) (d := 1 / 2 ^ 102) (by positivity) (by positivity)
  have b := grow_le (x := x) (e := e) (p := grow x' e' (p + c + 1 / 2 ^ 512)) (d := 1 / 2 ^ 102) (by positivity)
    (add_nonneg (sq_nonneg _) e0)
  generalize grow x' e' (p + c + 1 / 2 ^ 512) = y at a b
  generalize x ^ 2 = u at *
  generalize x' ^ 2 = u' at *
  norm_num at a b c1 hx he hx' he' ⊢
  linarith
set_option exponentiation.threshold 1000 in
theorem depth_size (p : ℝ) (hp : 0 ≤ p) :
    stockBound (sharp (2 ^ 128) (2 ^ 64) (2 ^ 128)) 1000 (2 ^ 64) p + 1 / 2 ^ 395 ≤ (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 185 := by
  have h : (1 : ℝ) / 2 ^ 6142 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  unfold stockBound
  generalize (1 : ℝ) / 2 ^ 6142 = ε at h h0
  refine grow_depth hp (collide_le _ _ _ _ (by positivity)).1 collide_depth ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [sharp, Gains.quantum] <;> push_cast
  · positivity
  · positivity
  · rw [Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
  · norm_num at h ⊢; linarith
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
  · norm_num at h ⊢; linarith
theorem stockAtDepth : StockAtDepth := fun Z V _ ν A enc u s => by
  intro F W p
  have hp : 0 ≤ p := le_trans ENNReal.toReal_nonneg ((keyOnlyForgery W true Stock.key 55 F).1 (worlds.2.1 Z V ν).1)
  obtain ⟨-, a, b⟩ := stockQuantum Z V ν 1000 _ _ _ _ A enc u s
  exact ⟨a.trans (depth_size p hp), b.trans (depth_size _ (add_nonneg hp ENNReal.toReal_nonneg))⟩
end Quantum.Lifting
