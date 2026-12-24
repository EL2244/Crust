import Faest.QProof.GuessInf
import Faest.QProof.RunK
/-! The hybrid over signatures, charged to the weight of the queries. -/
namespace Faest
open Prog
namespace GS
variable {m d : Nat} {LT : List Query} {γ : Query → Rat} {α β σ : Type} {S : Sig}

/-- Expected weight of the queries of a classical program. -/
noncomputable def mP (γ : Query → Rat) (H : Fn m) : Prog (RO m) α → Rat
  | .pure _ => 0
  | .unif _ k => avg fun i => mP γ H (k i)
  | .query q k => γ q + mP γ H (k (H q))

noncomputable def Mass (γ : Query → Rat) (H : Fn m) : QProg (RO m) m d α → QState d → Rat
  | .pure _, _ => 0
  | .unif _ k, ψ => avg fun i => Mass γ H (k i) ψ
  | .query q k, ψ => γ q * qnorm ψ + Mass γ H (k (H q)) ψ
  | .gate U _ k, ψ => Mass γ H k (applyGate U ψ)
  | .measure b k, ψ => Mass γ H (k true) (cut b true ψ) + Mass γ H (k false) (cut b false ψ)
  | .qquery x put _ k, ψ => qm γ x ψ + Mass γ H k fun w => ψ (put (H (x w)) w)

theorem mP_bind (H : Fn m) (p : Prog (RO m) α) (f : α → Prog (RO m) β) :
    mP γ H (p.bind f) = mP γ H p + p.ev H fun a => mP γ H (f a) := by
  induction p with
  | pure a => simp [mP, Prog.bind, Prog.ev]
  | unif n k ih => simp only [mP, Prog.bind, ih, avg_add, ev_unif]
  | query q k ih => simp only [mP, Prog.bind, ih, Prog.ev, Rat.add_assoc]

theorem Mass_ofProg (H : Fn m) (p : Prog (RO m) α) (g : α → QProg (RO m) m d β) (ψ) :
    Mass γ H ((QProg.ofProg p).bind g) ψ = mP γ H p * qnorm ψ + p.ev H fun a => Mass γ H (g a) ψ := by
  induction p with
  | pure a => simp [mP, QProg.ofProg, Prog.ev]
  | unif n k ih => simp only [mP, Mass, QProg.bind, QProg.ofProg, ih, avg_add, ev_unif, avg_mul_right]
  | query q k ih => simp only [mP, Mass, QProg.bind, QProg.ofProg, ih, Prog.ev]; grind

theorem Mass_zero (H : Fn m) (p : QProg (RO m) m d α) : Mass γ H p (fun _ => 0) = 0 := by
  have c : ∀ b v, cut b v (fun _ : Fin d => (0 : Rat)) = fun _ => 0 := fun b v => funext fun w => by
    unfold cut; split <;> rfl
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Mass, ih, avg_zero]
  | query q k ih => simp [Mass, ih, qnorm_zero]
  | gate U h k ih =>
    have : applyGate U (fun _ => 0) = fun _ => 0 := funext fun i => by simp [applyGate_eq, lsum_zero]
    simp only [Mass, this, ih]
  | measure b k ih => simp [Mass, c, ih]
  | qquery x put h k ih => simp [Mass, ih, qm, lsum_zero]

theorem mP_nn (h0 : ∀ y, 0 ≤ γ y) (H : Fn m) (p : Prog (RO m) α) : 0 ≤ mP γ H p := by
  induction p with
  | pure a => exact Rat.le_refl
  | unif n k ih => exact avg_nonneg ih
  | query q k ih => exact Rat.add_nonneg (h0 q) (ih _)
theorem qm_nn (h0 : ∀ y, 0 ≤ γ y) (x : Fin d → Query) (ψ) : 0 ≤ qm γ x ψ :=
  lsum_nonneg fun _ _ => Rat.mul_nonneg (h0 _) (sq_pos _)
theorem Mass_nn (h0 : ∀ y, 0 ≤ γ y) (H : Fn m) (p : QProg (RO m) m d α) (ψ) : 0 ≤ Mass γ H p ψ := by
  induction p generalizing ψ with
  | pure a => exact Rat.le_refl
  | unif n k ih => exact avg_nonneg fun i => ih i ψ
  | query q k ih => exact Rat.add_nonneg (Rat.mul_nonneg (h0 q) (qnorm_nonneg _)) (ih _ _)
  | gate U h k ih => exact ih _
  | measure b k ih => exact Rat.add_nonneg (ih _ _) (ih _ _)
  | qquery x put h k ih => exact Rat.add_nonneg (qm_nn h0 _ _) (ih _)

theorem split0 {β : Type} [Enum β] {K : β → QState d → Rat} (h : ∀ y, K y (fun _ => 0) = 0) (z : β) (ψ : QState d) :
    K z ψ = lsum Enum.elems fun y => K y fun w => ind (z = y) * ψ w := by
  rw [← lsum_pick' z fun y => K y ψ]
  refine lsum_congr fun y _ => ?_
  by_cases e : z = y
  · simp [ind_true e]
  · simp [ind_false e, h y]

variable (hn : LT.Nodup) (h0 : ∀ y, 0 ≤ γ y)
include hn h0

theorem tri_evG {B : Fn m} {c : Rat} (hc : 0 ≤ c) {F G M : α → Fn m → QState d → Rat}
    (hF : ∀ a H, F a H (fun _ => 0) = 0) (hG : ∀ a H, G a H (fun _ => 0) = 0)
    (hM : ∀ a H, M a H (fun _ => 0) = 0) (nM : ∀ a H ψ, 0 ≤ M a H ψ)
    (h : ∀ a φ, Tri (E0 LT fun H => F a H (φ H)) (E0 LT fun H => G a H (φ H)) c
      (WI LT γ φ + E0 LT fun H => M a H (φ H)))
    (p : Prog (RO m) α) : ∀ φ : PState m d,
    Tri (E0 LT fun H => p.ev (mix LT B H) fun a => F a H (φ H))
      (E0 LT fun H => p.ev (mix LT B H) fun a => G a H (φ H)) c
      (WI LT γ φ + E0 LT fun H => mP γ (mix LT B H) p * qnorm (φ H) +
        p.ev (mix LT B H) fun a => M a H (φ H)) := by
  induction p with
  | pure a => intro φ; simpa only [mP, Prog.ev, Rat.zero_mul, Rat.zero_add] using h a φ
  | unif j k ih =>
    intro φ
    have := Tri.avg fun i => ih i φ
    simp only [ev_unif, E0, mP, ← avg_mul_right, ← avg_add, Es_avg] at *
    rwa [avg_add, avg_const] at this
  | query x k ih =>
    intro φ
    have := Tri.lsum (l := Enum.elems) fun y _ => ih y (onto (fun H => mix LT B H x) y φ)
    rw [lsum_add] at this
    simp only [E0, ← Es_lsum] at this
    have e : ∀ (F : α → Fn m → QState d → Rat), (∀ a H, F a H (fun _ => 0) = 0) → ∀ H,
        (Prog.query x k : Prog (RO m) α).ev (mix LT B H) (fun a => F a H (φ H)) =
        lsum Enum.elems fun y => (k y).ev (mix LT B H) fun a => F a H (onto (fun H => mix LT B H x) y φ H) :=
      fun F hF H => split0 (K := fun y ψ => (k y).ev (mix LT B H) fun a => F a H ψ)
        (fun _ => by simp only [hF, ev_const]) _ _
    have e' : ∀ H, mP γ (mix LT B H) (k (mix LT B H x)) * qnorm (φ H) +
        (k (mix LT B H x)).ev (mix LT B H) (fun a => M a H (φ H)) =
        lsum Enum.elems fun y => mP γ (mix LT B H) (k y) * qnorm (onto (fun H => mix LT B H x) y φ H) +
          (k y).ev (mix LT B H) fun a => M a H (onto (fun H => mix LT B H x) y φ H) :=
      fun H => split0 (K := fun y ψ => mP γ (mix LT B H) (k y) * qnorm ψ + (k y).ev (mix LT B H) fun a => M a H ψ)
        (fun _ => by simp [hM, qnorm_zero]) _ _
    simp only [← e'] at this
    simp only [E0, e F hF, e G hG]
    refine this.mono Rat.le_refl Rat.le_refl ⟨hc, Rat.le_refl⟩ ⟨Rat.add_nonneg (lsum_nonneg fun _ _ => WI_nn h0)
      (Es_nonneg fun H => Rat.add_nonneg (Rat.mul_nonneg (mP_nn h0 _ _) (qnorm_nonneg _))
        (ev_nonneg _ _ fun _ => nM _ _ _)), ?_⟩
    have w := WI_onto (φ := φ) hn h0 B x
    unfold NN E0 at w
    rw [← Es_mul_left] at w
    have : Es LT (fun H => mP γ (mix LT B H) (Prog.query x k : Prog (RO m) α) * qnorm (φ H) +
        (Prog.query x k : Prog (RO m) α).ev (mix LT B H) fun a => M a H (φ H)) (fun _ => 0) =
        Es LT (fun H => γ x * qnorm (φ H)) (fun _ => 0) + Es LT (fun H => mP γ (mix LT B H) (k (mix LT B H x)) * qnorm (φ H) +
          (k (mix LT B H x)).ev (mix LT B H) (fun a => M a H (φ H))) (fun _ => 0) := by
      rw [← Es_add]; exact Es_congr fun H => by simp only [mP, Prog.ev]; grind
    rw [this]; grind

theorem hybridG (B : Fn m) (hS : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)) (h1 : WH S m σ)
    (isS : S.Q → Bool) {c : Rat} (hc : 0 ≤ c)
    (same : ∀ q s H F, isS q = false → (h1 q s).ev H F = (hS q s).ev H fun r => F (r.1, r.2, []))
    (step : ∀ q s (φ : PState m d) (K : S.R q → σ → Fn m → QState d → Rat), isS q = true → (∀ r s H, QF (K r s H)) →
      Tri (E0 LT fun H => (hS q s).ev (mix LT B H) fun r => K r.1 r.2 (mix LT B H) (φ H))
        (E0 LT fun H => (h1 q s).ev (mix LT B H) fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H))
        c (WI LT γ φ))
    (K : α → σ → Fn m → QState d → Rat) (hK : ∀ a s H, QF (K a s H))
    (A : QProg S m d α) (j : Nat) (s : σ) (φ : PState m d) (hj : A.AtMost isS (fun _ => false) j) :
    Tri (E0 LT fun H => (A.simulate hS (fun _ _ => none) s).runK (mix LT B H) (φ H)
        fun r χ => K r.1 r.2 (mix LT B H) χ)
      (E0 LT fun H => runA h1 A s (mix LT B H) (φ H) K) (j * c)
      (WI LT γ φ + E0 LT fun H => Mass γ (mix LT B H) (A.simulate hS (fun _ _ => none) s) (φ H)) := by
  have jc : ∀ j : Nat, 0 ≤ (j : Rat) * c := fun j => Rat.mul_nonneg Rat.natCast_nonneg hc
  have pn : ∀ (φ : PState m d) (p : QProg (RO m) m d (α × σ)),
      0 ≤ WI LT γ φ + E0 LT fun H => Mass γ (mix LT B H) p (φ H) := fun φ p =>
    Rat.add_nonneg (WI_nn h0) (Es_nonneg fun _ => Mass_nn h0 _ _ _)
  induction A generalizing j s φ with
  | pure a => exact Tri.refl (Es_nonneg fun _ => (hK _ _ _).nonneg _) (pn _ _)
  | unif i k ih =>
    have := Tri.avg fun i => ih i j s φ (hj i)
    simp only [runA, E0, QProg.simulate, QProg.runK, Mass, Es_avg] at *
    rwa [avg_add, avg_const] at this
  | gate U hU k ih =>
    exact (ih j s _ hj).mono Rat.le_refl Rat.le_refl ⟨jc j, Rat.le_refl⟩
      ⟨pn _ _, Rat.add_le_add_right.2 (WI_gate h0 U hU)⟩
  | measure b k ih =>
    have := (ih true j s (fun H => cut b true (φ H)) (hj true)).add (ih false j s (fun H => cut b false (φ H)) (hj false))
    have w := WI_cut (LT := LT) (γ := γ) (φ := φ) b
    simp only [runA, E0, QProg.simulate, QProg.runK, Mass, Es_add] at *
    rw [← w]
    exact this.scale (by rw [show ∀ a b e f : Rat, a + b + (e + f) = a + e + (b + f) from fun _ _ _ _ => by grind]; exact Rat.le_refl)
  | qquery x put hk k ih =>
    have hj' : k.AtMost isS (fun _ => false) j := by simpa [QProg.AtMost] using hj
    refine (ih j s (fun H w => φ H (put (mix LT B H (x w)) w)) hj').mono Rat.le_refl Rat.le_refl
      ⟨jc j, Rat.le_refl⟩ ⟨pn _ _, ?_⟩
    have w := WI_put (φ := φ) hn h0 B hk
    simp only [E0, QProg.simulate, Mass, Es_add, Option.getD_none] at *
    grind
  | query q k ih =>
    have key : ∀ j', (∀ r, (k r).AtMost isS (fun _ => false) j') →
        Tri (E0 LT fun H => ((QProg.query q k).simulate hS (fun _ _ => none) s).runK (mix LT B H) (φ H)
            fun r χ => K r.1 r.2 (mix LT B H) χ)
          (E0 LT fun H => (hS q s).ev (mix LT B H) fun r => runA h1 (k r.1) r.2 (mix LT B H) (φ H) K) (j' * c)
          (WI LT γ φ + E0 LT fun H => Mass γ (mix LT B H) ((QProg.query q k).simulate hS (fun _ _ => none) s) (φ H)) := by
      intro j' a2
      have z := tri_evG hn h0 (B := B) (jc j')
        (F := fun (r : S.R q × σ) H ψ => ((k r.1).simulate hS (fun _ _ => none) r.2).runK (mix LT B H) ψ
          fun r χ => K r.1 r.2 (mix LT B H) χ)
        (G := fun r H ψ => runA h1 (k r.1) r.2 (mix LT B H) ψ K)
        (M := fun r H ψ => Mass γ (mix LT B H) ((k r.1).simulate hS (fun _ _ => none) r.2) ψ)
        (fun r H => (runK_QF _ _ fun a => hK _ _ _).zero) (fun r H => (runA_QF h1 _ hK _ _).zero)
        (fun r H => Mass_zero _ _) (fun _ _ _ => Mass_nn h0 _ _ _)
        (fun r φ' => ih r.1 j' r.2 φ' (a2 _)) (hS q s) φ
      simp only [QProg.simulate, runK_ofProg_bind, Mass_ofProg]
      exact z
    unfold QProg.AtMost at hj
    cases e : isS q with
    | false =>
      simp only [e, Bool.false_eq_true, ite_false] at hj
      simp only [runA, same q s _ _ e, HC.wr_nil]
      exact key j hj
    | true =>
      simp only [e, ite_true] at hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have k1 := key j' hj.2
      have k2 := (step q s φ (fun r s' H ψ => runA h1 (k r) s' H ψ K) e
        fun r s' H => runA_QF h1 (k r) hK s' H).mono Rat.le_refl Rat.le_refl ⟨hc, Rat.le_refl⟩
        ⟨WI_nn h0, show _ ≤ WI LT γ φ + E0 LT fun H => Mass γ (mix LT B H)
          ((QProg.query q k).simulate hS (fun _ _ => none) s) (φ H) from by
            have : 0 ≤ E0 LT fun H => Mass γ (mix LT B H)
              ((QProg.query q k).simulate hS (fun _ _ => none) s) (φ H) := Es_nonneg fun _ => Mass_nn h0 _ _ _
            grind⟩
      have := k1.trans0 k2 (jc _) hc
        (Es_nonneg fun H => ev_nonneg _ _ fun r => (runA_QF h1 (k r.1) hK r.2 _).nonneg _)
        (Es_nonneg fun H => ev_nonneg _ _ fun r => (runA_QF h1 (k r.1) hK r.2.1 _).nonneg _) (pn _ _)
      rw [show ((j' + 1 : Nat) : Rat) * c = j' * c + c by push_cast; grind]
      exact this

end GS
end Faest
