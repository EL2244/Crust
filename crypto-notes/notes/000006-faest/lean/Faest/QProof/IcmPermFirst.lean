import Faest.QProof.IcmPerm
import Faest.QProof.QBnd
/-! A2 when all queries `new` come before the cipher calls. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx MuA
attribute [local irreducible] permStep lazyPerm
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {α σ τ : Type} {p c qs n b K : Nat}

theorem asks_qq {S : Sig} {κ m : Nat} {P : S.Q → Bool} {x put hk} {k : CP S κ 128 m d α} {j}
    (h : QProg.Asks (.qquery x put hk k : CP S κ 128 m d α) P j) : k.Asks P j := by
  simpa only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] using h

theorem still {h : Handler C.MuSig Sig.empty σ} {h' : Handler C.MuSig Sig.empty τ} {G : Orc σ C.P.lam 128} {G' s s'}
    (e : G s = G' s') (r : ∀ q, h (.ro q) s = .pure (H q, s)) (r' : ∀ q, h' (.ro q) s' = .pure (H q, s'))
    (B : C.QAdv C.MuSig d Bool) : ∀ ψ, B.Asks C.isNew 0 → runC H h G G B s ψ Kb = runC H h' G' G' B s' ψ Kb := by
  induction B with
  | pure a => intro ψ _; rfl
  | unif u k ih => intro ψ h; exact avg_congr fun i => ih i ψ (h i)
  | gate U hU k ih => intro ψ h; exact ih _ h
  | measure b k ih => intro ψ h; simp only [runC, ih true _ (h _), ih false _ (h _)]
  | qquery x put hk k ih => intro ψ h; exact ih _ (asks_qq h)
  | query q k ih =>
    intro ψ h
    cases q with
    | call c => simp only [runC, e]; exact ih _ _ (h _)
    | super u => simp only [runC, e]; exact ih _ _ (h _)
    | ask q =>
      have ⟨a1, b1⟩ := MuB.asks_ask h
      cases q with
      | ro q => simp only [runC, r, r', expect_pure]; exact ih _ _ (b1 _)
      | new mu sets => cases a1

theorem blind {S : Sig} {h : Handler S Sig.empty σ} (G G' : Orc σ C.P.lam 128) (K) (A : CP S C.P.lam 128 C.P.M d α) :
    ∀ s ψ, A.Calls 0 0 → runC H h G G A s ψ K = runC H h G' G' A s ψ K := by
  induction A with
  | pure a => intro s ψ _; rfl
  | unif u k ih => intro s ψ h; exact avg_congr fun i => ih i s ψ (calls_unif.1 h i)
  | gate U hU k ih => intro s ψ h; exact ih _ _ h
  | measure b k ih => intro s ψ h; simp only [runC, ih true _ _ (calls_measure.1 h _), ih false _ _ (calls_measure.1 h _)]
  | qquery x put hk k ih => intro s ψ h; exact ih _ _ (calls_qquery.1 h)
  | query q k ih =>
    intro s ψ h
    cases q with
    | call c => exact absurd (calls_call.1 h).1 (by decide)
    | super u => exact absurd (calls_super.1 h).1 (by decide)
    | ask q => simp only [runC]; exact congrArg _ (funext fun r => ih _ _ _ (calls_ask.1 h _))

theorem walk0 {Q : Rel C.P.lam 128 d} {ρ : Nat} (S : Steps b ρ (1.01 * K) Q) (hs : Spread C K H) (hb : b ≤ 2 ^ 50)
    {k : α → C.QAdv C.MuSig d Bool} (hk : ∀ a, (k a).Asks C.isNew 0) (A : C.QAdv C.MuSig d α) :
    ∀ (qs : Nat) (R : Rec C.P.lam 128), A.Calls 0 0 → A.Asks C.isNew qs → A.Asks (C.longNew b) 0 → R.length + qs * b ≤ ρ →
      Q qs 0 R (realC (H := H) (A.bind k)) (resP (H := H) (A.bind k)) := by
  induction A with
  | pure a =>
    intro qs R _ _ _ _
    have : resP (H := H) (k a) = realC (H := H) (k a) := by
      funext E ψ; exact still (h := hRes C H) (h' := flat (S := C.MuSig) H (C.muReal E)) (G := Cipher.answer) (G' := ans E) (s := E) (s' := ())
        rfl (fun _ => rfl) (fun _ => rfl) _ ψ (hk a)
    show Q qs 0 R (realC (k a)) (resP (k a))
    rw [this]; exact S.refl _ _ _ fun E => (real_QF _ E).nonneg
  | unif m f ih => exact fun qs R h1 h2 h3 h4 => S.avg fun i => ih i qs R (calls_unif.1 h1 i) (h2 i) (h3 i) h4
  | gate U hU f ih => exact fun qs R h1 h2 h3 h4 => S.map (g := applyGate U) (ih qs R h1 h2 h3 h4) hU (gate_short hU)
  | measure g f ih =>
    exact fun qs R h1 h2 h3 h4 => S.cut (ih true qs R (calls_measure.1 h1 _) (h2 _) (h3 _) h4)
      (ih false qs R (calls_measure.1 h1 _) (h2 _) (h3 _) h4) g
  | qquery x put hk f ih =>
    exact fun qs R h1 h2 h3 h4 => S.map (g := fun ψ w => ψ (put (H (x w)) w))
      (ih qs R (calls_qquery.1 h1) (asks_qq h2) (asks_qq h3) h4)
      (fun ψ => Std.le_of_eq (qnorm_put hk H ψ)) fun ψ χ => Std.le_of_eq (qnorm_put hk H (qsub ψ χ))
  | query q f ih =>
    intro qs R h1 h2 h3 h4
    cases q with
    | call c => exact absurd (calls_call.1 h1).1 (by decide)
    | super u => exact absurd (calls_super.1 h1).1 (by decide)
    | ask q =>
      have h1 := calls_ask.1 h1
      have ⟨a3, h3⟩ := MuB.asks_ask h3
      cases q with
      | ro x => exact ih (H x) qs R (h1 _) (h2 _) (h3 _) h4
      | new mu sets =>
        obtain ⟨q1, h2⟩ : 1 ≤ qs ∧ ∀ r, _ := h2
        obtain ⟨j, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by omega⟩
        have hl : sets.flatten.length ≤ b := by simpa only [longNew, decide_eq_false_iff_not, Nat.not_lt] using a3
        rw [Nat.succ_mul] at h4
        have len : All (fun ω => (trs ω.2).length = sets.flatten.length ∧
            (ω.2.map (·.2.1)).flatten.length = sets.flatten.length) (drawA C H mu sets) :=
          all_bind.2 (all_of_forall (fun _ => (drawCs_length _ sets).bind fun _ e => all_pure.2 e) _)
        have t := S.call (R := R) (drawA C H mu sets) (fun ω => trs ω.2) (j := j) (p := 0)
          (F := fun ω E => realC (H := H) ((f (ω.1, outs ω.2 E)).bind k) E)
          (G := fun ω E => resP (H := H) ((f (ω.1, outs ω.2 E)).bind k) E)
          (fun ω E => ⟨real_QF _ E, real_near _ E⟩) (fun ω E => resP_QF _ E)
          (len.mono fun ω g => ⟨by omega,
            S.lists ω.2 (F := fun r => realC ((f (ω.1, r)).bind k)) (G := fun r => resP ((f (ω.1, r)).bind k))
              (fun r E => QF.zero (real_QF _ E)) (fun r E => QF.zero (resP_QF _ E)) fun r R' g' =>
                ih (ω.1, r) j R' (h1 _) (h2 _) (h3 _) (by have := g'.trans (congrArg (R.length + ·) g.2); omega)⟩)
          (by omega) (drawA_point hs hb mu hl)
        have f1 : realC (H := H) (.query (.ask (.new mu sets)) fun r => (f r).bind k) = fun E ψ => (drawA C H mu sets).expect fun ω =>
            realC (H := H) ((f (ω.1, outs ω.2 E)).bind k) E ψ := by
          funext E ψ; exact real_eq C H mu sets E _
        have f2 : resP (H := H) (.query (.ask (.new mu sets)) fun r => (f r).bind k) = fun E ψ => (drawA C H mu sets).expect fun ω =>
            resP (H := H) ((f (ω.1, outs ω.2 ((trs ω.2).foldl Cipher.swapIn E))).bind k)
              ((trs ω.2).foldl Cipher.swapIn E) ψ := by
          funext E ψ; simp only [resP, runC, hRes, drawA, expect_bind, expect_pure]
        rw [QProg.bind, f1, f2]
        exact t

theorem run_pot (hs : Spread C K H) (hb : b ≤ 2 ^ 128) (j) (G : Orc Hist C.P.lam 128) (A : C.QAdv C.MuSig d α) :
    ∀ r s ψ, A.Asks C.isNew r → A.Asks (C.badNew n) 0 → A.Asks (C.longNew b) 0 →
      runC H (hHist C H) G G A s ψ (fun _ s χ => MuD.Pot b K j s 0 * qnorm χ) ≤ MuD.Pot b K j s r * qnorm ψ := by
  have P0 := @MuD.Pot_nonneg b K j
  induction A with
  | pure a =>
    refine fun r s ψ _ _ _ => mul_le_r ?_ (qnorm_nonneg _)
    have a := MuD.G_mono (m := MuD.cIn s.flatten) (MuD.rin_nonneg (b := b) (K := K)) (cast_nn b) (Nat.zero_le r) j
    have c := MuD.G_mono (m := MuD.cOut s.flatten) (B := 1) MuD.rho_nonneg (by decide)
      (Nat.mul_le_mul_right b (Nat.zero_le r)) j
    exact Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 c)
  | unif j k ih => exact fun r s ψ a b c => avg_le fun i => ih i r s ψ (a i) (b i) (c i)
  | gate U hU k ih => exact fun r s ψ a b c => Rat.le_trans (ih r s _ a b c) (mul_le_l (hU ψ) (P0 _ _))
  | measure f k ih =>
    intro r s ψ a b c
    have x := ih true r s (cut f true ψ) (a _) (b _) (c _)
    have y := ih false r s (cut f false ψ) (a _) (b _) (c _)
    rw [← H3.qn_cut f ψ, Rat.mul_add]
    exact Rat.le_trans (Rat.add_le_add_right.2 x) (Rat.add_le_add_left.2 y)
  | qquery x put hk k ih =>
    intro r s ψ a b c
    rw [← H3.qn_put hk H ψ]
    exact ih r s _ (asks_qq a) (asks_qq b) (asks_qq c)
  | query q k ih =>
    intro r s ψ a b c
    cases q with
    | call z => exact ih _ r s ψ (a _) (b _) (c _)
    | super u => rw [← qn_sup u (G s) ψ]; exact ih _ r s _ (a _) (b _) (c _)
    | ask q =>
      have ⟨e1, b2⟩ := MuB.asks_ask b
      have ⟨e2, c2⟩ := MuB.asks_ask c
      cases q with
      | ro q => exact ih _ r s ψ (a _) (b2 _) (c2 _)
      | new mu sets =>
        have ⟨a1, a2⟩ : 1 ≤ r ∧ ∀ o, (k o).Asks C.isNew (r - 1) := a
        refine Rat.le_trans (expect_mono _ fun o => ih o.1 (r - 1) o.2 ψ (a2 _) (b2 _) (c2 _)) ?_
        have := step hs hb e1 e2 j s (r - 1)
        rw [show r - 1 + 1 = r by omega] at this
        simp only [Rat.mul_comm _ (qnorm ψ), expect_mul_left]
        exact mul_le_l this (qnorm_nonneg _)

theorem pot_init (hK : 1 ≤ K) (m : Nat) :
    MuD.Pot b K (m + 1) [] qs ≤ 2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) := by
  have a := MuD.G_init_le (MuD.rin_nonneg (b := b) (K := K)) (cast_nn b) qs m
  have c := MuD.G_init_le (B := 1) MuD.rho_nonneg (by decide) (qs * b) m
  have qb := cast_nn (qs * b)
  have k1 : ((1 : Nat) : Rat) ≤ K := Rat.natCast_le_natCast.2 hK
  have z := Rat.mul_nonneg qb MuD.rho_nonneg
  have e : ((qs * b : Nat) : Rat) * (1 / 2 ^ 128) ≤ K * qs * b / 2 ^ 128 := by
    have := Rat.mul_le_mul_of_nonneg_right k1 z
    generalize (2 : Rat) ^ 128 = N at *
    push_cast at this ⊢; grind
  have f := div_le_div_right' (Rat.le_of_lt (MuD.fact_pos' (m + 1)))
    (mul_le_l (MuD.pow_mono z e m) (z := 1 * ((qs * b : Nat) : Rat)) (by rw [Rat.one_mul]; exact qb))
  have c := Rat.le_trans c f
  rw [show (qs : Rat) * (b * (K / 2 ^ 128)) = K * qs * b / 2 ^ 128 by generalize (2 : Rat) ^ 128 = N; grind] at a
  refine Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 c)) (Std.le_of_eq ?_)
  generalize (K * qs * b / 2 ^ 128 : Rat) ^ m = t
  push_cast; grind

theorem ch_two (x : Nat) : x ≤ 1 + Mult.ch x 2 := by
  induction x with
  | zero => omega
  | succ x ih => simp only [Mult.ch, Mu.ch_one] at ih ⊢; omega

theorem ch_three (x : Nat) : x ≤ 2 + Mult.ch x 3 := by
  induction x with
  | zero => omega
  | succ x ih =>
    have := ch_two x
    have e : Mult.ch (x + 1) 3 = Mult.ch x 2 + Mult.ch x 3 := rfl
    by_cases h : x ≤ 1
    · omega
    · have := Mult.ch_pos (n := x) (k := 2) (by omega); omega

theorem G_base (ρ B : Rat) (m j) : MuD.G ρ B m 0 (j + 1) = Mu.psi (j + 1) m := rfl

/-- A bound on the multiplicities of a history. -/
theorem exists_max (s : Hist) : ∃ m : Nat, ¬Big m s ∧ (m : Rat) ≤ 1 + ind (Big 1 s) + MuD.Pot b K 3 s 0 := by
  have e : MuD.Pot b K 3 s 0 = Mu.psi 3 (MuD.cIn s.flatten) + Mu.psi 3 (MuD.cOut s.flatten) := by
    unfold MuD.Pot; rw [Nat.zero_mul, G_base, G_base]
  have a0 := Mu.psi_nonneg 3 (MuD.cIn s.flatten)
  have c0 := Mu.psi_nonneg 3 (MuD.cOut s.flatten)
  have a1 := Mu.ch_le_psi 3 (MuD.cIn s.flatten)
  have c1 := Mu.ch_le_psi 3 (MuD.cOut s.flatten)
  rw [e]; clear e
  generalize Mu.psi 3 (MuD.cIn s.flatten) = u at *
  generalize Mu.psi 3 (MuD.cOut s.flatten) = v at *
  have top : ¬Big s.flatten.length s := fun ⟨z, h⟩ => by
    have := List.countP_le_length (p := (·.1 = z)) (l := s.flatten)
    have := List.countP_le_length (p := (·.2 = z)) (l := s.flatten)
    omega
  generalize s.flatten.length = M at top
  induction M with
  | zero => exact ⟨0, top, by have := ind_nonneg (Big 1 s); push_cast; grind⟩
  | succ M ih =>
    by_cases h : Big M s
    · refine ⟨M + 1, top, ?_⟩
      by_cases z : M = 0
      · subst z; have := ind_nonneg (Big 1 s); push_cast; grind
      obtain ⟨x, hx⟩ := h
      rw [ind_true ⟨x, by omega⟩]
      have a1 := a1 x
      have c1 := c1 x
      rcases hx with hx | hx
      · have : ((M + 1 : Nat) : Rat) ≤ (2 + Mult.ch (MuD.cIn s.flatten x) 3 : Nat) :=
          Rat.natCast_le_natCast.2 (Nat.le_trans hx (ch_three _))
        push_cast at this ⊢; grind
      · have : ((M + 1 : Nat) : Rat) ≤ (2 + Mult.ch (MuD.cOut s.flatten x) 3 : Nat) :=
          Rat.natCast_le_natCast.2 (Nat.le_trans hx (ch_three _))
        push_cast at this ⊢; grind
    · exact ih h

end Faest.QI.Perm
