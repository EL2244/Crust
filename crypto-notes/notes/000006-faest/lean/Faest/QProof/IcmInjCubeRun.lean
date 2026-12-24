import Faest.QProof.IcmInjCubeInfl
import Faest.QProof.IcmInjCubeStep
import Faest.QProof.IcmInfl
import Faest.QProof.IcmO2H
/-! The second difference along a run. -/
namespace Faest.QI.Cube
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {κ m d b : Nat} {α : Type}

variable {H : Fn m}

abbrev isCipher : CQ Query κ 128 d → Bool := fun | .ask _ => false | _ => true
/-- At most `p` cipher calls of either kind. -/
abbrev Sups (B : CP (RO m) κ 128 m d α) (p : Nat) : Prop := B.AtMost (S := (RO m).qcipher κ 128 d) isCipher (fun _ => false) p

theorem sups {B : CP (RO m) κ 128 m d α} {p c} (h : B.Calls p c) : Sups B (p + c) := by
  induction B generalizing p c with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (calls_unif.1 h i)
  | query q k ih =>
    cases q with
    | ask q => exact fun r => ih r (calls_ask.1 h r)
    | call x =>
      have := calls_call.1 h
      exact ⟨by omega, fun r => (ih r (this.2 r)).mono (by omega)⟩
    | super u =>
      have := calls_super.1 h
      exact ⟨by omega, fun r => (ih r this.2).mono (by omega)⟩
  | gate U _ k ih => exact ih h
  | measure f k ih => exact fun i => ih i (calls_measure.1 h i)
  | qquery x put _ k ih =>
    simp only [QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false]
    exact ih (calls_qquery.1 h)

theorem icm_add' (f g : Cipher κ 128 → Rat) : icm (fun E => f E + g E) = icm f + icm g := expect_add _ _ _
theorem icm_avg' {β : Type} [Enum β] (f : Cipher κ 128 → β → Rat) :
    icm (fun E => avg (f E)) = avg fun a => icm fun E => f E a := expect_avg_comm _ _

theorem runF_link (B : CP (RO m) κ 128 m d α) (Φ : CState κ 128 d)
    (K : Cipher κ 128 → α → QState d → Rat) (hK : ∀ E a, K E a (fun _ => 0) = 0) :
    icm (fun E => runC H (roH H) (ans E) (ans E) B () (Φ E) fun a _ χ => K E a χ) =
      runF H B Φ fun a Ψ => icm fun E => K E a (Ψ E) := by
  induction B generalizing Φ with
  | pure a => rfl
  | unif j k ih => simp only [runC, runF, icm_avg']; exact avg_congr fun i => ih i Φ
  | query q k ih =>
    cases q with
    | ask q => exact ih _ Φ
    | call c =>
      simp only [runC, runF]
      rw [← lsum_congr fun r _ => ih r (part c r Φ)]
      unfold icm
      rw [← expect_lsum]
      exact congrArg (Prog.expect _) (funext fun E => split_part (f := fun r ψ => runC H (roH H) (ans E) (ans E) (k r) () ψ
        fun a _ χ => K E a χ) (fun r => runC_null (fun a _ => hK E a) _ _) c Φ E)
    | super u => exact ih _ _
  | gate U _ k ih => exact ih _
  | measure f k ih => simp only [runC, runF, icm_add']; rw [ih, ih]
  | qquery x put _ k ih => exact ih _

theorem runF_mono {K K' : α → CState κ 128 d → Rat} (e : ∀ a Φ, K a Φ ≤ K' a Φ) (B : CP (RO m) κ 128 m d α) (Φ) :
    runF H B Φ K ≤ runF H B Φ K' := by
  induction B generalizing Φ with
  | pure a => exact e _ _
  | unif j k ih => exact avg_mono fun i => ih i Φ
  | query q k ih =>
    cases q with
    | ask q => exact ih _ Φ
    | call c => exact lsum_mono fun r _ => ih r _
    | super u => exact ih _ _
  | gate U _ k ih => exact ih _
  | measure f k ih => have := ih true fun E => cut f true (Φ E); have := ih false fun E => cut f false (Φ E); simp only [runF]; grind
  | qquery x put _ k ih => exact ih _

theorem runF_lin (x y : Rat) (K K' : α → CState κ 128 d → Rat) (B : CP (RO m) κ 128 m d α) (Φ) :
    runF H B Φ (fun a Ψ => x * K a Ψ + y * K' a Ψ) = x * runF H B Φ K + y * runF H B Φ K' := by
  induction B generalizing Φ with
  | pure a => rfl
  | unif j k ih => simp only [runF, ih, avg_add, avg_mul_left]
  | query q k ih =>
    cases q with
    | ask q => exact ih _ Φ
    | call c => simp only [runF, ih, lsum_add, lsum_mul_left]
    | super u => exact ih _ _
  | gate U _ k ih => exact ih _
  | measure f k ih => simp only [runF, ih]; grind
  | qquery x put _ k ih => exact ih _

/-! The second difference is linear in the state. -/

theorem DD_nonneg (hb : b ≤ 4) (Φ : CState κ 128 d) : 0 ≤ DD hb Φ :=
  avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ =>
    Rat.mul_nonneg (ind_nonneg _) (expect_nonneg _ fun _ => H3.qn_nonneg _)

theorem DD_map (hb : b ≤ 4) {g : QState d → QState d} (hg : ∀ ψ, qnorm (g ψ) ≤ qnorm ψ)
    (hl : ∀ x y z t : QState d, (fun w => g x w - g y w - g z w + g t w) = g fun w => x w - y w - z w + t w)
    (Φ : CState κ 128 d) : DD hb (fun E => g (Φ E)) ≤ DD hb Φ :=
  avg_mono fun _ => avg_mono fun _ => avg_mono fun _ => avg_mono fun _ =>
    Rat.mul_le_mul_of_nonneg_left (expect_mono _ fun E => by unfold dd; rw [hl]; exact hg _) (ind_nonneg _)

theorem DD_cut (hb : b ≤ 4) (f : Fin d → Bool) (Φ : CState κ 128 d) :
    DD hb (fun E => cut f true (Φ E)) + DD hb (fun E => cut f false (Φ E)) = DD hb Φ := by
  unfold DD
  simp only [← avg_add, ← Rat.mul_add, ← icm_add']
  refine avg_congr fun X => avg_congr fun v => avg_congr fun k => avg_congr fun k' => ?_
  congr 2; funext E
  have e : ∀ t, dd (prs hb X v) k k' (fun E => cut f t (Φ E)) E = cut f t (dd (prs hb X v) k k' Φ E) := fun t => by
    funext w; simp only [dd, cut]; split <;> grind
  rw [e, e, H3.qn_cut]

theorem DD_const (hb : b ≤ 4) (ψ : QState d) : DD (κ := κ) hb (fun _ => ψ) = 0 := by
  have e : ∀ (l k k') (E : Cipher κ 128), qnorm (dd l k k' (fun _ => ψ) E) = 0 := fun l k k' E => by
    rw [H3.qn_eq]
    refine (lsum_congr fun w _ => ?_).trans (lsum_zero _)
    simp only [dd]; grind
  have z : icm (fun _ : Cipher κ 128 => (0 : Rat)) = 0 := by
    simp [icm]
  simp only [DD, e, z, Rat.mul_zero, avg_zero]

theorem gate_lin (U : Fin d → Fin d → Rat) (x y z t : QState d) :
    (fun w => applyGate U x w - applyGate U y w - applyGate U z w + applyGate U t w) =
      applyGate U fun w => x w - y w - z w + t w := by
  funext i
  simp only [applyGate, sumFin_eq]
  have : ∀ l : List (Fin d), lsum l (fun w => U i w * x w) - lsum l (fun w => U i w * y w) - lsum l (fun w => U i w * z w) +
      lsum l (fun w => U i w * t w) = lsum l fun w => U i w * (x w - y w - z w + t w) := fun l => by
    induction l with
    | nil => simp only [lsum]; grind
    | cons a l ih => simp only [lsum, ← ih]; grind
  exact this _

theorem nn_nonneg (Φ : CState κ 128 d) : 0 ≤ nn Φ := expect_nonneg _ fun _ => H3.qn_nonneg _
theorem nn_map {g : Cipher κ 128 → QState d → QState d} (hg : ∀ E ψ, qnorm (g E ψ) ≤ qnorm ψ) (Φ : CState κ 128 d) :
    nn (fun E => g E (Φ E)) ≤ nn Φ := expect_mono _ fun E => hg E _
theorem nn_cut (f : Fin d → Bool) (Φ : CState κ 128 d) :
    nn (fun E => cut f true (Φ E)) + nn (fun E => cut f false (Φ E)) = nn Φ := by
  simp only [nn, ← icm_add', H3.qn_cut]

theorem tri_cs' {a x e s M : Rat} {n : Nat} (k : Tri a x 1 (n * M)) (h : Tri x e 1 s) (hM : 0 ≤ M)
    (hx : 0 ≤ x) : Tri a e 1 ((n + 1 : Nat) * (s + M)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : a ≤ x := Tri.le_of_zero (m := 0) (k.scale (by simp)) hx
    exact (h.left this).scale (by simp; grind)
  intro t ht
  have hN : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have c : ((n + 1 : Nat) : Rat) = n + 1 := by push_cast; rfl
  rw [c]
  generalize (n : Rat) = N at *
  have tN := Rat.mul_pos hN ht
  have hD : 0 < N + 1 + t := by grind
  have p1 : 0 < N * t / (N + 1 + t) := div_pos' tN hD
  have p2 : 0 < t / (N + 1) := div_pos' ht (by grind)
  have h1 := k _ p1
  have h2 := Rat.mul_le_mul_of_nonneg_left (h _ p2) (show 0 ≤ 1 + N * t / (N + 1 + t) by grind)
  have n1 : t ≠ 0 := by grind
  have n2 : N ≠ 0 := by grind
  have n3 : N + 1 ≠ 0 := by grind
  have n4 : N + 1 + t ≠ 0 := by grind
  have e1 : (1 + N * t / (N + 1 + t)) * (1 + t / (N + 1)) = 1 + t := by grind
  have e2 : (1 + 1 / (N * t / (N + 1 + t))) * N = (1 + 1 / t) * (N + 1) := by grind
  have e3 : (1 + N * t / (N + 1 + t)) * (1 + 1 / (t / (N + 1))) = (1 + 1 / t) * (N + 1) := by grind
  generalize 1 + N * t / (N + 1 + t) = A at *
  generalize 1 + t / (N + 1) = A' at *
  generalize 1 + 1 / (N * t / (N + 1 + t)) = A2 at *
  generalize 1 + 1 / (t / (N + 1)) = A3 at *
  have f1 : A * (A' * e + A3 * (1 * 1 * s)) = (1 + t) * e + (1 + 1 / t) * (N + 1) * s := by rw [← e1, ← e3]; grind
  have f2 : A2 * (1 * 1 * (N * M)) = (1 + 1 / t) * (N + 1) * M := by rw [← e2]; grind
  grind

/-- What the remaining `p` calls can add, after `t` calls. -/
noncomputable def rest (b p t : Nat) (Φ : CState κ 128 d) : Rat :=
  8 / 2 ^ κ * (b * b) * (1 / (2 ^ κ * 2 ^ 128) * (4 * p * t + 2 * p * p) * nn Φ)

theorem c1_nonneg (b : Nat) : (0 : Rat) ≤ 8 / 2 ^ κ * (b * b) :=
  Rat.mul_nonneg (Rat.le_of_lt (div_pos' (by decide) (Rat.pow_pos (by decide)))) (sq_pos _)
theorem c2_nonneg : (0 : Rat) ≤ 1 / (2 ^ κ * 2 ^ 128) :=
  Rat.le_of_lt (div_pos' (by decide) (Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))))
theorem c3_nonneg (p t : Nat) : (0 : Rat) ≤ 1 / (2 ^ κ * 2 ^ 128) * (4 * p * t + 2 * p * p) :=
  Rat.mul_nonneg c2_nonneg (by
    have := sq_pos (p : Rat)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.natCast_nonneg (a := t))
    grind)

theorem rest_mono {p t : Nat} {Φ Ψ : CState κ 128 d} (h : nn Ψ ≤ nn Φ) : rest b p t Ψ ≤ rest b p t Φ :=
  Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h (c3_nonneg p t)) (c1_nonneg b)

theorem rest_nonneg {p t : Nat} (Φ : CState κ 128 d) : 0 ≤ rest b p t Φ :=
  Rat.mul_nonneg (c1_nonneg b) (Rat.mul_nonneg (c3_nonneg p t) (nn_nonneg Φ))

theorem dyn_step (hb : b ≤ 4) {a x y : Rat} {p t : Nat} {Φ : CState κ 128 d} (hΦ : Infl.DegS t Φ)
    (h1 : Tri a x 1 (p * rest b p (t + 1) Φ)) (h2 : Tri x y 1 (8 / 2 ^ κ * infl hb Φ)) (hx : 0 ≤ x) :
    Tri a y 1 ((p + 1 : Nat) * rest b (p + 1) t Φ) := by
  have i0 := Rat.le_trans (infl_le hb Φ) (Rat.mul_le_mul_of_nonneg_left (Infl.pot_le hΦ) (sq_pos _))
  have hs : Tri _ _ 1 (8 / 2 ^ κ * (b * b) * (4 * t / (2 ^ κ * 2 ^ 128) * nn Φ)) := h2.scale (by
    have := Rat.mul_le_mul_of_nonneg_left i0 (Rat.le_of_lt (div_pos' (a := 8) (by decide) (Rat.pow_pos (n := κ) (a := 2) (by decide))))
    grind)
  refine (tri_cs' h1 hs (rest_nonneg _) hx).scale ?_
  simp only [Rat.one_mul]
  refine Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
  have a3 := Rat.mul_nonneg (c2_nonneg (κ := κ)) (nn_nonneg Φ)
  have c (j : Nat) : ((j + 1 : Nat) : Rat) = j + 1 := by push_cast; rfl
  unfold rest
  rw [c, c, ← Rat.mul_add]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (c1_nonneg b)
  simp only [Rat.div_def, Rat.one_mul] at a3 ⊢
  generalize ((2 : Rat) ^ κ * 2 ^ 128)⁻¹ = e at *
  grind

theorem dyn (hb : b ≤ 4) {B : CP (RO m) κ 128 m d α} {p t : Nat} (hB : Sups B p) {Φ : CState κ 128 d} (hΦ : Infl.DegS t Φ) :
    Tri (runF H B Φ fun _ => DD hb) (DD hb Φ) 1 (p * rest b p t Φ) := by
  have pos : ∀ (p t : Nat) (Φ : CState κ 128 d), (0 : Rat) ≤ p * rest b p t Φ :=
    fun p t Φ => Rat.mul_nonneg Rat.natCast_nonneg (rest_nonneg Φ)
  have shrink : ∀ {a : Rat} {p t : Nat} {Φ Ψ : CState κ 128 d}, Tri a (DD hb Ψ) 1 (p * rest b p t Ψ) → DD hb Ψ ≤ DD hb Φ →
      nn Ψ ≤ nn Φ → Tri a (DD hb Φ) 1 (p * rest b p t Φ) := fun h h0 h2 =>
    h.mono Rat.le_refl h0 ⟨by decide, Rat.le_refl⟩
      ⟨pos _ _ _, Rat.mul_le_mul_of_nonneg_left (rest_mono h2) Rat.natCast_nonneg⟩
  induction B generalizing Φ p t with
  | pure a => exact Tri.refl (DD_nonneg hb Φ) (pos p t Φ)
  | unif j k ih => simpa only [avg_const, runF] using Tri.avg fun i => ih i (hB i) hΦ
  | query q k ih =>
    cases q with
    | ask q => exact ih _ (hB _) hΦ
    | call c =>
      obtain ⟨h1, h2⟩ := hB
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have dg (r) : Infl.DegS (t + 1) (part c r Φ) := fun w => ((hΦ w).answer c r).congr fun E _ => by
        by_cases e : E.answer c = r
        · simp only [part, e, ite_true, ind_true, Rat.one_mul]
        · simp only [part, e, ite_false, ind_false, not_false_eq_true, Rat.zero_mul]
      have e : nn Φ = lsum Enum.elems fun r => nn (part c r Φ) := by
        simp only [nn, icm, ← expect_lsum]
        exact congrArg _ (funext fun E => split_part (f := fun _ ψ => qnorm ψ) (fun _ => qnorm_zero) c Φ E)
      have := Tri.lsum (l := Enum.elems) fun r _ => ih r (h2 r) (dg r)
      simp only [rest, lsum_mul_left, ← e] at this
      exact dyn_step hb hΦ this (DD_call hb c Φ) (lsum_nonneg fun _ _ => DD_nonneg hb _)
    | super u =>
      obtain ⟨h1, h2⟩ := hB
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have := ih () (h2 ()) (hΦ.sup u)
      simp only [rest, show nn (fun E => sup u E.answer (Φ E)) = nn Φ by simp only [nn, qn_sup]] at this
      exact dyn_step hb hΦ this (DD_super hb u Φ) (DD_nonneg hb _)
  | gate U hU k ih =>
    exact shrink (ih hB (hΦ.gate U)) (DD_map hb hU (gate_lin U) Φ) (nn_map (g := fun _ => applyGate U) (fun _ => hU) Φ)
  | measure f k ih =>
    have := (ih true (hB _) (hΦ.cut f true)).add (ih false (hB _) (hΦ.cut f false))
    rw [DD_cut] at this
    refine this.scale (Std.le_of_eq ?_)
    unfold rest
    rw [← nn_cut f Φ]; grind
  | qquery x put hk k ih =>
    simp only [QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at hB
    have q := fun ψ => Std.le_of_eq (H3.qn_put hk H ψ)
    exact shrink (ih hB (hΦ.perm _)) (DD_map hb (g := fun ψ w => ψ (put (H (x w)) w)) q (fun _ _ _ _ => rfl) Φ)
      (nn_map (g := fun _ ψ w => ψ (put (H (x w)) w)) (fun _ => q) Φ)

end Faest.QI.Cube
