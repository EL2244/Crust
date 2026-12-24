import Graupel.Proof.MixedNode
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
open Compressed Quantum.Deep
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset Matrix Function
namespace Graupel.Proof.Mixed
open Common.Walk Quantum
open Quantum.Deep (len Ideal iota actF Addr Joint)
open Quantum.Deep.Walk (test move len_nonneg P P_mem P_draw P_act P_ask P_layer local_act local_test local_move outcomes draws roots)
variable {B C Y U A A' O α : Type} [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] [Fintype A']
  [Fintype O] {S : Regs} {Rc : Compressed.DB C Y} {c n k s q d N q' d' N' : ℕ} {a : C → Y → A}

def reach (s : ℕ) (a : C → Y → A) (Rc : Compressed.DB C Y) (Ψ : Joint B C Y U A) (ω : Deep.Ideal B C Y U → ℂ) (q d N : ℕ) : ℝ :=
  √(pull a Rc Ψ ω + 6 * (s / Fintype.card Y) * N * nrm (st Ψ)) + √(s / Fintype.card Y) * √(d * q) * size Ψ ω +
    N * √(Fintype.card Y : ℝ)⁻¹ * len ω
theorem reach_nonneg (Ψ : Joint B C Y U A) (ω) : 0 ≤ reach s a Rc Ψ ω q d N := by
  have := len_nonneg ω; unfold reach size; positivity
variable {Ψ : Joint B C Y U A} {ω : Deep.Ideal B C Y U → ℂ} {Φ : O → Joint B C Y U A} {ω' : O → Deep.Ideal B C Y U → ℂ}
theorem reach_sum {R : O → Compressed.DB C Y} (mass : ∑ o, nrm (st (Φ o)) = nrm (st Ψ)) (short : ∑ o, len (ω' o) ^ 2 ≤ len ω ^ 2) :
    √(∑ o, reach s a (R o) (Φ o) (ω' o) q d N ^ 2) ≤ √(∑ o, pull a (R o) (Φ o) (ω' o) + 6 * (s / Fintype.card Y) * N * nrm (st Ψ)) +
      √(s / Fintype.card Y) * √(d * q) * size Ψ ω + N * √(Fintype.card Y : ℝ)⁻¹ * len ω := by
  have scale {g z : ℝ} {x : O → ℝ} (g0 : 0 ≤ g) (z0 : 0 ≤ z) (h : ∑ o, x o ^ 2 ≤ z ^ 2) : √(∑ o, (g * x o) ^ 2) ≤ g * z :=
    Real.sqrt_le_iff.2 ⟨by positivity, by simp only [mul_pow, ← mul_sum]; gcongr⟩
  have pos (Ψ : Joint B C Y U A) (ω : Deep.Ideal B C Y U → ℂ) : 0 ≤ 3 * Real.pi ^ 2 * len ω ^ 2 + 48 * nrm (st Ψ) := by
    have := nrm_nonneg (st Ψ); positivity
  refine (sqrt_sum_add_sq_le ..).trans (add_le_add ((sqrt_sum_add_sq_le ..).trans (add_le_add (le_of_eq ?_)
    (scale (by positivity) (Real.sqrt_nonneg _) ?_))) (scale (by positivity) (len_nonneg _) short))
  · rw [← mass, mul_sum, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun o _ => Real.sq_sqrt (add_nonneg (pull_nonneg ..) (by have := nrm_nonneg (st (Φ o)); positivity)))
  · simp only [size, Real.sq_sqrt (pos ..), sum_add_distrib, ← mul_sum, mass]; gcongr
theorem reach_step (hk : k ≤ s) (mass : ∑ o, nrm (st (Φ o)) = nrm (st Ψ)) (short : ∑ o, len (ω' o) ^ 2 ≤ len ω ^ 2)
    (near : √(∑ o, gap a Rc (Φ o) (ω' o) ^ 2) ≤ gap a Rc Ψ ω + Real.pi * √(k * (2 * s + k) / Fintype.card Y) * len ω)
    (gain : ∀ p p', √(∑ o, pot (ind (Twin own p p')) Rc (st (Φ o))) ≤
      √(pot (ind (Twin own p p')) Rc (st Ψ)) + 2 * √k * √(2 * s * (Fintype.card Y : ℝ)⁻¹) * √(nrm (st Ψ)))
    (deep : √(d' * q') + √k ≤ √(d * q)) (few : N' ≤ N) :
    √(∑ o, reach s a Rc (Φ o) (ω' o) q' d' N' ^ 2) ≤ reach s a Rc Ψ ω q d N := by
  have n0 := nrm_nonneg (st Ψ); have l0 := len_nonneg ω
  have s0 : 0 ≤ √(s / Fintype.card Y : ℝ) * size Ψ ω := by unfold size; positivity
  have top := sqrt_shift _ _ _ (6 * (s / Fintype.card Y) * N' * nrm (st Ψ)) (pull_nonneg ..) (sum_nonneg fun _ _ => pull_nonneg ..)
    (by unfold size; positivity) (by positivity) (pull_step hk near gain)
  have a1 : √(pull a Rc Ψ ω + 6 * (s / Fintype.card Y) * N' * nrm (st Ψ)) ≤ √(pull a Rc Ψ ω + 6 * (s / Fintype.card Y) * N * nrm (st Ψ)) := by
    gcongr
  have a2 : N' * √(Fintype.card Y : ℝ)⁻¹ * len ω ≤ N * √(Fintype.card Y : ℝ)⁻¹ * len ω := by gcongr
  refine (reach_sum mass short).trans ?_
  unfold reach
  linarith [mul_le_mul_of_nonneg_right deep s0]
theorem cut_kept {Φ : St B C Y} {j : C} {y : Y} (hj : Rc j = some y) (h : Fine Rc Φ c n) :
    (∀ v, Fine Rc (cut j v Φ) c n) ∧ ∀ om, ∑ v, pot om Rc (cut j v Φ) = pot om Rc Φ := by
  have e (v) : cut j v Φ = if v = y then Φ else 0 := funext₂ fun b g => by
    by_cases hb : Φ b g = 0
    · by_cases k : v = y <;> simp [cut, hb, k]
    · by_cases k : v = y <;> simp [cut, k, h.agrees b g hb j y hj, eq_comm (a := y)]
  refine ⟨fun v => ?_, fun om => by rw [sum_eq_single y (fun v _ k => by simp [e, k, pot, rho, Compressed.comp]) (by simp), e, if_pos rfl]⟩
  rw [e]
  split_ifs
  exacts [h, ⟨fun _ _ k => (k rfl).elim, fun D k => (k (by simp [rho, Compressed.comp])).elim, h.small⟩]
theorem walk (E : α → Prop) (enc : C → Y × U → S.V) {a' : C → Y → A'} (ha : Addr a) (ha' : Addr a') (t : Quantum.Tree S C (fun _ => Y × U) α)
    (caps : t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N) (hs : c + n + q + N ≤ s) (Ψ Ψ' ω) (h : Fine Rc (st Ψ) c n)
    (h' : Fine Rc (st Ψ') c n) (hω : Deep.Thin (c + n) ω) :
    √(P a E t Ψ) ≤ √(P a' E t Ψ') + reach s a Rc Ψ ω q d N + reach s a' Rc Ψ' ω q d N := by
  have join {O : Type} [Fintype O] {x y w w' : O → ℝ} {X X' : ℝ} (y0 : ∀ o, 0 ≤ y o) (w0 : ∀ o, 0 ≤ w o) (w1 : ∀ o, 0 ≤ w' o)
      (u : ∀ o, √(x o) ≤ √(y o) + w o + w' o) (v : √(∑ o, w o ^ 2) ≤ X) (v' : √(∑ o, w' o ^ 2) ≤ X') :
      √(∑ o, x o) ≤ √(∑ o, y o) + X + X' := by
    simpa using outcomes x y w w' (fun _ => 0) (G := 0) (L := 0) y0 w0 w1 (fun _ => le_rfl) le_rfl le_rfl (by simpa using u) v v' (by simp)
  induction t generalizing q d N c n Rc Ψ Ψ' ω with
  | ret x =>
    have leaf {A : Type} [Fintype A] {a : C → Y → A} (ha : Addr a) (Ψ : Joint S.Basis C Y U A) :
        |√(∑ w, Quantum.mass fun b => Ψ b w) - len ω| ≤ reach s a Rc Ψ ω q d N := by
      have e : √(∑ w, Quantum.mass fun b => Ψ b w) = len (held Rc Ψ) := by
        rw [← held_eq, Deep.Rot.len_rot (Deep.Walk.genR_skew _), Deep.Walk.len_emb]; rfl
      have g : gap a Rc Ψ ω ≤ reach s a Rc Ψ ω q d N := by
        have := pot_nonneg (ind_nonneg (One own Rc)) Rc (st Ψ); have := pot_nonneg (ind_nonneg (Both own Rc)) Rc (st Ψ)
        have := nrm_nonneg (st Ψ); have := len_nonneg ω
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity))) (by unfold size; positivity)) (by positivity)
      rw [e, ← Deep.iotaNorm _ C Y U A a ω ha fun j hj => (hω j hj).1]
      refine le_trans ?_ g
      simpa only [gap, Deep.Rot.len_eq, WithLp.toLp_sub] using abs_norm_sub_norm_le _ _
    have l1 := abs_le.1 (leaf ha Ψ); have l2 := abs_le.1 (leaf ha' Ψ')
    by_cases e : E x <;> simp only [P, Tree.real, e, if_true, if_false, sum_const_zero, Real.sqrt_zero] <;> linarith
  | draw p k ih =>
    rw [P_draw a E p k caps, P_draw a' E p k caps, add_assoc]
    exact draws p _ _ (add_nonneg (reach_nonneg ..) (reach_nonneg ..)) (fun b hb => P_mem a E (caps b hb) Ψ)
      (fun b hb => P_mem a' E (caps b hb) Ψ') fun b hb => by linarith [ih b (caps b hb) hs Ψ Ψ' ω h h' hω]
  | ask x k ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N from caps.1)
    rw [P_ask, P_ask]
    cases hx : Rc x with
    | some y =>
      obtain ⟨ω', thin, short, near⟩ := step_free (local_test x) Rc (k := 0) (s := s) (fun _ => by simp [free, hx]) (by omega) hω
      have drop {A : Type} [Fintype A] {a : C → Y → A} (ha : Addr a) {Ψ : Joint S.Basis C Y U A} (h : Fine Rc (st Ψ) c n) :=
        let u := tested a x Ψ (R := fun _ => Rc) (cut_kept hx h).1
        And.intro u.1 (reach_step (q := q) (d := d) (q' := q) (d' := d) (N := N + 1) (Nat.zero_le s) u.2.1 short (near _ a Ψ ha) (fun p p' => by
          simpa using Real.sqrt_le_sqrt ((u.2.2 (fun _ => p) fun _ => p').trans_eq ((cut_kept hx h).2 _))) (by simp) N.le_succ)
      exact join (fun r => (P_mem a' E (caps.2 r) _).1) (fun _ => reach_nonneg ..) (fun _ => reach_nonneg ..)
        (fun r => ih r (caps.2 r) (by simp only [Bool.toNat_true]; omega) _ _ _ ((drop ha h).1 r) ((drop ha' h').1 r) (thin r))
        (drop ha h).2 (drop ha' h').2
    | none =>
      have drop {A : Type} [Fintype A] {a : C → Y → A} (ha : Addr a) {Ψ : Joint S.Basis C Y U A} (h : Fine Rc (st Ψ) c n) :
          (∀ r : Y × U, Fine (Rc.put x r.1) (st (actF a (test x r) Ψ)) c (n + 1)) ∧
          √(∑ r : Y × U, reach s a (Rc.put x r.1) (actF a (test x r) Ψ) (next x ω r) q d N ^ 2) ≤ reach s a Rc Ψ ω q d (N + 1) := by
        obtain ⟨top, fine⟩ := pull_ask (s := s) ha hω hx h (by omega) (z := 6 * (s / Fintype.card Y) * N * nrm (st Ψ))
          (by have := nrm_nonneg (st Ψ); positivity)
        refine ⟨(tested a x Ψ fine).1, (reach_sum (tested a x Ψ fine).2.1 len_next).trans ?_⟩
        rw [reach, Nat.cast_succ, mul_add, mul_one, add_mul, add_comm (_ * nrm (st Ψ))]
        linarith
      exact join (fun r => (P_mem a' E (caps.2 r) _).1) (fun _ => reach_nonneg ..) (fun _ => reach_nonneg ..)
        (fun r => ih r (caps.2 r) (by simp only [Bool.toNat_true]; omega) _ _ _ ((drop ha h).1 r) ((drop ha' h').1 r) (thin_next hω r))
        (drop ha h).2 (drop ha' h').2
  | act m op k ih =>
    obtain ⟨ω', thin, short, near⟩ := step_free (local_act caps.1) Rc (k := 0) (s := s) (fun _ => by simp) (by omega) hω
    have drop {A : Type} [Fintype A] {a : C → Y → A} (ha : Addr a) {Ψ : Joint S.Basis C Y U A} (h : Fine Rc (st Ψ) c n) :
        (∀ o, Fine Rc (st (actF a (fun _ => op o) Ψ)) c n) ∧
        √(∑ o, reach s a Rc (actF a (fun _ => op o) Ψ) (ω' o) q d N ^ 2) ≤ reach s a Rc Ψ ω q d N := by
      have e (o) : st (actF a (fun _ => op o) Ψ) = app (beside fun _ => op o) (st Ψ) := funext₂ fun z g =>
        (beside_app (fun _ => op o) (st Ψ) z.1 z.2 g).symm
      have u := moved (s := s) (moves_beside (fun o (_ : A → U) => op o) fun _ => by convert caps.1) h (by omega)
      simp only [← e] at u
      exact ⟨u.1, reach_step (Nat.zero_le s) u.2.1 short (near _ a Ψ ha) (fun p p' => by simpa using u.2.2 p p') (by simp) le_rfl⟩
    rw [P_act, P_act]
    exact join (fun r => (P_mem a' E (caps.2 r) _).1) (fun _ => reach_nonneg ..) (fun _ => reach_nonneg ..)
      (fun r => ih r (caps.2 r) hs _ _ _ ((drop ha h).1 r) ((drop ha' h').1 r) (thin r)) (drop ha h).2 (drop ha' h').2
  | layer l f k ih =>
    choose pt _ hf using caps.1
    have hq := caps.2.1
    obtain ⟨ω', thin, short, near⟩ := step_free (local_move l pt enc) Rc (k := #l) (s := s)
      (fun _ => (card_le_card inter_subset_left).trans card_image_le) (by omega) hω
    have drop {A : Type} [Fintype A] {a : C → Y → A} (ha : Addr a) {Ψ : Joint S.Basis C Y U A} (h : Fine Rc (st Ψ) c n) :
        Fine Rc (st (actF a (move l pt enc) Ψ)) (c + 1 * #l) n ∧ √(∑ o : Unit, reach s a Rc (actF a (move l pt enc) Ψ) (ω' o)
          (q - #l) (d - 1) N ^ 2) ≤ reach s a Rc Ψ ω q d N := by
      obtain ⟨g, hg, e⟩ := moves_move a l pt enc
      have u := moved (s := s) hg h (by omega)
      simp only [← e] at u
      exact ⟨u.1 (), reach_step (by omega) u.2.1 short (near _ a Ψ ha) (fun p p' => by simpa using u.2.2 p p')
        (roots hq caps.2.2.1) le_rfl⟩
    rw [P_layer a E l pt enc f hf, P_layer a' E l pt enc f hf]
    exact join (fun _ => (P_mem a' E caps.2.2.2 _).1) (fun _ => reach_nonneg ..) (fun _ => reach_nonneg ..)
      (fun o => ih caps.2.2.2 (by omega) _ _ _ (drop ha h).1 (drop ha' h').1 ((show c + n + #l = c + 1 * #l + n by omega) ▸ thin o))
      (drop ha h).2 (drop ha' h').2
end Graupel.Proof.Mixed
