import Faest.QProof.IcmTreeRead
import Faest.QProof.IcmTreeReal
import Faest.QProof.IcmMuA1
/-! A2*: one call. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap
variable {κ d b K : Nat} {β : Type} {P : Prog (ChalSig κ) β} {A B D X Y : Rat} {R : Rec κ 128}
open MuA

def moveRec (T : Triple κ 128) (R : Rec κ 128) : Rec κ 128 :=
  R.map fun a => if a.1 = T.1 then (a.1, swap T.2.1 T.2.2 a.2) else a

theorem mem_moveRec {T : Triple κ 128} {k z} :
    (k, z) ∈ moveRec T R ↔ (k, if k = T.1 then swap T.2.1 T.2.2 z else z) ∈ R := by
  simp only [moveRec, List.mem_map]
  constructor
  · rintro ⟨⟨j, u⟩, m, e⟩
    by_cases c : j = T.1 <;> simp only [c, ite_true, ite_false, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · rw [ite_eq_left rfl, swap_swap]; exact c ▸ m
    · rw [ite_eq_right c]; exact m
  · intro m
    refine ⟨_, m, ?_⟩
    by_cases c : k = T.1 <;> simp only [c, ite_true, ite_false, swap_swap]

theorem pot_move (T : Triple κ 128) (Ψ : CState κ 128 d) : pot (moveRec T R) (fun E => Ψ (E.swapIn T)) = pot R Ψ := by
  unfold pot
  rw [← avg_inj (conj T) (fun a b e => by rw [← conj_conj T a, e, conj_conj]) fun U => ind (Miss R U) * moved U Ψ]
  refine avg_congr fun U => ?_
  have : Miss R (conj T U) ↔ Miss (moveRec T R) U := by
    simp only [Miss, mem_moveRec, conj]; split <;> rfl
  rw [ind_congr this]
  unfold moved dist
  rw [← icm_swapIn T fun E => qnorm (qsub (Ψ (E.swapIn (conj T U))) (Ψ E))]
  simp only [← swapIn_conj]

theorem good_move {F G : Cont κ 128 d} (T : Triple κ 128) (h : Good A B D (moveRec T R) F G) :
    Good A B D R (fun E => F (E.swapIn T)) fun E => G (E.swapIn T) := fun Φ => by
  have t := h fun E => Φ (E.swapIn T)
  have e (F : Cont κ 128 d) : icm (fun E => F E (Φ (E.swapIn T))) = icm fun E => F (E.swapIn T) (Φ E) := by
    rw [← icm_swapIn T]; simp only [swapIn_swapIn]
  have n : nn (fun E => Φ (E.swapIn T)) = nn Φ := icm_swapIn T fun E => qnorm (Φ E)
  rwa [e, e, n, pot_move] at t

theorem sw_eq {E : Cipher κ 128} (h : Valid E) (s : Triple κ 128) : sw s E = E.swapIn (s.1, s.2.1, E.dec s.1 s.2.2) := by
  rw [swapIn_eq h, (h _ _).2]; rfl

theorem valid_prog {E : Cipher κ 128} (h : Valid E) (l) : Valid (prog l E) := by
  induction l with
  | nil => exact h
  | cons s l ih => exact valid_swapOut ih _ _ _

theorem good_slot {F G : Cont κ 128 d} (hB : 0 ≤ B) (zF : ∀ E, F E (fun _ => 0) = 0) (zG : ∀ E, G E (fun _ => 0) = 0)
    (s : Triple κ 128) (h : ∀ R', R'.length = R.length + 1 → Good A B D R' F G) :
    Good A B D R (fun E => F (sw s E)) fun E => G (sw s E) := fun Φ => by
  have t := Good.one (R := R) ⟨false, s.1, s.2.2⟩ (F := fun t E => F (E.swapIn (s.1, s.2.1, t)))
    (G := fun t E => G (E.swapIn (s.1, s.2.1, t))) hB (fun _ _ => zF _) (fun _ _ => zG _)
    (fun t => good_move _ (h _ (by simp only [moveRec, List.length_map, List.length_cons]))) Φ
  have e (F : Cont κ 128 d) : icm (fun E => F (sw s E) (Φ E)) =
      icm fun E => F (E.swapIn (s.1, s.2.1, E.answer ⟨false, s.1, s.2.2⟩)) (Φ E) :=
    icm_congr fun E hE => by rw [sw_eq hE]; rfl
  rw [e, e]; exact t

theorem good_prog (hB : 0 ≤ B) (l : List (Triple κ 128)) : ∀ {F G : Cont κ 128 d}, (∀ E, F E (fun _ => 0) = 0) →
    (∀ E, G E (fun _ => 0) = 0) → (∀ R', R'.length = R.length + l.length → Good A B D R' F G) →
    Good A B D R (fun E => F (prog l E)) fun E => G (prog l E) := by
  induction l with
  | nil => intro F G _ _ h; exact h R rfl
  | cons s l ih =>
    intro F G zF zG h
    exact ih (F := fun E => F (sw s E)) (G := fun E => G (sw s E)) (fun _ => zF _) (fun _ => zG _) fun R' e =>
      good_slot hB zF zG s fun R'' e' => h _ (by rw [e', e]; rfl)

noncomputable def hit (R : Rec κ 128) (Φ : CState κ 128 d) (T : Triple κ 128) (E : Cipher κ 128) : Rat :=
  ind (¬Miss R T) * qnorm (Φ (E.swapIn T))
noncomputable def mv (R : Rec κ 128) (Φ : CState κ 128 d) (T : Triple κ 128) (E : Cipher κ 128) : Rat :=
  ind (Miss R T) * qnorm (qsub (Φ (E.swapIn T)) (Φ E))

theorem hit_nonneg (Φ : CState κ 128 d) (T E) : 0 ≤ hit R Φ T E := mul_nn (ind_nonneg _) (qnorm_nonneg _)
theorem mv_nonneg (Φ : CState κ 128 d) (T E) : 0 ≤ mv R Φ T E := mul_nn (ind_nonneg _) (qnorm_nonneg _)

theorem sumSlots_nonneg {h : Triple κ 128 → Cipher κ 128 → Rat} (h0 : ∀ T E, 0 ≤ h T E) (l E) : 0 ≤ sumSlots h l E := by
  induction l with
  | nil => exact Rat.le_refl
  | cons s l ih => exact Rat.add_nonneg (h0 _ _) ih

theorem tri_prog {Q : QState d → Rat} (hQ : QF Q) (Φ : CState κ 128 d) {E} (hE : Valid E) (l : List (Triple κ 128)) :
    Tri (Q (Φ (prog l E))) (Q (Φ E) + sumSlots (hit R Φ) l E) 1 (l.length * sumSlots (mv R Φ) l E) := by
  have q0 := hQ.nonneg (Φ E)
  induction l with
  | nil => exact Tri.of_le' (by simp only [prog, sumSlots, List.foldr_nil]; grind) (by simp only [sumSlots]; grind) (by simp)
  | cons s l ih =>
    have h0 := sumSlots_nonneg (hit_nonneg (R := R) Φ) l E
    have m0 := sumSlots_nonneg (mv_nonneg (R := R) Φ) l E
    have e : prog (s :: l) E = (prog l E).swapIn (s.1, s.2.1, (prog l E).dec s.1 s.2.2) := sw_eq (valid_prog hE l) s
    rw [e]
    simp only [sumSlots, List.length_cons]
    generalize (s.1, s.2.1, (prog l E).dec s.1 s.2.2) = T
    have h1 := hit_nonneg (R := R) Φ T (prog l E)
    have m1 := mv_nonneg (R := R) Φ T (prog l E)
    by_cases m : Miss R T
    · have t : Tri (Q (Φ ((prog l E).swapIn T))) (Q (Φ (prog l E))) 1 (mv R Φ T (prog l E)) := by
        rw [mv, ind_true m, Rat.one_mul]; exact hQ.close _ _
      exact (H3.tri_cs1 t ih m1 m0 (by grind)).right (by grind)
    · have := hQ.le (Φ ((prog l E).swapIn T))
      have e2 : hit R Φ T (prog l E) = qnorm (Φ ((prog l E).swapIn T)) := by rw [hit, ind_true m, Rat.one_mul]
      exact Tri.of_le' (by grind) (by grind) (mul_nn Rat.natCast_nonneg (by grind))

theorem slots_length {cs : List (Chal κ)} : (slots cs).length ≤ (cs.flatMap (·.ins)).length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [slots, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.length_map, List.length_zip, List.length_nil] at ih ⊢
    omega

theorem avg_hit (Φ : CState κ 128 d) : avg (fun T => icm (hit R Φ T)) ≤ 2 * R.length / (2 ^ κ * 2 ^ 128) * nn Φ := by
  have e (T) : icm (hit R Φ T) = ind (¬Miss R T) * nn Φ := by
    rw [nn, ← icm_swapIn T fun E => qnorm (Φ E)]; exact expect_mul_left ..
  simp only [e, avg_mul_right]
  refine mul_le_r ?_ (MuA.nn_nonneg Φ)
  have a : avg (fun T => ind (¬Miss R T)) ≤ R.length * (2 / (2 ^ κ * 2 ^ 128)) := by
    refine Rat.le_trans (avg_mono fun T => ind_mono fun m => ?_)
      (avg_ind_exists_le_mul R (fun a (T : Triple κ 128) => a.1 = T.1 ∧ (a.2 = T.2.1 ∨ a.2 = T.2.2)) fun a _ => avg_pair _ _)
    by_cases e : (T.1, T.2.1) ∈ R
    · exact ⟨_, e, rfl, .inl rfl⟩
    · exact ⟨(T.1, T.2.2), Classical.byContradiction fun e' => m ⟨e, e'⟩, rfl, .inr rfl⟩
  rw [Rat.div_def] at *
  generalize ((2 : Rat) ^ κ * 2 ^ 128)⁻¹ = z at *
  grind

theorem avg_mv (Φ : CState κ 128 d) : avg (fun T => icm (mv R Φ T)) = pot R Φ :=
  avg_congr fun _ => expect_mul_left ..

theorem one_log {F G : Cont κ 128 d} {j : Nat} (hF : ∀ E, QF (F E)) (hG : ∀ E ψ, 0 ≤ G E ψ)
    (zG : ∀ E, G E (fun _ => 0) = 0) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ R', R'.length ≤ R.length + b → Good A (j * X) (j * Y) R' F G) {l : List (Triple κ 128)} (hl : l.length ≤ b)
    (Φ : CState κ 128 d) :
    Tri (icm fun E => F (prog l E) (Φ (prog l E)))
      (icm (fun E => G (prog l E) (Φ E)) + A * nn Φ + icm (sumSlots (hit R Φ) l)) 1
      ((j + 1 : Nat) * (b * icm (sumSlots (mv R Φ) l) + (X * pot R Φ + Y * nn Φ))) := by
  have n0 := MuA.nn_nonneg Φ
  have g0 : 0 ≤ icm fun E => G (prog l E) (Φ E) := expect_nonneg _ fun _ => hG _ _
  have a0 := mul_nn hA n0
  have s0 : 0 ≤ icm (sumSlots (mv R Φ) l) := expect_nonneg _ (sumSlots_nonneg (mv_nonneg Φ) l)
  have i0 : 0 ≤ icm (sumSlots (hit R Φ) l) := expect_nonneg _ (sumSlots_nonneg (hit_nonneg Φ) l)
  have x0 := mul_nn hX (pot_nonneg (R := R) (Ψ := Φ))
  have y0 := mul_nn hY n0
  have t1 : Tri (icm fun E => F (prog l E) (Φ (prog l E)))
      (icm (fun E => F (prog l E) (Φ E)) + icm (sumSlots (hit R Φ) l)) 1 (b * icm (sumSlots (mv R Φ) l)) := fun t ht => by
    have := icm_mono fun E hE => tri_prog (R := R) (hF (prog l E)) Φ hE l t ht
    unfold icm at *
    simp only [expect_add, expect_mul_left] at this
    have c := mul_le_l (mul_le_r (Rat.natCast_le_natCast.2 hl) s0) (show 0 ≤ 1 + 1 / t by have := one_div_pos ht; grind)
    grind
  have t2 := good_prog (R := R) (mul_nn Rat.natCast_nonneg hX) l (fun E => QF.zero (hF E)) zG
    (fun R' e => h R' (by omega)) Φ
  have t3 : Tri (icm (fun E => F (prog l E) (Φ E)) + icm (sumSlots (hit R Φ) l))
      (icm (fun E => G (prog l E) (Φ E)) + A * nn Φ + icm (sumSlots (hit R Φ) l)) 1 (j * (X * pot R Φ + Y * nn Φ)) :=
    fun t ht => by
      have := t2 t ht
      have := mul_nn (Rat.le_of_lt ht) i0
      grind
  exact H3.tri_cs1 t1 t3 (mul_nn Rat.natCast_nonneg s0) (by grind) (by grind)

theorem good_call (hP : CallOK P b K) (hb : b < 2 ^ 128) {F G : β → Cont κ 128 d} {j ρ : Nat}
    (hF : ∀ o E, QF (F o E)) (hG : ∀ o E ψ, 0 ≤ G o E ψ) (zG : ∀ o E, G o E (fun _ => 0) = 0)
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ o R', R'.length ≤ R.length + b → Good A (j * X) (j * Y) R' (F o) (G o)) (hR : R.length ≤ ρ) :
    Good (ratio b ^ b * (A + b * (2 * K * ρ / (2 ^ κ * 2 ^ 128)))) ((j + 1 : Nat) * (ratio b ^ b * (X + b * b * K)))
      ((j + 1 : Nat) * (ratio b ^ b * Y)) R (fun E ψ => (Rl P E).expect fun o => F o E ψ)
      fun E ψ => ratio b ^ b * (U P).expect fun r => G r.1 (prog (slots r.2) E) ψ := by
  intro Φ t ht
  have γ0 : 0 ≤ ratio b ^ b := Rat.le_trans (by decide) (pi_one_le_pow (one_le_ratio b) b)
  have n0 := MuA.nn_nonneg Φ
  have r1 := real_le hP hb (g := fun o E => F o E (Φ E)) fun o E => (hF o E).nonneg _
  have key := expect_mono_on hP.size fun r k => Rat.le_trans
    (show ind (WFs (slots r.2)) * icm (fun E => F r.1 (prog (slots r.2) E) (Φ (prog (slots r.2) E))) ≤ _ by
      have := mul_le_r (ind_le_one (WFs (slots r.2))) (show 0 ≤ icm (fun E => F r.1 (prog (slots r.2) E)
        (Φ (prog (slots r.2) E))) from expect_nonneg _ fun _ => (hF _ _).nonneg _)
      rwa [Rat.one_mul] at this)
    (one_log (hF r.1) (hG r.1) (zG r.1) hA hX hY (h r.1) (Nat.le_trans slots_length k.2.1) Φ t ht)
  have b1 := sum_le hP (mv_nonneg (R := R) Φ)
  rw [avg_mv] at b1
  have bK : (0 : Rat) ≤ b * K := mul_nn Rat.natCast_nonneg Rat.natCast_nonneg
  have b2 := Rat.le_trans (sum_le hP (hit_nonneg (R := R) Φ)) (mul_le_l (Rat.le_trans (avg_hit Φ) (mul_le_r
    (div_le_div_right' (mul_nn (Rat.pow_nonneg (by decide)) (Rat.pow_nonneg (by decide)))
      (mul_le_l (Rat.natCast_le_natCast.2 hR) (by decide))) n0)) bK)
  have e : icm (fun E => ratio b ^ b * (U P).expect fun r => G r.1 (prog (slots r.2) E) (Φ E)) =
      ratio b ^ b * (U P).expect fun r => icm fun E => G r.1 (prog (slots r.2) E) (Φ E) := by
    unfold icm; rw [expect_mul_left, expect_comm]
  simp only [expect_add, expect_mul_left, expect_const] at key
  rw [e]
  refine Rat.le_trans r1 (Rat.le_trans (mul_le_l key γ0) ?_)
  have c1 := mul_le_l (mul_le_l b2 (show 0 ≤ 1 + t by grind)) γ0
  have c2 := mul_le_l (mul_le_l (mul_le_l (mul_le_l b1 (Rat.natCast_nonneg (a := b))) (Rat.natCast_nonneg (a := j + 1)))
    (show 0 ≤ 1 + 1 / t by have := one_div_pos ht; grind)) γ0
  simp only [Rat.div_def _ (2 ^ κ * 2 ^ 128)] at *
  generalize ((2 : Rat) ^ κ * 2 ^ 128)⁻¹ = z at *
  generalize ratio b ^ b = γ at *
  generalize 1 + 1 / t = u at *
  grind

end Faest.QI.Tr
