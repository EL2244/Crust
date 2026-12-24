import Faest.QProof.IcmPermA1
import Faest.QProof.IcmPermDefs
import Faest.QProof.IcmMuA
/-! The real world against resampled mode, for distinct blocks. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx MuA
variable {κ : Nat}

abbrev drawCs (κ : Nat) (iv : Block) (sets : List (List (Nat × Nat))) := mapList (fun s => drawC κ (ins iv s)) sets

theorem drawCs_length (iv sets) : All (fun cs => (trs cs).length = sets.flatten.length ∧
    (cs.map (·.2.1)).flatten.length = sets.flatten.length) (drawCs κ iv sets) := by
  induction sets with
  | nil => exact ⟨rfl, rfl⟩
  | cons s sets ih =>
    simp only [mapList, drawC, bind_assoc', pure_bind']
    refine all_bind.2 (all_of_forall (fun k => (drawT_length _ _).bind fun t e => ih.bind fun l e' => ?_) _)
    simp only [all_pure, trs, List.flatMap_cons, List.length_append, List.map_cons, List.flatten_cons, List.length_map, ins] at *
    omega

theorem drawCs_point {b : Nat} (hb : b < 2 ^ 128) (iv) (sets : List (List (Nat × Nat))) (h : sets.flatten.length ≤ b)
    (i : Nat) (T : Triple κ 128) : (drawCs κ iv sets).expect (fun cs => ind ((trs cs)[i]? = some T)) ≤
      ind ((ins iv sets.flatten)[i]? = some T.2.1) * (1 / 2 ^ κ) * (1 / (2 ^ 128 - b)) := by
  have hb' : (b : Rat) < 2 ^ 128 := by exact_mod_cast hb
  have p0 : (0 : Rat) ≤ 1 / (2 ^ 128 - b) := Rat.le_of_lt (one_div_pos (by grind))
  induction sets generalizing i with
  | nil => simp [mapList, ind, ins, trs]
  | cons s sets ih =>
    simp only [List.flatten_cons, List.length_append] at h
    simp only [mapList, drawC, expect_bind, expect_pure, expect_bits, trs, List.flatMap_cons, List.flatten_cons]
    rw [show ins iv (s ++ sets.flatten) = ins iv s ++ ins iv sets.flatten from List.map_append]
    have ls : (ins iv s).length = s.length := List.length_map _
    by_cases c : i < (ins iv s).length
    · rw [List.getElem?_append_left c]
      refine Rat.le_trans (avg_mono (g := fun k => ind ((ins iv s)[i]? = some T.2.1) * ind (k = T.1) * (1 / (2 ^ 128 - b)))
        fun k => ?_) ?_
      · refine Rat.le_trans (expect_mono_on (drawT_length _ _) (g := fun t => ind (t[i]? = some T)) fun t e => ?_)
          (Rat.le_trans (drawT_point hb [] _ (by simp only [List.length_map, List.length_nil]; omega) i T) (mul_le_r ?_ p0))
        · rw [List.length_map] at e
          simp only [List.getElem?_append_left (e ▸ c), expect_const]; exact Rat.le_refl
        · rw [← ind_and]
          refine ind_mono fun e => ?_
          rw [List.getElem?_map] at e
          cases g : (ins iv s)[i]? <;> simp_all
      · rw [avg_mul_right, avg_mul_left, avg_ind_eq, card_bitVec, Rat.natCast_pow]; exact Rat.le_refl
    · have c' : (ins iv s).length ≤ i := by omega
      rw [List.getElem?_append_right c']
      refine avg_le fun k => expect_le_on (drawT_length _ _) fun t e => ?_
      rw [List.length_map] at e
      simp only [List.getElem?_append_right (e ▸ c'), e]
      exact ih (by omega) _

variable (C : Ctx) (H : Fn C.P.M)

def drawA (mu : C.Mu) (sets : List (List (Nat × Nat))) : Prog Sig.empty (Block × List (Ch C.P.lam)) :=
  (bits 128).bind fun ivpre => (drawCs C.P.lam (ivOf C H ivpre mu) sets).bind fun cs => .pure (ivpre, cs)

theorem sets_eq (E : C.Ciph) (iv sets f) : Prog.ev H (mapList (fun s => (C.withE E).encSet iv s) sets) f =
    (drawCs C.P.lam iv sets).expect fun cs => f (outs cs E) := by
  induction sets generalizing f with
  | nil => rfl
  | cons s sets ih =>
    rw [mapList, ev_bind]
    simp only [ev_bind, ev_pure, ih]
    rw [show drawCs C.P.lam iv (s :: sets) = (drawC _ (ins iv s)).bind fun a => (drawCs _ iv sets).bind fun l => .pure (a :: l)
      from rfl, expect_bind, drawC]
    simp only [encSet, ev_bind, ev_bits, ev_pure, expect_bind, expect_pure, expect_bits, expect_const, outs, List.map_cons, ins,
      List.map_map]
    rfl

theorem real_eq (mu sets E f) : (flat (S := C.MuSig) H (C.muReal E) (.new mu sets) ()).expect f = (drawA C H mu sets).expect fun ω =>
    f ((ω.1, outs ω.2 E), ()) := by
  simp only [flat, drawA, expect_bind, expect_pure, expect_fixH, muReal, muOracle, bind_eq, pure_eq,
    ev_bind, ev_bits, expect_bits, ev_pure, ite_true, sets_eq]
  rfl

variable {C H} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

theorem drawA_point (hs : Spread C K H) (hb : b ≤ 2 ^ 50) (mu) {sets : List (List (Nat × Nat))}
    (h : sets.flatten.length ≤ b) (i : Nat) (T) : (drawA C H mu sets).expect (fun ω => ind ((trs ω.2)[i]? = some T)) ≤
      1.01 * K / (2 ^ C.P.lam * 2 ^ 128 * 2 ^ 128) := by
  have hb' : (b : Rat) ≤ 2 ^ 50 := by exact_mod_cast hb
  have k0 : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have p0 : (0 : Rat) ≤ 1 / (2 ^ 128 - b) := Rat.le_of_lt (one_div_pos (by grind))
  have p1 : (0 : Rat) ≤ 1 / 2 ^ C.P.lam := Rat.le_of_lt (one_div_pos k0)
  simp only [drawA, expect_bind, expect_pure, expect_bits]
  refine Rat.le_trans (avg_mono fun p => drawCs_point (by omega) _ _ h i T)
    (Rat.le_trans (b := K / 2 ^ 128 * (1 / 2 ^ C.P.lam) * (1 / (2 ^ 128 - b))) ?_ ?_)
  · rw [avg_mul_right, avg_mul_right]
    refine mul_le_r (mul_le_r ?_ p1) p0
    by_cases e : ∃ p, (ins (ivOf C H p mu) sets.flatten)[i]? = some T.2.1
    · obtain ⟨p, e⟩ := e
      refine Rat.le_trans (avg_mono fun p' => ind_mono fun e' => ?_) (hs mu (ivOf C H p mu))
      simp only [ins, List.getElem?_map] at e e'
      cases g : sets.flatten[i]? with
      | none => simp [g] at e
      | some tj =>
        simp only [g, Option.map_some, Option.some.injEq] at e e'
        exact Link.ivAdd_left_inj (e'.trans e.symm)
    · refine Rat.le_trans (avg_le fun p => Std.le_of_eq (ind_false fun k => e ⟨p, k⟩)) ?_
      exact Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (hs mu 0)
  · have h1 := inv_anti (a := 2 ^ 128 / 1.01) (b := 2 ^ 128 - b) (by grind) (by grind)
    have h2 := mul_le_l h1 (mul_nn (cast_nn K) (Rat.le_of_lt (Rat.inv_pos.2 k0)))
    simp only [Rat.div_def, Rat.inv_mul_rev] at h2 ⊢
    grind

noncomputable abbrev resP (B : C.QAdv C.MuSig d Bool) : Cont C.P.lam 128 d :=
  fun E ψ => runC H (hRes C H) Cipher.answer Cipher.answer B E ψ Kb

theorem resP_QF (B : C.QAdv C.MuSig d Bool) (E) : QF (resP (H := H) B E) := runC_QF Kb_QF B E

theorem real_near (B : C.QAdv C.MuSig d Bool) (E) : Lip (realC (H := H) B E) := fun t ψ χ => by
  have e (ψ) : realC (H := H) B E ψ = ((B.given E).lift (C.muReal E)).run H ψ b2r :=
    (run_lift (S := C.MuSig) H (C.muReal E) E B ψ _).symm
  simp only [e]; exact run_close ..

theorem walk {Q : Rel C.P.lam 128 d} {ρ : Nat} (S : Steps b ρ (1.01 * K) Q) (hs : Spread C K H) (hb : b ≤ 2 ^ 50)
    (B : C.QAdv C.MuSig d Bool) : ∀ (p c qs : Nat) (R : Rec C.P.lam 128), B.Calls p c → B.Asks C.isNew qs →
      B.Asks (C.longNew b) 0 → R.length + c + qs * b ≤ ρ → Q qs p R (realC (H := H) B) (resP (H := H) B) := by
  induction B with
  | pure a => exact fun p c qs R _ _ _ _ => S.refl _ _ _ fun E => (Kb_QF a ()).nonneg
  | unif m k ih => exact fun p c qs R h1 h2 h3 h4 => S.avg fun i => ih i p c qs R ⟨h1.1 i, h1.2 i⟩ (h2 i) (h3 i) h4
  | gate U hU k ih => exact fun p c qs R h1 h2 h3 h4 => S.map (g := applyGate U) (ih p c qs R h1 h2 h3 h4) hU (gate_short hU)
  | measure f k ih =>
    exact fun p c qs R h1 h2 h3 h4 => S.cut (ih true p c qs R ⟨h1.1 _, h1.2 _⟩ (h2 _) (h3 _) h4)
      (ih false p c qs R ⟨h1.1 _, h1.2 _⟩ (h2 _) (h3 _) h4) f
  | qquery x put hk k ih =>
    intro p c qs R h1 h2 h3 h4
    simp only [QProg.Calls, QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false,
      ite_false] at h1 h2 h3
    exact S.map (g := fun ψ w => ψ (put (H (x w)) w)) (ih p c qs R h1 h2 h3 h4)
      (fun ψ => Std.le_of_eq (qnorm_put hk H ψ)) fun ψ χ => Std.le_of_eq (qnorm_put hk H (qsub ψ χ))
  | query q k ih =>
    intro p c qs R h1 h2 h3 h4
    cases q with
    | super u =>
      obtain ⟨⟨p1, h1⟩, h1'⟩ : (1 ≤ p ∧ ∀ r, _) ∧ ∀ r, _ := h1
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      exact S.super (ih () p c qs R ⟨h1 _, h1' _⟩ (h2 _) (h3 _) h4) u
    | call z =>
      obtain ⟨h1, c1, h1'⟩ : (∀ r, _) ∧ 1 ≤ c ∧ ∀ r, _ := h1
      exact S.one z (F := fun r => realC (k r)) (G := fun r => resP (k r))
        (fun r E => QF.zero (real_QF _ E)) (fun r E => QF.zero (resP_QF _ E)) fun r =>
          ih r p (c - 1) qs _ ⟨h1 _, h1' _⟩ (h2 _) (h3 _) (by simp only [List.length_cons]; omega)
    | ask q =>
      obtain ⟨h1, h1'⟩ : (∀ r, _) ∧ ∀ r, _ := h1
      cases q with
      | ro x => exact ih (H x) p c qs R ⟨h1 _, h1' _⟩ (h2 _) (h3 _) h4
      | new mu sets =>
        obtain ⟨q1, h2⟩ : 1 ≤ qs ∧ ∀ r, _ := h2
        obtain ⟨j, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by omega⟩
        have hl : sets.flatten.length ≤ b := by
          refine Nat.le_of_not_lt fun g => ?_
          simp [QProg.Asks, QProg.AtMost, longNew, -List.length_flatten, g] at h3
        have h3' : ∀ r, QProg.Asks (k r) (C.longNew b) 0 := by
          simpa [QProg.Asks, QProg.AtMost, longNew, -List.length_flatten, Nat.not_lt.2 hl] using h3
        rw [Nat.succ_mul] at h4
        have len : All (fun ω => (trs ω.2).length = sets.flatten.length ∧
            (ω.2.map (·.2.1)).flatten.length = sets.flatten.length) (drawA C H mu sets) :=
          all_bind.2 (all_of_forall (fun _ => (drawCs_length _ sets).bind fun _ e => all_pure.2 e) _)
        have t := S.call (R := R) (drawA C H mu sets) (fun ω => trs ω.2) (j := j) (p := p)
          (F := fun ω E => realC (H := H) (k (ω.1, outs ω.2 E)) E) (G := fun ω E => resP (H := H) (k (ω.1, outs ω.2 E)) E)
          (fun ω E => ⟨real_QF _ E, real_near _ E⟩) (fun ω E => resP_QF _ E)
          (len.mono fun ω g => ⟨by omega,
            S.lists ω.2 (F := fun r => realC (k (ω.1, r))) (G := fun r => resP (k (ω.1, r)))
              (fun r E => QF.zero (real_QF _ E)) (fun r E => QF.zero (resP_QF _ E)) fun r R' g' =>
                ih (ω.1, r) p c j R' ⟨h1 _, h1' _⟩ (h2 _) (h3' _) (by have := g'.trans (congrArg (R.length + ·) g.2); omega)⟩)
          (by omega) (drawA_point hs hb mu hl)
        have f1 : realC (H := H) (.query (.ask (.new mu sets)) k) = fun E ψ => (drawA C H mu sets).expect fun ω =>
            realC (H := H) (k (ω.1, outs ω.2 E)) E ψ := by
          funext E ψ; exact real_eq C H mu sets E _
        have f2 : resP (H := H) (.query (.ask (.new mu sets)) k) = fun E ψ => (drawA C H mu sets).expect fun ω =>
            resP (H := H) (k (ω.1, outs ω.2 ((trs ω.2).foldl Cipher.swapIn E))) ((trs ω.2).foldl Cipher.swapIn E) ψ := by
          funext E ψ; simp only [resP, runC, hRes, drawA, expect_bind, expect_pure]
        rw [f1, f2]
        exact t

theorem consts (qs b K p c l : Nat) :
    qs * hit l 128 b (c + qs * b) (1.01 * K) = 2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ l ∧
    0 ≤ qs * (qs * (b * b * (1.01 * K)) * p * eps l 128) ∧
    qs * (qs * (b * b * (1.01 * K)) * p * eps l 128) ≤ 9 * (qs * b) ^ 2 * K * p / 2 ^ (l + 128) := by
  have i0 : (0 : Rat) ≤ (2 ^ l)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
  have d0 := mul_nn (mul_nn (mul_nn (mul_nn (mul_nn (mul_nn (cast_nn qs) (cast_nn b)) (cast_nn qs)) (cast_nn b))
    (cast_nn K)) (cast_nn p)) i0
  rw [show (2 : Rat) ^ (l + 128) = 2 ^ l * 2 ^ 128 by grind]
  simp only [hit, eps, Rat.div_def, Rat.inv_mul_rev]
  push_cast
  refine ⟨by grind, by grind, by grind⟩

theorem permA (h : Hyp C H B p c qs n b K) :
    let real := icm fun E => valF C H (C.muReal E) B E
    let res := icm (valS C H (hRes C H) B)
    let a := 2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam
    let rr : Rat := 9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)
    (∀ R ≥ 0, rr ≤ R * R → Close real res (R + a)) ∧ Tri real (res + a) 1 rr := by
  intro real res a rr
  have hK : (0 : Rat) ≤ 1.01 * K := by have := cast_nn K; grind
  have e1 : nn (fun _ : C.Ciph => qinit d) ≤ 1 := expect_le _ fun _ => qn_qinit
  obtain ⟨c1, c2, c3⟩ := consts qs b K p c C.P.lam
  have a0 : 0 ≤ a := by rw [show a = _ from c1.symm]; exact mul_nn (cast_nn _) (hit_nn hK)
  have rr0 : 0 ≤ rr := Rat.le_trans c2 c3
  constructor
  · intro R hR hrr
    have key (t : Rat) (ht : 0 < t) : real ≤ res + 1 / (4 * t) * rr + t + a ∧ res ≤ real + 1 / (4 * t) * rr + t + a := by
      have w0 := one_div_pos (t := 4 * t) (by grind)
      have w1 : 1 / (4 * t) * (4 * t) = 1 := Rat.div_mul_cancel (by grind)
      generalize 1 / (4 * t) = w at *
      have u0 : (0 : Rat) < (max qs 1 : Nat) := Rat.natCast_pos.2 (by omega)
      have u1 := one_div_pos u0
      have u2 : 1 / ((max qs 1 : Nat) : Rat) * (max qs 1 : Nat) = 1 := Rat.div_mul_cancel (by grind)
      have := walk (steps_lin (ρ := c + qs * b) hK (v := w * (max qs 1 : Nat)) (t := t * (1 / (max qs 1 : Nat)))
        (Rat.mul_pos w0 u0) (Rat.mul_pos ht u1) (by grind)) h.spread h.b_le B p c qs [] h.calls h.new h.short (by simp)
      have A1 : qs * (hit C.P.lam 128 b (c + qs * b) (1.01 * K) + t * (1 / (max qs 1 : Nat))) +
          qs * (w * (max qs 1 : Nat) * (b * b * (1.01 * K))) * p * eps C.P.lam 128 ≤ w * rr + t + a := by
        have r1 := mul_le_l c3 (Rat.le_of_lt w0)
        by_cases z : qs = 0
        · subst z
          have := mul_nn (Rat.le_of_lt w0) rr0
          rw [show ((0 : Nat) : Rat) = 0 from rfl]
          simp only [Rat.zero_mul, Rat.add_zero]; grind
        · rw [show max qs 1 = qs by omega] at *
          rw [Rat.mul_add, c1]
          have e2 : qs * (t * (1 / (qs : Rat))) = t * (1 / (qs : Rat) * qs) := by grind
          have e3 : qs * (w * qs * (b * b * (1.01 * K))) * p * eps C.P.lam 128 =
            w * (qs * (qs * (b * b * (1.01 * K)) * p * eps C.P.lam 128)) := by grind
          rw [e2, u2, e3]
          change a + _ + _ ≤ _
          change _ ≤ w * rr at r1
          generalize w * (qs * (qs * (b * b * (1.01 * K)) * p * eps C.P.lam 128)) = o at *
          grind
      have l1 := this.1 fun _ => qinit d
      have l2 := this.2 fun _ => qinit d
      rw [pot_const] at l1 l2
      have A0 : 0 ≤ w * rr + t + a := by have := mul_nn (Rat.le_of_lt w0) rr0; grind
      have b1 := Rat.le_trans (mul_le_r A1 (MuA.nn_nonneg fun _ : C.Ciph => qinit d)) (mul_le_l e1 A0)
      change real ≤ res + _ + _ at l1
      change res ≤ real + _ + _ at l2
      constructor <;> grind
    exact ⟨best hR hrr fun t ht => (key t ht).1, best hR hrr fun t ht => (key t ht).2⟩
  · have t := walk (steps_good (ρ := c + qs * b) hK) h.spread h.b_le B p c qs [] h.calls h.new h.short (by simp)
      fun _ => qinit d
    rw [pot_const, c1] at t
    have b1 := mul_le_l e1 a0
    have b2 := mul_le_l e1 c2
    exact tri_weak t (by change res + a * _ ≤ _; grind) (by grind)

end Faest.QI.Perm
