import Honest.KCheck
import Honest.KForm
/-! Honest key generation. -/
namespace E2E.Hon
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Par.rounds Par.log
noncomputable section
theorem short_keyI (tr : Nat → Fin 3) : Short (LK.keyI tr) := fun n hn => by
  unfold LK.keyI
  rw [if_pos hn]
  have := (tr (2 * n)).isLt
  have := (tr (2 * n + 1)).isLt
  omega
theorem vals_out {zp : Nat → FP} {o : KeyOut FP} {a : Val → FP} (V : LK.Vals zp (fun x => a (keygenPlace x)) o) :
    let x := LK.keyI (LK.trOf zp (LK.bitOf zp fun x => a (keygenPlace x))); let g := PE.outKp o keygenPlace a
    (∀ n, n < 2816 → g n = (x n : FP)) ∧ (∀ m, m < 128 → g (2816 + m) = (((rowL.Gam x).coeff m : Int) : FP)) ∧
      g 4480 = testSum x 0 ∧ g 4481 = testSum x 1 := by
  intro x g
  refine ⟨fun n hn => ?_, fun m hm => ?_, ?_, ?_⟩
  · exact (if_pos hn).trans (V.key n hn)
  · refine ((if_neg (by omega)).trans (if_pos (by omega))).trans ?_
    rw [Nat.add_sub_cancel_left]; exact V.gam m hm
  · refine ((if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by omega))))).trans ?_
    rw [← PE.testSum_eq]; exact V.bit 0 (by omega)
  · refine ((if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by omega))))).trans ?_
    rw [← PE.testSum_eq]; exact V.bit 1 (by omega)

variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hk : R.kind = .keygen)
include h hk
theorem test_K (hr : ¬ RareK R A ω key sd) {r : Nat} (h22 : r < 22) : R.testKB (play R A ω key sd r).cs (comAt R A ω key sd r) := by
  by_cases c : r < 15
  · exact open_K A ω key sd h hk hr c
  · exact check_K A ω key sd h hk hr (by omega) h22
theorem passes_K (hr : ¬ RareK R A ω key sd) : Passes R A ω key sd := by
  intro r i hi hs
  haveI := PE.Plain.of_kg hk
  rw [stop_K hk] at hs
  dsimp only
  rw [tr_get R A ω key sd (Nat.lt_succ_self r) i]
  refine ⟨form_K A ω key sd h hk hs hi, fun L hL hm => own_K A ω key sd h hk hs hi L hL hm, ?_⟩
  rw [PE.test_plain, if_neg (by rw [hk]; decide)]
  exact test_K A ω key sd h hk hr hs
theorem struct_K (hr : ¬ RareK R A ω key sd) : PE.Struct R (stAt R A ω key sd 22) (play R A ω key sd 21).cs := by
  have k := PE.k_kg hk
  refine ⟨by rw [cs_len, k], fun j _ => ⟨_, rfl⟩, fun j _ => ?_, fun r hr' => ?_⟩
  · show (((play R A ω key sd 22).tr j).map (·.com)).take (R.k + 6) = _
    rw [tr_com, k]; exact cs_take R A ω key sd (by omega)
  · rw [k] at hr'
    rw [cs_take R A ω key sd (show r ≤ 21 by omega), cs_get R A ω key sd (show r < 21 by omega)]
    exact ⟨test_K A ω key sd h hk hr (by omega), word_K A ω key sd hk r, sum_len A ω key sd r⟩
omit h in
theorem outK_zp {cs cs' : List Common} (e : R.zp cs = R.zp cs') (s : Val → FP) (u : Val → Fq) : R.outK cs s u = R.outK cs' s u := by
  have _ := hk
  refine PE.Sec.ext' (fun n => ?_) fun n => rfl
  rw [PE.outK_p, PE.outK_p, e]; rfl
theorem shr_K : shr R A ω key sd = R.outAt ω (stAt R A ω key sd 22) (play R A ω key sd 21).cs := by
  haveI := PE.Plain.of_kg hk
  have k := PE.k_kg hk
  funext i
  have e : R.zp (play R A ω key sd 22).cs = R.zp (play R A ω key sd 21).cs := by
    rw [← PE.zp_take (R := R) (play R A ω key sd 22).cs, ← PE.zp_take (R := R) (play R A ω key sd 21).cs, k,
      cs_take R A ω key sd (show 15 ≤ 22 by omega), cs_take R A ω key sd (show 15 ≤ 21 by omega)]
  unfold shr Par.outAt
  dsimp only
  rw [viewAt_eq A ω key sd h, stop_K hk, tr_com]
  simp only [hk]
  exact outK_zp hk e _ _
end
end E2E.Hon
