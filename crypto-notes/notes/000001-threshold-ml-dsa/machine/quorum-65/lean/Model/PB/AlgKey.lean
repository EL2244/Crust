import Model.PB.AlgVal
namespace E2E.PB.Alg
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
open Sig.Assemble (toq ofInts coef matVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo tab

theorem valP_cast (a : Int) : (((a : FP).val : Nat) : Int) = a % 16291530649 := Sig.ZP.val_intCast a
theorem valQ_cast (a : Int) : (((a : Fq).val : Nat) : Int) = a % 8380417 := Sig.ZP.val_intCast a
theorem fkey_short' {k : FKey} (h : fkey.Supp k) : Short k.s := by
  unfold fkey at h
  obtain ⟨s, hs, h⟩ := supp_bind h
  obtain ⟨sd, _, rfl⟩ := supp_map h
  exact PF.keyLaw_short hs
theorem polysQ_eq (s : Nat → Int) (l : Nat) : polysQ s l = toq (polys s l) :=
  Sig.NP.ext_coeff fun j hj => by
    rw [toq, Sig.NP.map_coeff, polys, polysQ, ofInts, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]
theorem move_key' (E : Env) (A : Mat) (a b : Sec) (ρ : Rho) (hA : E.xa ρ = A) (s : Nat → Int) (d d' : Vec) {tt : List Fq}
    (_ : tt.length = 1536) (h : ∀ u, u < 1536 → tt.getD u 0 = (form E a b (.tz ρ d')).q.getD u 0 + (tOf A s).getD u 0) :
    moveT A tt (dOf d) = moveT A (tOf A s) (shiftOf a.q d) := by
  subst hA
  unfold moveT
  refine tab_congr fun n hn => ?_
  have e : (form E a b (.tz ρ d')).q.getD n 0 = (abar (E.xa ρ) (polyQ a.q 0) (n / 256)).coeff (n % 256) := by
    simp only [form]; rw [tab_getD, if_pos hn]
  rw [h n hn, e, abar_congr _ (x := polyQ (shiftOf a.q d) 0) (y := polyQ (fun n => a.q n + dOf d n * 1) 0) (r := n / 256)
    (fun i hi => polyQ_congr fun j hj => by simp only [shiftOf]; rw [if_pos (by omega)]; grind) (by omega), polyQ_lc, abar_lc, cf_lc]
  grind
theorem move_zero' (A : Mat) (s : Nat → Int) {e : Nat → Fq} (h : ∀ n, n < 2816 → e n = 0) : moveT A (tOf A s) e = tOf A s := by
  unfold moveT
  refine Eq.trans (tab_congr (g' := fun n => (abar A (polysQ s) (n / 256)).coeff (n % 256)) fun n hn => ?_) rfl
  rw [abar_congr _ (x := polyQ e 0) (y := polyQ (fun n => e n + e n * (-1)) 0) (r := n / 256)
    (fun i hi => polyQ_congr fun j hj => by rw [h _ (by omega)]; grind) (by omega), polyQ_lc, abar_lc, cf_lc, tOf, tab_getD, if_pos hn]
  grind

theorem ell_half {p : Nat} [FermatPrime p] (hp : 256 < p) (C : List Id) (i : Id)
    (h : ∀ c ∈ C, c ≠ i ∧ (c.val < 128 ↔ i.val < 128)) : ell (placePt : Id → Zp p) C (placePt i) ≠ 0 := by
  refine lprod_ne_zero fun c hc => ?_
  have h1 : (placePt c : Zp p) ≠ 0 := placePt_ne hp c
  have h2 : (placePt i : Zp p) ≠ placePt c := fun e => by
    have := nat_inj (by omega) (by omega) e
    have a := h c hc
    exact a.1 (Fin.ext (by omega))
  generalize (placePt c : Zp p) = x at *
  generalize (placePt i : Zp p) = y at *
  intro e
  have : (y - x) * (-x)⁻¹ * (-x) = y - x := by
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (by grind)]; grind
  grind
theorem ell_ne' {R : Par} (hR : R.Ok) {i : Id} (hi : i ∈ (if R.kind = .reshare then R.N else R.S)) (hC : R.C i = false) :
    ell ptP R.cStore (ptP i) ≠ 0 ∧ ell ptQ R.cStore (ptQ i) ≠ 0 := by
  have h : ∀ c ∈ R.cStore, c ≠ i ∧ (c.val < 128 ↔ i.val < 128) := fun c hc => by
    unfold Par.cStore at hc
    by_cases k : R.kind = .reshare
    · rw [if_pos k] at hc hi
      simp only [Par.cNew, Par.cor, List.mem_filter, decide_eq_true_eq] at hc
      have := (hR.N_ok k).2.2.1 i hi
      exact ⟨fun e => by rw [e, hC] at hc; exact absurd hc.2 (by simp), by omega⟩
    · rw [if_neg k] at hc hi
      simp only [Par.cOld, Par.cor, List.mem_filter, decide_eq_true_eq] at hc
      have := hR.S_old i hi
      exact ⟨fun e => by rw [e, hC] at hc; exact absurd hc.2 (by simp), by omega⟩
  exact ⟨ell_half (by decide) _ _ h, ell_half (by decide) _ _ h⟩

theorem tOf_congr (A : Mat) {x y : Nat → Int} (h : ∀ n, n < 2816 → x n = y n) : tOf A x = tOf A y :=
  tab_congr fun n hn => by
    rw [abar_congr _ (x := polysQ x) (y := polysQ y) (r := n / 256) (fun i hi => polysQ_congr fun j hj => h _ (by omega)) (by omega)]
theorem E_askH (x : Bytes) (τ : Tb) (g : Y × Tb → Rat) : ((askH x).run (lazy (univ Y)) τ).E g = (lazy (univ Y) τ x).E g := by
  simp only [askH, run, E_bind, E_pure]

end E2E.PB.Alg
