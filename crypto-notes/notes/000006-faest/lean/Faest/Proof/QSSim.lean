import Faest.Proof.QS
import Faest.Proof.AvgEnum
/-! (iv) The simulation bijection. -/
namespace Faest
namespace Ctx
variable (C : Ctx)

/-- `x + Δ·y` -/
def vline {n : Nat} (x : Vector C.K n) (Δ : C.K) (y : Vector C.K n) : Vector C.K n :=
  Vector.ofFn fun i => x[i] + Δ * y[i]

theorem vline_getElem {n : Nat} (x : Vector C.K n) (Δ : C.K) (y : Vector C.K n) (i : Nat) (h : i < n) :
    (C.vline x Δ y)[i] = x[i] + Δ * y[i] := by simp [vline]

theorem vline_vline {n : Nat} (x : Vector C.K n) (Δ : C.K) (y : Vector C.K n) :
    C.vline (C.vline x Δ y) Δ y = x := by
  apply Vector.ext; intro i h
  rw [vline_getElem, vline_getElem, GF.add_assoc, GF.add_self, GF.add_zero]

/-- `Q = V + Δ U` pointwise gives `V = Q + Δ U`. -/
theorem eq_vline_of {n : Nat} {Q V U : Vector C.K n} {Δ : C.K}
    (h : ∀ i (hi : i < n), Q[i] = V[i] + Δ * U[i]) : V = C.vline Q Δ U := by
  apply Vector.ext; intro i hi
  rw [vline_getElem, h i hi, GF.add_assoc, GF.add_self, GF.add_zero]

/-- `(u, ū) ↦ (d, ã₁…ã₆, ũ)` for fixed verifier values. -/
def simMap (pk : PK C.P) (w : BitVec C.P.ell) (Q : Vector C.K C.P.ell) (qbar : Vector C.K 10) (Δ : C.K)
    (ch1 : C.Ch1) (ch2 : C.Ch2) (p : BitVec C.P.ell × Vector C.K 10) :
    BitVec C.P.ell × Vector C.K 6 × Vector C.K 4 :=
  (w ^^^ p.1,
   tail6 (C.owfProve pk w (C.vline Q Δ (C.bitsToField p.1)) p.2 (C.vline qbar Δ p.2) ch2),
   C.voleHash ch1 (C.bitsToField p.1) p.2)

theorem simMap_injective (pk : PK C.P) (w : BitVec C.P.ell) (Q : Vector C.K C.P.ell)
    (qbar : Vector C.K 10) (Δ : C.K) (ch1 : C.Ch1) (ch2 : C.Ch2) (p p' : BitVec C.P.ell × Vector C.K 10)
    (e : C.simMap pk w Q qbar Δ ch1 ch2 p = C.simMap pk w Q qbar Δ ch1 ch2 p') : p = p' := by
  obtain ⟨u, m⟩ := p
  obtain ⟨u', m'⟩ := p'
  simp only [simMap, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hu : u = u' := by
    have := congrArg (w ^^^ ·) e1
    simpa only [bv_xor_cancel_left] using this
  subst hu
  have g : ∀ j (hj : j < 6), _ := fun j hj => congrArg (fun v : Vector C.K 6 => v[j]) e2
  have g0 := g 0 (by omega)
  have g1 := g 1 (by omega)
  have g2 := g 2 (by omega)
  have g3 := g 3 (by omega)
  have g4 := g 4 (by omega)
  have g5 := g 5 (by omega)
  simp only [tail6_getElem, owfProve_getElem] at g0 g1 g2 g3 g4 g5
  simp [vec_getD_eq, vline_getElem] at g0 g1 g2 g3 g4 g5
  clear g e2
  have h5 : m[5] = m'[5] := by grind only
  have h4 : m[4] = m'[4] := by grind only
  have h3 : m[3] = m'[3] := by grind only
  have h2 : m[2] = m'[2] := by grind only
  have h1 : m[1] = m'[1] := by grind only
  have h0 : m[0] = m'[0] := by grind only
  rw [C.voleHash_mask_inj ch1 _ (fun i hi => by
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5) e3]

/-- The simulation map pushes uniform to uniform. -/
theorem avg_simMap (pk : PK C.P) (w : BitVec C.P.ell) (Q : Vector C.K C.P.ell)
    (qbar : Vector C.K 10) (Δ : C.K) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (g : BitVec C.P.ell × Vector C.K 6 × Vector C.K 4 → Rat) :
    avg (fun p => g (C.simMap pk w Q qbar Δ ch1 ch2 p)) = avg g :=
  avg_inj_card _ (by simp [← Nat.pow_add]) (C.simMap_injective pk w Q qbar Δ ch1 ch2) g

variable {C} {top : PK C.P → Vector C.K C.P.ell → Vector C.K C.P.ell → List C.K}

/-- `ã₀` of the signer is the verifier's value. -/
theorem simMap_a0 (hcs : C.CSOK top) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    (Q : Vector C.K C.P.ell) (qbar : Vector C.K 10) (Δ : C.K) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (p : BitVec C.P.ell × Vector C.K 10) :
    (C.owfProve pk (C.ext pk.x k) (C.vline Q Δ (C.bitsToField p.1)) p.2 (C.vline qbar Δ p.2) ch2)[0]
      = C.owfVerify pk (C.simMap pk (C.ext pk.x k) Q qbar Δ ch1 ch2 p).1 Q qbar ch2 Δ
          (C.simMap pk (C.ext pk.x k) Q qbar Δ ch1 ch2 p).2.1 :=
  (qs_complete hcs hk
    (fun i h => by rw [vline_getElem, GF.add_assoc, GF.add_self, GF.add_zero])
    (fun i h => by rw [vline_getElem, GF.add_assoc, GF.add_self, GF.add_zero]) ch2).symm

/-- `Ṽ` of the signer is the verifier's `D̃`. -/
theorem simMap_vt (ch1 : C.Ch1) (rc : Recon C) (Δ : C.K) (U : Vector C.K C.P.ell) (ubar : Vector C.K 10) :
    C.voleHash ch1 (C.vline rc.Q Δ U) (C.vline rc.qbar Δ ubar)
      = C.dTilde ch1 rc Δ (C.voleHash ch1 U ubar) :=
  (dTilde_complete ch1 rc
    (fun i h => by rw [vline_getElem, GF.add_assoc, GF.add_self, GF.add_zero])
    (fun i h => by rw [vline_getElem, GF.add_assoc, GF.add_self, GF.add_zero])).symm

end Ctx
end Faest
