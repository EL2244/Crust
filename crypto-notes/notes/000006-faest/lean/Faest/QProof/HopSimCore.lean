import Faest.QProof.Games
import Faest.Proof.G2Sim
/-! Algebra for `hop_sim`: back substitution and the answers at hidden labels. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

theorem c2a {n : Nat} (x y : GF n) : x + y + x = y := by
  have := GF.add_self x; grind only
theorem c2b {n : Nat} (x a b y : GF n) : x + (a + (b + y)) + x + b + y = a := by
  have := GF.add_self x; have := GF.add_self b; have := GF.add_self y; grind only
theorem vec10_eta {α : Type} (m : Vector α 10) :
    #v[m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], m[9]] = m := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp
theorem last4 (ch1 : C.Ch1) (U : Vector C.K C.P.ell) (m : Vector C.K 10) (j : Nat) (hj : j < 4) :
    (C.voleHash ch1 U m)[j] + (C.voleHash ch1 U #v[m[0], m[1], m[2], m[3], m[4], m[5], 0, 0, 0, 0])[j]
      = m[6 + j] := by
  generalize hz : (#v[m[0], m[1], m[2], m[3], m[4], m[5], 0, 0, 0, 0] : Vector C.K 10) = z
  have h6 : 6 + j < 10 := by omega
  have z0 : z[6 + j]'h6 = 0 := by
    subst hz
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  have e := C.voleHash_last4 ch1 U (m := m) (m' := z) (fun i hi => by
    subst hz
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp) j hj
  rw [z0, GF.add_zero] at e
  rw [← e, ← GF.add_assoc, GF.add_self, GF.zero_add]

def solve (a : Vector C.K 6) (A : Vector C.K 7) (qb : Vector C.K 10) (Δ : C.K) (ut : Vector C.K 4)
    (hf : Vector C.K 10 → Vector C.K 4) : Vector C.K 10 :=
  let u5 := a[5] + A[6]
  let u4 := a[4] + A[5] + qb[5] + Δ * u5
  let u3 := a[3] + A[4] + qb[4] + Δ * u4
  let u2 := a[2] + A[3] + qb[3] + Δ * u3
  let u1 := a[1] + A[2] + qb[2] + Δ * u2
  let u0 := a[0] + A[1] + qb[1] + Δ * u1
  let h := hf #v[u0, u1, u2, u3, u4, u5, 0, 0, 0, 0]
  #v[u0, u1, u2, u3, u4, u5, ut[0] + h[0], ut[1] + h[1], ut[2] + h[2], ut[3] + h[3]]

theorem solve_eq {a : Vector C.K 6} {A : Vector C.K 7} {qb : Vector C.K 10} {Δ : C.K} {ut : Vector C.K 4}
    {hf : Vector C.K 10 → Vector C.K 4} {m : Vector C.K 10} (h5 : a[5] + A[6] = m[5])
    (h : ∀ j (hj : j < 5), a[j] + A[j + 1] + qb[j + 1] + Δ * m[j + 1] = m[j])
    (hl : ∀ j (hj : j < 4), ut[j] + (hf #v[m[0], m[1], m[2], m[3], m[4], m[5], 0, 0, 0, 0])[j] = m[6 + j]) :
    solve a A qb Δ ut hf = m := by
  have h4 := h 4 (by omega)
  have h3 := h 3 (by omega)
  have h2 := h 2 (by omega)
  have h1 := h 1 (by omega)
  have h0 := h 0 (by omega)
  have l0 := hl 0 (by omega)
  have l1 := hl 1 (by omega)
  have l2 := hl 2 (by omega)
  have l3 := hl 3 (by omega)
  simp only [Nat.reduceAdd] at h4 h3 h2 h1 h0 l0 l1 l2 l3
  simp only [solve, h5, h4, h3, h2, h1, h0, l0, l1, l2, l3]
  exact vec10_eta m

theorem unmask_simMap (pk : PK C.P) (w : BitVec C.P.ell) (rc : Recon C) (Δ : C.K) (ch1 : C.Ch1)
    (ch2 : C.Ch2) (p : BitVec C.P.ell × Vector C.K 10) (t : Transcript C)
    (hd : t.d = (C.simMap pk w rc.Q rc.qbar Δ ch1 ch2 p).1)
    (ha : t.a = (C.simMap pk w rc.Q rc.qbar Δ ch1 ch2 p).2.1)
    (hu : t.ut = (C.simMap pk w rc.Q rc.qbar Δ ch1 ch2 p).2.2) :
    C.unmask pk w rc Δ ch1 ch2 t = p.2 := by
  obtain ⟨u, m⟩ := p
  simp only [simMap] at hd ha hu
  have hw : w ^^^ t.d = u := by rw [hd, bv_xor_cancel_left]
  have hV : (Vector.ofFn fun i : Fin C.P.ell => rc.Q[i] + Δ * (C.bitsToField u)[i]) =
    C.vline rc.Q Δ (C.bitsToField u) := rfl
  obtain ⟨cf, hcf⟩ : ∃ cf, C.coefHash pk (C.vline rc.Q Δ (C.bitsToField u)) (C.bitsToField w) ch2 = cf :=
    ⟨_, rfl⟩
  have hA : ∀ j (hj : j < 7), (C.owfProve pk w (C.vline rc.Q Δ (C.bitsToField u)) (.replicate _ 0)
      (.replicate _ 0) ch2)[j] = cf j := fun j hj => by
    have z : ∀ i, (Vector.replicate 10 (0 : C.K)).getD i 0 = 0 := fun i => by
      by_cases h : i < 10
      · rw [vec_getD_eq _ _ h]; simp
      · simp [Vector.getD, Array.getD, h]
    rw [owfProve_getElem]; simp only [z, ite_self, GF.add_zero, hcf]
  have g : ∀ j (hj : j < 5), t.a[j] = cf (j + 1) + (m[j] + (rc.qbar[j + 1] + Δ * m[j + 1])) := fun j hj => by
    rw [ha, tail6_getElem, owfProve_getElem, ite_eq_right (by omega), ite_eq_right (by omega),
      vec_getD_eq _ _ (show j + 1 - 1 < 10 by omega), vec_getD_eq _ _ (show j + 1 < 10 by omega), vline_getElem, hcf]
    simp only [Nat.add_sub_cancel]
  have g5 : t.a[5] = cf 6 + m[5] := by
    rw [ha, tail6_getElem, owfProve_getElem, ite_eq_right (by omega), ite_eq_left rfl,
      vec_getD_eq _ _ (show 5 + 1 - 1 < 10 by omega), GF.add_zero, hcf]
  have e : C.unmask pk w rc Δ ch1 ch2 t = solve t.a (C.owfProve pk w (C.vline rc.Q Δ (C.bitsToField (w ^^^ t.d)))
      (.replicate _ 0) (.replicate _ 0) ch2) rc.qbar Δ t.ut (C.voleHash ch1 (C.bitsToField (w ^^^ t.d))) := by
    unfold unmask solve vline; rfl
  rw [e, hw]
  refine solve_eq ?_ (fun j hj => ?_) fun j hj => ?_
  · rw [hA, g5]; exact c2a _ _
  · rw [hA, g j hj]; exact c2b _ _ _ _
  · rw [hu]; exact last4 _ _ _ j hj

/-- The answers at all hidden labels. -/
def gv (C : Ctx) (ubar : Vector C.K 10) (hl : List (BitVec 10))
    (p : Vector (BitVec C.P.nmult) 10 × Vector C.Ans C.P.nmult) : Vector C.Ans C.P.nmult :=
  Vector.ofFn fun e => C.gateValue p.1 ubar (hl.getD e 0) (p.2.getD e 0) e

theorem gv_reg (ubar : Vector C.K 10) (hl : List (BitVec 10)) : Reg (C.gv ubar hl) := by
  haveI : Nonempty (Vector (BitVec C.P.nmult) 10) := ⟨Vector.replicate _ 0⟩
  haveI : Nonempty (Vector C.Ans C.P.nmult) := ⟨Vector.replicate _ 0⟩
  refine Reg.of_shift (fun y t => Vector.ofFn fun e => y[e] ^^^ t[e]) (fun y t t' h => ?_) fun t =>
    ⟨fun p => (Vector.ofFn fun m => p.1[m] ^^^ bvOfFn _ fun e => (t.getD e 0).getLsbD m,
      Vector.ofFn fun e => p.2[e] ^^^ t[e]), fun p q h => ?_, fun p => ?_⟩
  · apply Vector.ext; intro i hi
    simpa using congrArg (·[i]) h
  · simp only [Prod.mk.injEq] at h
    refine Prod.ext ?_ ?_ <;> apply Vector.ext <;> intro i hi
    · simpa using congrArg (·[i]) h.1
    · simpa using congrArg (·[i]) h.2
  · apply Vector.ext; intro e he
    apply bv_ext; intro m hm
    simp only [gv, gateValue, Vector.getElem_ofFn, Fin.getElem_fin, BitVec.getLsbD_xor, getLsbD_bvOfFn,
      hm, decide_true, Bool.true_and, vec_getD_eq _ _ he]
    by_cases h : m < 10
    · simp only [h, ite_true, vec_getD_eq _ _ h, Vector.getElem_ofFn, BitVec.getLsbD_xor, getLsbD_bvOfFn, he,
        decide_true, Bool.true_and, vec_getD_eq _ _ he]
      generalize (p.1[m]).getLsbD e = a
      generalize (t[e]).getLsbD m = b
      generalize (hl.getD e 0).getLsbD m = c
      generalize dot _ _ = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · simp only [h, ite_false]

/-- The low ten bits of each answer. -/
def lows (C : Ctx) (tail : Vector C.Ans C.P.nmult) : List (BitVec 10) := tail.toList.map (·.setWidth 10)

theorem lows_getD (tail : Vector C.Ans C.P.nmult) {e : Nat} (he : e < C.P.nmult) :
    (C.lows tail).getD e 0 = (tail[e]).setWidth 10 := by
  simp [lows, List.getD_eq_getElem?_getD, he]

theorem cmult_gv (δ : C.Chal) (ubar : Vector C.K 10) {lab : List C.Key} {hl : List (BitVec 10)}
    (h1 : lab.length = C.P.nmult) (h2 : hl.length = C.P.nmult)
    (p : Vector (BitVec C.P.nmult) 10 × Vector C.Ans C.P.nmult) :
    C.cmultOf ubar ((C.gatePairs δ lab.zipIdx hl (C.lows (C.gv ubar hl p))).map (·.1))
      ((C.gatePairs δ lab.zipIdx hl (C.lows (C.gv ubar hl p))).map (·.2)) = p.1 := by
  apply Vector.ext; intro m hm
  apply bv_ext; intro e he
  have g := gatePairs_getD δ (lab := lab) (h := hl) (zs := C.lows (C.gv ubar hl p)) (e := e)
    (by omega) (by omega) (by simp [lows, he])
  have hM : m < C.P.M := by unfold Params.M; omega
  have z : ((C.lows (C.gv ubar hl p)).getD e 0).getLsbD m =
      ((p.1[m]).getLsbD e ^^ (hl.getD e 0).getLsbD m ^^ dot (C.T.F.getD e 0) (ubar[m]).val) := by
    rw [lows_getD _ he]
    simp only [gv, gateValue, Vector.getElem_ofFn, BitVec.getLsbD_setWidth, getLsbD_bvOfFn, hm, hM,
      decide_true, Bool.true_and, ite_true, vec_getD_eq _ _ hm]
  simp only [cmultOf, Vector.getElem_ofFn, BitVec.getLsbD_xor, getLsbD_gateRow _ _ he, g.1, g.2,
    getLsbD_bvOfFn, he, decide_true, Bool.true_and, Fin.getElem_fin]
  cases (C.gamma δ).getLsbD e <;> simp only [ite_true, ite_false, Bool.false_eq_true, z] <;>
    generalize (p.1[m]).getLsbD e = a <;> generalize (hl.getD e 0).getLsbD m = c <;>
    generalize dot _ _ = d <;> cases a <;> cases c <;> cases d <;> rfl

end Ctx
end Faest
