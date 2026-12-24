import Faest.Proof.G2SimW
import Faest.Proof.VoleT3
import Faest.Proof.QSSim
/-! The signer's transcript with uniform hidden values is the simulator's transcript. -/
namespace Faest
open Prog
namespace Ctx
variable (C : Ctx)

/-- The pairs `(h⁰_e, h¹_e)` of `treeBody` from the known hashes `h` and the fresh bits `zs`. -/
def gatePairs (δ : C.Chal) (l : List (C.Key × Nat)) (h zs : List (BitVec 10)) :
    List (BitVec 10 × BitVec 10) :=
  List.zipWith (fun (xb : (C.Key × Nat) × BitVec 10) z =>
    if (C.gamma δ).getLsbD xb.1.2 then (z, xb.2) else (xb.2, z)) (l.zip h) zs

/-- The transcript output by `simBody`. -/
def simT (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (ivpre iv : BitVec 128) (com : C.Mu)
    (coms : Vector C.Com C.P.tau) (nodes : List C.Key) (R : List (List C.Stream))
    (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (cmult : Vector (BitVec C.P.nmult) 10)
    (x : BitVec C.P.ell × Vector C.K 6 × Vector C.K 4) (h : List (BitVec 10)) : Transcript C :=
  let Y := C.verifierCols δ c R
  let rc : Recon C := ⟨com, C.liftRows Y, C.verifierMasks δ cmult Y h, C.labels Y⟩
  { ivpre := ivpre, iv := iv, com := com, c := c, cmult := cmult, ut := x.2.2
    vt := C.dTilde ch1 rc (C.delta δ) x.2.2, d := x.1
    a0 := C.owfVerify pk x.1 rc.Q rc.qbar ch2 (C.delta δ) x.2.1, a := x.2.1
    coms := coms, nodes := nodes, labels := rc.labels }

/-- The transcript output by `treeBody`. -/
def treeT (k : C.Key) (pk : PK C.P) (ch1 : C.Ch1) (ch2 : C.Ch2) (ivpre iv : BitVec 128) (com : C.Mu)
    (coms : Vector C.Com C.P.tau) (nodes : List C.Key) (pre : Pre C) (known : List C.Key)
    (hs : List (BitVec 10 × BitVec 10)) : Transcript C :=
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V pre.ubar vbar ch2
  { ivpre := ivpre, iv := iv, com := com, c := pre.c
    cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
    ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar, vt := C.voleHash ch1 V vbar
    d := w ^^^ pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
    coms := coms, nodes := nodes, labels := known }

variable {C}

theorem gatePairs_getD (δ : C.Chal) {lab : List C.Key} {h zs : List (BitVec 10)} {e : Nat}
    (h1 : e < lab.length) (h2 : e < h.length) (h3 : e < zs.length) :
    ((C.gatePairs δ lab.zipIdx h zs).map (·.1)).getD e 0
        = (if (C.gamma δ).getLsbD e then zs.getD e 0 else h.getD e 0) ∧
    ((C.gatePairs δ lab.zipIdx h zs).map (·.2)).getD e 0
        = (if (C.gamma δ).getLsbD e then h.getD e 0 else zs.getD e 0) := by
  have hl : e < (C.gatePairs δ lab.zipIdx h zs).length := by
    simp only [gatePairs, List.length_zipWith, List.length_zip, List.length_zipIdx]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.map_some, Option.getD_some]
  simp only [gatePairs, List.getElem_zipWith, List.getElem_zip, List.getElem_zipIdx, Nat.zero_add]
  split <;> simp

/-- The fresh bits make `c_mult` uniform. -/
theorem cmult_reg (δ : C.Chal) (ubar : Vector C.K 10) {lab : List C.Key} {h : List (BitVec 10)} {n : Nat}
    (hn : n = C.P.nmult) (h1 : lab.length = C.P.nmult) (h2 : h.length = C.P.nmult) :
    Reg fun zs : Vector (BitVec 10) n =>
      C.cmultOf ubar ((C.gatePairs δ lab.zipIdx h zs.toList).map (·.1))
        ((C.gatePairs δ lab.zipIdx h zs.toList).map (·.2)) := by
  subst hn
  refine Reg.of_inj_card (by rw [card_vector, card_vector, card_bitVec, card_bitVec, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]) fun a b e => ?_
  apply Vector.ext; intro i hi
  apply bv_ext; intro m hm
  have := congrArg (fun v : Vector (BitVec C.P.nmult) 10 => (v[m]).getLsbD i) e
  have ga := gatePairs_getD δ (lab := lab) (h := h) (zs := a.toList) (e := i) (by omega) (by omega) (by simpa)
  have gb := gatePairs_getD δ (lab := lab) (h := h) (zs := b.toList) (e := i) (by omega) (by omega) (by simpa)
  simp only [cmultOf, Vector.getElem_ofFn, BitVec.getLsbD_xor, getLsbD_gateRow _ _ hi, ga.1, ga.2,
    gb.1, gb.2] at this
  have ea : a.toList.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have eb : b.toList.getD i 0 = b[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [ea, eb] at this
  revert this
  generalize BitVec.getLsbD (bvOfFn _ _) i = t
  cases (C.gamma δ).getLsbD i <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    generalize (a[i]).getLsbD m = x <;> generalize (b[i]).getLsbD m = y <;>
    generalize (h.getD i 0).getLsbD m = z <;> cases x <;> cases y <;> cases z <;> cases t <;> simp

theorem treeT_eq_simT (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true)
    (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (ivpre iv : BitVec 128) (com : C.Mu)
    (coms : Vector C.Com C.P.tau) (nodes : List C.Key) {R : List (List C.Stream)} (hR : C.Shape R)
    (uhi : BitVec (10 * C.P.w)) (hs : List (BitVec 10 × BitVec 10)) (h : List (BitVec 10))
    (hh : ∀ e, e < C.P.nmult → h.getD e 0 =
      if (C.gamma δ).getLsbD e then (hs.map (·.2)).getD e 0 else (hs.map (·.1)).getD e 0) :
    let pre := C.signerPre R uhi
    let Y := C.verifierCols δ pre.c R
    let cm := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
    C.treeT k pk ch1 ch2 ivpre iv com coms nodes pre (C.labels Y) hs =
      C.simT pk δ ch1 ch2 ivpre iv com coms nodes R pre.c cm
        (C.simMap pk (C.ext pk.x k) (C.liftRows Y) (C.verifierMasks δ cm Y h) (C.delta δ) ch1 ch2
          (pre.u, pre.ubar)) h := by
  intro pre Y cm
  obtain ⟨top, hcs⟩ := hC.cs
  have hV : C.liftRows pre.Y = C.vline (C.liftRows Y) (C.delta δ) (C.bitsToField pre.u) :=
    C.eq_vline_of fun i hi => by
      simp only [Y, pre]
      rw [T3_rows hC.params hR uhi δ, Vector.getElem_ofFn, bitsToField_getElem]
      simp only [Fin.getElem_fin]; grind
  have hv : C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
      = C.vline (C.verifierMasks δ cm Y h) (C.delta δ) pre.ubar :=
    C.eq_vline_of fun i hi => by
      simp only [Y, pre, cm]
      rw [T3_masks hC.params hR uhi δ hC.tables _ _ h hh, Vector.getElem_ofFn]
      simp only [Fin.getElem_fin]; grind
  simp only [treeT, simT, hV, hv]
  have e0 := simMap_a0 hcs hk (C.liftRows Y) (C.verifierMasks δ cm Y h) (C.delta δ) ch1 ch2 (pre.u, pre.ubar)
  have e1 := simMap_vt ch1 ⟨com, C.liftRows Y, C.verifierMasks δ cm Y h, C.labels Y⟩ (C.delta δ)
    (C.bitsToField pre.u) pre.ubar
  simp only at e0 e1
  rw [e0, e1]
  rfl

end Ctx
end Faest
