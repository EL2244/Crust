import Potluck.Checks.Honest
import Faest.Proof.Correct
import Faest.Proof.Wire
/-! FAEST′ signatures verify. -/
namespace Faest.Checks
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

theorem addMu_twice (mu : C.Mu) (a : Vector C.K 6) : C.addMu mu (C.addMu mu a) = a :=
  Vector.ext fun j hj => match j, hj with
    | 0, _ => add_twice _ _
    | 1, _ => add_twice _ _
    | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem getD_coms (lv : List (List (C.Key × C.Com))) (i j : Nat) :
    ((lv.map (·.map (·.2))).getD i []).getD j 0 = ((lv.getD i []).getD j (0, 0)).2 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases lv[i]? with
  | none => rfl
  | some l => simp only [Option.map_some, Option.getD_some, List.getElem?_map]; cases l[j]? <;> rfl

theorem evalIn_search {c : Cache C.P.M} {ch2 : C.Ch2} {a : List C.K} {mu} {fuel ctr : Nat} {ch3 ct}
    (h : evalIn c (C.grind' ch2 a mu fuel ctr) = some (some (ch3, ct))) :
    C.admissible ch3 = true ∧ evalIn c (C.hash .H23 (C.z3' ch2 a mu ct) C.P.lam) = some ch3 := by
  induction fuel generalizing ctr with
  | zero => simp [grind'] at h
  | succ fuel ih =>
    rw [grind', evalIn_bind_eq_some] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · next ha =>
      simp only [evalIn_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, hx⟩
    · exact ih h

/-- If the signer's run is recorded in `c`, so is an accepting run of the verifier. -/
theorem finish_verify (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    {c : Cache C.P.M} {msg : Bits} {mu r ivpre p} {σ : Signature C.P}
    (hmu : evalIn c (C.digest pk msg) = some mu) (hp : evalIn c (C.preSign k pk r ivpre) = some p)
    (h : evalIn c (C.finish p mu) = some (some σ)) :
    evalIn c (C.verify' pk msg σ) = some true := by
  have hP := hC.params
  obtain ⟨top, hcs⟩ := hC.cs
  unfold preSign at hp
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at hp
  obtain ⟨lbl, hlbl, iv, hiv, uh, huh, com, hcom, hs, hhs, ch1, h1, ch2, h2, hp⟩ := hp
  unfold finish challenge at h
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at h
  obtain ⟨g, hg, h⟩ := h
  rcases g with _ | ⟨ch3, ctr⟩
  · simp at h
  obtain ⟨hadm, h3⟩ := evalIn_search hg
  clear hg
  subst hp
  dsimp only at h3
  generalize C.prg r iv (2 ^ 31 - 1) (10 * C.P.w) = uhi at *
  obtain ⟨hgr, hlen⟩ := (admissible_iff hP ch3).1 hadm
  simp only [evalIn_pure, Option.map_some, Option.some.injEq, assemble] at h
  generalize hδ : ch3.setWidth C.P.nD = δ at *
  have hRs : C.Shape (C.streams iv (C.leaves uh iv (C.fullKeys iv r))) := shaped_streams uh iv _
  generalize hR : C.streams iv (C.leaves uh iv (C.fullKeys iv r)) = R at *
  have hl : ((C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0).length = (C.revealed δ).length :=
    List.length_map _
  have hn : σ.nodes.toList.take (C.revealed δ).length
      = (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0 := by
    rw [← h, ← hl]; exact pad_take _ (by omega)
  have hop : C.openingOk δ σ.nodes.toList = true := by rw [← h]; exact openingOk_pad δ hl hlen
  have hoc : C.openedComs δ σ.coms (C.leaves uh iv (C.openedKeys iv δ σ.nodes.toList))
      = (C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)) :=
    openedComs_honest uh iv hP r δ hn fun i hi => by
      rw [← h, vector_ofFn_getD _ _ hi, getD_coms, leaves_getD_getD uh iv _ hi (idx_lt δ i)]
  have hY : C.verifierCols δ (C.signerPre R uhi).c
      (C.streams iv (C.leaves uh iv (C.openedKeys iv δ σ.nodes.toList)))
      = C.verifierCols δ (C.signerPre R uhi).c R :=
    verifierCols_congr δ _ (by rw [(shaped_streams uh iv _).1, hRs.1]) fun i j hi hj hne => by
      rw [(shaped_streams uh iv _).1] at hi
      rw [← hR]
      simp only [ent, streams_leaves, range_map_getD _ _ hi, range_map_getD _ _ hj,
        leafAt_honest uh iv hP r δ hn hi hj hne]
  have hgate := evalIn_gates (fun e l => C.h5 iv e l) (· ^^^ (C.signerPre R uhi).u.setWidth _)
    (C.gamma δ).getLsbD _ 0 hhs
  rw [← T3_labels' hP hRs uhi δ] at hgate
  have hsl : hs.length = C.P.nmult := by
    rw [evalIn_mapList_length hhs, List.length_zipIdx, labels_length]
  have hmask := T3_masks hP hRs uhi δ hC.tables (hs.map (·.1)) (hs.map (·.2))
    (hs.zipIdx.map fun (p, e) => if (C.gamma δ).getLsbD e then p.2 else p.1) fun e he => by
      have : e < hs.length := by omega
      simp [List.getD_eq_getElem?_getD, this]
  have hQ : ∀ i (hi : i < C.P.ell), (C.liftRows (C.verifierCols δ (C.signerPre R uhi).c R))[i]
      = (C.liftRows (C.signerPre R uhi).Y)[i] + C.delta δ * (C.bitsToField (C.signerPre R uhi).u)[i] :=
    fun i hi => by
      rw [T3_rows hP hRs, Vector.getElem_ofFn, bitsToField_getElem, GF.mul_comm]; rfl
  have hq := fun i (hi : i < 10) => congrArg (fun v : Vector C.K 10 => v[i]) hmask
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, GF.mul_comm _ (C.delta δ)] at hq
  have ec : σ.c = (C.signerPre R uhi).c := by rw [← h]
  have eiv : σ.ivpre = ivpre := by rw [← h]
  have e3 : σ.ch3 = ch3 := by rw [← h]
  have ectr : σ.ctr = ctr := by rw [← h]
  have ecm : σ.cmult = C.cmultOf (C.signerPre R uhi).ubar (hs.map (·.1)) (hs.map (·.2)) := by rw [← h]
  have eut : σ.ut = C.voleHash ch1 (C.bitsToField (C.signerPre R uhi).u) (C.signerPre R uhi).ubar := by
    rw [← h]
  have ed : σ.d = C.ext pk.x k ^^^ (C.signerPre R uhi).u := by rw [← h]
  have ea : C.addMu mu σ.a = tail6 (C.owfProve pk (C.ext pk.x k) (C.liftRows (C.signerPre R uhi).Y)
      (C.signerPre R uhi).ubar (C.maskShares (C.signerPre R uhi).Y (C.gateRow (hs.map (·.1)))) ch2) := by
    rw [← h]; exact addMu_twice _ _
  unfold verify' reconstruct
  simp only [bind_eq, pure_eq, evalIn_bind, e3, hδ, eiv, hmu, hlbl, hiv, huh, hgr, hop, hoc, ec, hY, hcom, hgate,
    Option.bind_some, Bool.not_true, Bool.false_eq_true, ite_false, evalIn_pure, ecm, h1, eut, ed, ea, ectr]
  rw [dTilde_complete ch1 _ hQ hq, h2, Option.bind_some, qs_complete hcs hk hQ hq, ← toList_eq_cons_tail6,
    h3]
  simp

theorem noCoin_pre (k : C.Key) (pk : PK C.P) (r ivpre) : NoCoin (C.preSign k pk r ivpre) := by
  unfold preSign
  refine (noCoin_h _ _ _).bind fun _ => (noCoin_h _ _ _).bind fun _ =>
    NoCoin.bind ?_ fun _ => NoCoin.bind ?_ fun _ => NoCoin.bind ?_ fun _ => (noCoin_h _ _ _).bind fun _ =>
    (noCoin_h _ _ _).bind fun _ => trivial
  · unfold uhash; split
    · trivial
    · exact noCoin_h _ _ _
  · exact (noCoin_mapList (fun _ => noCoin_h _ _ _) _).bind fun _ => noCoin_h _ _ _
  · refine noCoin_mapList (fun _ => ?_) _
    exact fun _ _ => trivial

theorem noCoin_fin (p : Presig C) (mu) : NoCoin (C.finish p mu) := by
  unfold finish; rw [bind_eq]; exact (noCoin_chal _ _ _).bind fun _ => noCoin_pure _

/-- From any cache, whatever `p` returns is accepted. -/
def Signs (pk : PK C.P) (msg : Bits) (p : Prog C.O (Option (Signature C.P))) : Prop :=
  ∀ c, All (fun r => ∀ σ, r.1 = some σ → evalIn r.2 (C.verifyBits' pk msg σ.toBits) = some true) (Faest.run p c)

theorem verifyBits_toBits (pk : PK C.P) (msg) (σ : Signature C.P) :
    C.verifyBits' pk msg σ.toBits = C.verify' pk msg σ := by
  simp only [verifyBits', Signature.parse_toBits]

theorem signs_sign (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true) (msg rho) :
    Signs pk msg (C.sign' k pk msg rho) := fun c => by
  unfold sign'
  simp only [bind_eq]
  refine (run_evalIn ?_ c).mono fun r hr σ e => ?_
  · exact (noCoin_h _ _ _).bind fun _ => (noCoin_h _ _ _).bind fun _ => (noCoin_h _ _ _).bind fun _ =>
      (noCoin_pre _ _ _ _).bind fun _ => noCoin_fin _ _
  · simp only [e, evalIn_bind_eq_some] at hr
    obtain ⟨mu, hmu, _, -, _, -, p, hp, h⟩ := hr
    rw [verifyBits_toBits]; exact finish_verify hC hk hmu hp h

theorem signs_late (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true) (msg) :
    Signs pk msg (lateSign C k pk msg) := fun c => by
  unfold lateSign freshPresig
  simp only [bind_eq, bind_assoc']
  refine all_run_bind.2 (all_of_forall (fun _ => all_run_bind.2 (all_of_forall (fun _ => ?_) _)) _)
  refine (run_evalIn ?_ _).mono fun r hr σ e => ?_
  · exact (noCoin_pre _ _ _ _).bind fun _ => (noCoin_h _ _ _).bind fun _ => noCoin_fin _ _
  · simp only [e, evalIn_bind_eq_some] at hr
    obtain ⟨p, hp, mu, hmu, h⟩ := hr
    rw [verifyBits_toBits]; exact finish_verify hC hk hmu hp h

end Faest.Checks
