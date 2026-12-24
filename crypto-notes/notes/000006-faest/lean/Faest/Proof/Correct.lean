import Faest.Proof.QS
import Faest.Proof.TreeLeaves
import Faest.Proof.VoleT3
import Faest.Proof.ProbWP
/-! Correctness: an honest signature verifies. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem evalIn_gates {m : Nat} {c : Cache m} {α β : Type} (f : Nat → α → Prog (RO m) β) (g : α → α)
    (γ : Nat → Bool) (L : List α) (n : Nat) {hs : List (β × β)}
    (h : evalIn c (mapList (fun le : α × Nat => (f le.2 le.1).bind fun h0 =>
      (f le.2 (g le.1)).bind fun h1 => .pure (h0, h1)) (L.zipIdx n)) = some hs) :
    evalIn c (mapList (fun le : α × Nat => f le.2 le.1)
        (((L.zipIdx n).map fun (l, e) => if γ e then g l else l).zipIdx n))
      = some ((hs.zipIdx n).map fun (p, e) => if γ e then p.2 else p.1) := by
  induction L generalizing n hs with
  | nil => simp only [List.zipIdx_nil, mapList, evalIn_pure, Option.some.injEq] at h; subst h; rfl
  | cons l L ih =>
    simp only [List.zipIdx_cons, mapList, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at h
    obtain ⟨p, ⟨h0, e0, h1, e1, rfl⟩, hs', e', rfl⟩ := h
    simp only [List.zipIdx_cons, List.map_cons, mapList, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq]
    refine ⟨_, ?_, _, ih (n + 1) e', rfl⟩
    split <;> assumption

theorem evalIn_mapList_length {m : Nat} {c : Cache m} {α β : Type} {f : α → Prog (RO m) β} {l : List α}
    {bs : List β} (h : evalIn c (mapList f l) = some bs) : bs.length = l.length := by
  have := congrArg List.length (evalIn_mapList.1 h); simpa using this.symm

theorem evalIn_grind {c : Cache C.P.M} {ch2 : C.Ch2} {a : List C.K} {fuel ctr : Nat} {ch3 ct}
    (h : evalIn c (C.grind ch2 a fuel ctr) = some (some (ch3, ct))) :
    C.admissible ch3 = true ∧ evalIn c (C.hash .H23 (C.z3 ch2 a ct) C.P.lam) = some ch3 := by
  induction fuel generalizing ctr with
  | zero => simp [grind] at h
  | succ fuel ih =>
    rw [grind, evalIn_bind_eq_some] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · next ha =>
      simp only [evalIn_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, hx⟩
    · exact ih h

/-- If the signer's run is recorded in `c`, so is an accepting run of the verifier. -/
theorem sign_verify_of (hP : ParamsOK C.P) (hT : C.TablesOK) {top} (hcs : C.CSComplete top) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    {c : Cache C.P.M} {msg : Bits} {rho : C.Key} {σ : Signature C.P}
    (h : evalIn c (C.sign k pk msg rho) = some (some σ)) :
    evalIn c (C.verify pk msg σ) = some true := by
  unfold sign at h
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at h
  obtain ⟨mu, hmu, t, -, iv, hiv, uh, huh, com, hcom, hs, hhs, ch1, h1, ch2, h2, g, hg, h⟩ := h
  generalize t.extractLsb' 0 C.P.lam = r at *
  generalize t.extractLsb' C.P.lam 128 = ivpre at *
  generalize C.prg r iv (2 ^ 31 - 1) (10 * C.P.w) = uhi at *
  match g, hg, h with
  | none, _, h => simp at h
  | some (ch3, ctr), hg, h =>
  obtain ⟨hadm, h3⟩ := evalIn_grind hg
  obtain ⟨hgr, hlen⟩ := (admissible_iff hP ch3).1 hadm
  simp only [evalIn_pure, Option.some.injEq] at h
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
      rw [← h, vector_ofFn_getD _ _ hi, leaves_getD_getD uh iv _ hi (idx_lt δ i)]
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
  have hmask := T3_masks hP hRs uhi δ hT (hs.map (·.1)) (hs.map (·.2))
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
  have ea : σ.a = tail6 (C.owfProve pk (C.ext pk.x k) (C.liftRows (C.signerPre R uhi).Y)
      (C.signerPre R uhi).ubar (C.maskShares (C.signerPre R uhi).Y (C.gateRow (hs.map (·.1)))) ch2) := by
    rw [← h]
  unfold verify reconstruct
  simp only [bind_eq, pure_eq, evalIn_bind, e3, hδ, eiv, hmu, hiv, huh, hgr, hop, hoc, ec, hY, hcom, hgate,
    Option.bind_some, Bool.not_true, Bool.false_eq_true, ite_false, evalIn_pure, ecm, h1, eut, ed, ea, ectr]
  rw [dTilde_complete ch1 _ hQ hq, h2, Option.bind_some, qs_complete_of hcs hk hQ hq, ← toList_eq_cons_tail6,
    h3]
  simp

theorem sign_verify (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    {c : Cache C.P.M} {msg : Bits} {rho : C.Key} {σ : Signature C.P}
    (h : evalIn c (C.sign k pk msg rho) = some (some σ)) :
    evalIn c (C.verify pk msg σ) = some true :=
  let ⟨_, hcs⟩ := hC.cs
  sign_verify_of hC.params hC.tables hcs.toComplete hk h

theorem noCoin_grind (ch2 : C.Ch2) (a : List C.K) (fuel ctr : Nat) : NoCoin (C.grind ch2 a fuel ctr) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [grind]
    refine NoCoin.bind (fun _ => trivial) fun _ => ?_
    split
    · trivial
    · exact ih _

theorem noCoin_sign (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) : NoCoin (C.sign k pk msg rho) := by
  have hh : ∀ t inp n, NoCoin (C.hash t inp n) := fun _ _ _ _ => trivial
  unfold sign
  refine (hh _ _ _).bind fun _ => (hh _ _ _).bind fun _ => (hh _ _ _).bind fun _ =>
    NoCoin.bind ?_ fun _ => NoCoin.bind ?_ fun _ => NoCoin.bind ?_ fun _ => (hh _ _ _).bind fun _ =>
    (hh _ _ _).bind fun _ => (noCoin_grind _ _ _ _).bind fun g => ?_
  · unfold uhash; split
    · trivial
    · exact hh _ _ _
  · exact (noCoin_mapList (fun _ => hh _ _ _) _).bind fun _ => hh _ _ _
  · refine noCoin_mapList (fun _ => ?_) _
    exact fun _ _ => trivial
  · match g with
    | none => trivial
    | some (_, _) => trivial

/-- From any cache, a produced signature is accepted and verification samples nothing new. -/
theorem sign_then_verify (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    (msg : Bits) (rho : C.Key) (c : Cache C.P.M) :
    All (fun r => ∀ σ, r.1 = some σ → evalIn r.2 (C.verify pk msg σ) = some true)
      (Faest.run (C.sign k pk msg rho) c) :=
  (run_evalIn (noCoin_sign k pk msg rho) c).mono fun _ hr _ e => sign_verify hC hk (e ▸ hr)

end Ctx
end Faest
