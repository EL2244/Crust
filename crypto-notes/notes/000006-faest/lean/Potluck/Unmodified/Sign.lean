import Potluck.Spec.UnmodifiedDirect
import Potluck.Threshold.Exec
import Faest.Proof.Correct
import Faest.Proof.Wire
import Faest.Proof.SimInv
/-! The verifier recomputes what the box opens. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Ctx Thr
variable {C : Ctx} {α : Type}

theorem sign_eq (k pk msg rho) : C.sign k pk msg rho = (C.digest pk msg).bind fun mu =>
    (C.hash .H3 (C.zH3 pk.x k mu rho) _).bind fun t => (signWith C k pk mu t).bind fun o => .pure o.2 := by
  unfold sign signWith digest
  generalize 2 ^ 32 = fuel
  simp only [bind_eq, pure_eq, bind_assoc', pure_bind']
  iterate 9 (refine congrArg (Prog.bind _) (funext fun x => ?_))
  rcases x with _ | ⟨_, _⟩ <;> rfl

theorem head_tail (a : Vector C.K 7) : #v[a[0]] ++ tail6 a = a :=
  Vector.toList_inj.1 (by rw [Vector.toList_append]; exact (toList_eq_cons_tail6 a).symm)

@[irreducible] def cons7 (x : C.K) (a : Vector C.K 6) : Vector C.K 7 := #v[x] ++ a
theorem cons7_eq (x : C.K) (a : Vector C.K 6) : #v[x] ++ a = cons7 x a := by rw [cons7]
theorem cons7_tail (a : Vector C.K 7) : cons7 a[0] (tail6 a) = a := by rw [← cons7_eq, head_tail]

set_option maxHeartbeats 100000 in
theorem opened_cache (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    {c : Cache C.P.M} {mu t pa} {σ : Signature C.P} (hp : evalIn c (signWith C k pk mu t) = some (pa, some σ)) :
    evalIn c (recompute C pk mu σ) = some pa ∧
      ∀ msg, evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu → evalIn c (C.verify pk msg σ) = some true := by
  have hP := hC.params
  obtain ⟨top, hcs⟩ := hC.cs
  unfold signWith at hp
  generalize 2 ^ 32 = fuel at hp
  generalize t.extractLsb' 0 C.P.lam = r at hp
  generalize t.extractLsb' C.P.lam 128 = ivpre at hp
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨iv, hiv, uh, huh, com, hcom, hs, hhs, ch1, h1, ch2, h2, g, hg, hp, h⟩ := hp
  rcases g with _ | ⟨ch3, ctr⟩
  · cases h
  obtain ⟨hadm, h3⟩ := evalIn_grind hg
  clear hg
  subst hp
  generalize C.prg r iv (2 ^ 31 - 1) (10 * C.P.w) = uhi at *
  obtain ⟨hgr, hlen⟩ := (admissible_iff hP ch3).1 hadm
  simp only [Option.map_some, Option.some.injEq] at h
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
  have ea : σ.a = tail6 (C.owfProve pk (C.ext pk.x k) (C.liftRows (C.signerPre R uhi).Y)
      (C.signerPre R uhi).ubar (C.maskShares (C.signerPre R uhi).Y (C.gateRow (hs.map (·.1)))) ch2) := by
    rw [← h]
  refine ⟨?_, fun msg hmu => ?_⟩
  · simp only [recompute, cons7_eq]
    unfold reconstruct
    simp only [bind_eq, pure_eq, evalIn_bind, e3, hδ, eiv, hiv, huh, hoc, ec, hY, hcom, hgate,
      Option.bind_some, evalIn_pure, ecm, h1, eut, ed, ea]
    rewrite [dTilde_complete ch1 _ hQ hq, h2, Option.bind_some, qs_complete hcs hk hQ hq, cons7_tail]
    with_reducible rfl
  unfold verify reconstruct
  simp only [bind_eq, pure_eq, evalIn_bind, e3, hδ, eiv, hmu, hiv, huh, hgr, hop, hoc, ec, hY, hcom, hgate,
    Option.bind_some, Bool.not_true, Bool.false_eq_true, ite_false, evalIn_pure, ecm, h1, eut, ed, ea, ectr]
  rw [dTilde_complete ch1 _ hQ hq, h2, Option.bind_some, qs_complete hcs hk hQ hq, ← toList_eq_cons_tail6, h3]
  simp

theorem nc_hash (t x n) : NoCoin (C.hash t x n) := fun _ => trivial

theorem nc_signWith (k pk mu t) : NoCoin (signWith C k pk mu t) := by
  unfold signWith
  generalize 2 ^ 32 = fuel
  refine (nc_hash _ _ _).bind fun _ => NoCoin.bind ?_ fun _ => NoCoin.bind ?_ fun _ => NoCoin.bind ?_ fun _ =>
    (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ => (Ctx.noCoin_grind _ _ _ _).bind fun _ => trivial
  · unfold uhash; split
    · trivial
    · exact nc_hash _ _ _
  · exact (noCoin_mapList (fun _ => nc_hash _ _ _) _).bind fun _ => nc_hash _ _ _
  · refine noCoin_mapList (fun _ => ?_) _
    exact fun _ _ => trivial

theorem nc_verifyBits (pk msg σ) : NoCoin (C.verifyBits pk msg σ) := by
  unfold verifyBits; split
  · trivial
  · exact noCoin_verify' _ _ _

variable (H : Query → C.Ans)

def graph (l : List Query) : Cache C.P.M := l.map fun q => (q, H q)

theorem lookup_graph (l q) : (graph H l).lookup q = if q ∈ l then some (H q) else none := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [graph, List.map_cons, List.lookup_cons] at ih ⊢; grind

theorem to_graph {p : Prog C.O α} (h : NoCoin p) : ∃ l : List Query, ∀ l', l ⊆ l' → evalIn (graph H l') p = some (val H p) := by
  induction p with
  | pure a => exact ⟨[], fun _ _ => rfl⟩
  | unif n k ih => exact h.elim
  | query q k ih =>
    obtain ⟨l, hl⟩ := ih (H q) (h _)
    refine ⟨q :: l, fun l' hs => ?_⟩
    rw [evalIn, lookup_graph, ite_eq_left (hs List.mem_cons_self)]
    exact hl l' (List.subset_of_cons_subset hs)

theorem of_graph {p : Prog C.O α} {l a} (h : evalIn (graph H l) p = some a) (f) : ex H p f = f a := by
  induction p with
  | pure b => cases h; rfl
  | unif => cases h
  | query q k ih =>
    rw [evalIn, lookup_graph] at h
    split at h
    · exact ih (H q) h
    · cases h

theorem opened (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true) {msg t pa σ}
    (h : val H (signWith C k pk (val H (C.digest pk msg)) t) = (pa, some σ)) :
    (∀ f, ex H (replay C pk (val H (C.digest pk msg)) (some σ.toBits)) f = f (.ok (pa, some σ))) ∧
      ∀ f, ex H (C.verifyBits pk msg σ.toBits) f = f true := by
  obtain ⟨l, hl⟩ := to_graph H (nc_signWith k pk (val H (C.digest pk msg)) t)
  obtain ⟨l', hl'⟩ := to_graph H (noCoin_digest C pk msg)
  rw [h] at hl
  have := opened_cache hC hk (hl (l ++ l') (List.subset_append_left ..))
  refine ⟨fun f => ?_, fun f => ?_⟩
  · simp only [replay, bind_eq, pure_eq, Signature.read_toBits, ex_bind, ex_pure, of_graph H this.1]
  · simp only [verifyBits, Signature.parse_toBits]
    exact of_graph H (this.2 msg (hl' _ (List.subset_append_right ..))) f

end Faest.Unmodified
