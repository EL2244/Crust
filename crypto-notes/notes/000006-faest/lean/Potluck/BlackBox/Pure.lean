import Potluck.Spec.BlackBox
import Potluck.BlackBox.Mean
import Faest.Proof.Correct
import Faest.Proof.Wire
/-! FAEST′ under a fixed hash function. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single.Detach (Det det_pure det_mapList)
open Ctx
variable {C : Ctx} {α β : Type}

def Fixed (q : Query) : Prop := isRandom q.tag = false

theorem fixed_hash (t : Tag) (inp n) (h : isRandom t = false := by decide) : Det Fixed (C.hash t inp n) :=
  ⟨h, fun _ => trivial⟩
theorem fixed_label (pk) : Det Fixed (C.label pk) := fixed_hash .Hlbl _ _
theorem fixed_h5 (iv e l) : Det Fixed (C.h5 iv e l) := fixed_hash .H5 _ _
theorem fixed_uhash (iv) : Det Fixed (C.uhash iv) := by
  unfold Ctx.uhash; split
  · trivial
  · exact fixed_hash .H0 _ _
theorem fixed_hashComs (l) : Det Fixed (C.hashComs l) :=
  (det_mapList (fun _ => fixed_hash .H1 _ _) _).bind fun _ => fixed_hash .H1 _ _

theorem fixed_preSign (k pk r iv) : Det Fixed (C.preSign k pk r iv) := by
  unfold Ctx.preSign
  simp only [bind_eq, pure_eq]
  exact (fixed_label _).bind fun _ => (fixed_hash .H4 _ _).bind fun _ => (fixed_uhash _).bind fun _ =>
    (fixed_hashComs _).bind fun _ =>
    (det_mapList (fun _ => (fixed_h5 _ _ _).bind fun _ => (fixed_h5 _ _ _).bind fun _ => det_pure _) _).bind fun _ =>
    (fixed_hash .H21 _ _).bind fun _ => (fixed_hash .H22 _ _).bind fun _ => det_pure _

theorem fixed_reconstruct (iv uh δ coms nodes c cm) : Det Fixed (C.reconstruct iv uh δ coms nodes c cm) := by
  unfold Ctx.reconstruct
  simp only [bind_eq, pure_eq]
  exact (fixed_hashComs _).bind fun _ => (det_mapList (fun _ => fixed_h5 _ _ _) _).bind fun _ => det_pure _

theorem fixed_rebuild (pk σ) : Det Fixed (rebuild C pk σ) := by
  unfold rebuild
  simp only [bind_eq, pure_eq]
  exact (fixed_label _).bind fun _ => (fixed_hash .H4 _ _).bind fun _ => (fixed_uhash _).bind fun _ =>
    (fixed_reconstruct ..).bind fun _ => (fixed_hash .H21 _ _).bind fun _ => (fixed_hash .H22 _ _).bind fun _ => det_pure _

theorem mixed_fixed {m} (H : Hash m) {p : Prog (RO m) α} (h : Det Fixed p) : mixed H p = .pure (ev H p) := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact False.elim h
  | query q k ih =>
    have e : isRandom q.tag = false := h.1
    simp only [mixed, lift_query, e, Bool.false_eq_true, ite_false, pure_bind']
    exact ih _ (h.2 _)

abbrev Any {m} (p : Prog (RO m) α) : Prop := Det (fun _ => True) p
theorem any {m P} {p : Prog (RO m) α} (h : Det P p) : Any p := h.mono fun _ _ => trivial
theorem any_hash (t inp n) : Any (C.hash t inp n) := ⟨trivial, fun _ => trivial⟩
theorem any_challenge (ch2 a mu) : Any (C.challenge ch2 a mu) := by
  unfold challenge; exact any (Single.Detach.det_grind ..)
theorem any_parse (pk msg σ) : Any (parse C pk msg σ) := by
  simp only [parse, bind_eq, pure_eq]
  exact (any_hash ..).bind fun _ => (any (fixed_rebuild ..)).bind fun _ => det_pure _
theorem any_sign (k pk msg rho) : Any (C.sign' k pk msg rho) := by
  simp only [sign', bind_eq]
  exact (any_hash ..).bind fun _ => (any_hash ..).bind fun _ => (any_hash ..).bind fun _ =>
    (any (fixed_preSign ..)).bind fun _ => any (Single.Detach.det_finish ..)

/-! ### Encodings -/

theorem fieldA_point (ch2 a mu ctr) : fieldA C (point C ch2 a mu ctr) = a := by
  simp only [fieldA, point, z3', List.append_assoc, drop_toBits_append, chunks_bitsK]

theorem fieldCtr_point (ch2 a mu ctr) : fieldCtr C (point C ch2 a mu ctr) = ctr := by
  simp only [fieldCtr, point, z3']
  rw [List.drop_left' (by simp; omega), ofBits_toBits]

theorem point_inj {ch2 a mu ctr ch2' a' mu' ctr'} (h : point C ch2 a mu ctr = point C ch2' a' mu' ctr') :
    ch2 = ch2' ∧ a = a' ∧ mu = mu' ∧ ctr = ctr' := by
  have h := congrArg Query.inp h
  simp only [point, z3', List.append_assoc] at h
  obtain ⟨h1, h⟩ := toBits_append_inj h
  obtain ⟨h2, h⟩ := bitsK_vec_append_inj h
  obtain ⟨h3, h⟩ := toBits_append_inj h
  exact ⟨h1, h2, h3, toBits_injective h⟩

theorem addMu_addMu (mu : C.Mu) (a : Vector C.K 6) : C.addMu mu (C.addMu mu a) = a :=
  have two (x y : C.K) : x + y + y = x := by rw [GF.add_assoc, GF.add_self, GF.add_zero]
  Vector.ext fun j hj => match j, hj with
    | 0, _ => two _ _
    | 1, _ => two _ _
    | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem mask_mask (mu σ) : mask C mu (mask C mu σ) = σ := by simp only [mask, addMu_addMu]

/-- The signature of a presignature for a challenge and counter, without `μ`. -/
def bare (p : C.Presig) (x : C.Key × BitVec 32) : Signature C.P :=
  { C.assemble p.pub p.a 0 x.1 x.2 ((C.revealed (x.1.setWidth _)).map fun α => p.keys.getD α 0) with a := tail6 p.a }

theorem finish_eq (p : C.Presig) (mu) :
    C.finish p mu = (C.challenge p.pub.ch2 p.a mu).bind fun x => .pure (x.map fun x => mask C mu (bare p x)) := by
  simp only [finish, bind_eq, pure_eq]
  exact congrArg _ (funext fun _ => rfl)

/-! ### Verification and correctness -/

variable (H : Hash C.P.M)

def dig (pk : PK C.P) (msg : Bits) : C.Mu := (H ⟨.H20, C.z0 pk msg⟩).setWidth _
theorem ev_digest (pk msg) : ev H (C.digest pk msg) = dig H pk msg := rfl

/-- The verifier's last query, for an unmasked signature. -/
def last (pk : PK C.P) (mu : C.Mu) (σ : Signature C.P) : Query :=
  point C (ev H (rebuild C pk σ)).1.ch2 (ev H (rebuild C pk σ)).2 mu σ.ctr

def Shaped (σ : Signature C.P) : Prop := C.grindOk σ.ch3 = true ∧ C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true

theorem ev_verify (pk msg σ) : ev H (C.verify' pk msg σ) = true ↔
    Shaped σ ∧ (H (last H pk (dig H pk msg) (mask C (dig H pk msg) σ))).setWidth _ = σ.ch3 := by
  unfold verify' Shaped
  cases h1 : C.grindOk σ.ch3 <;> cases h2 : C.openingOk (σ.ch3.setWidth _) σ.nodes.toList <;>
    simp only [bind_eq, pure_eq, ev_bind, ev_pure, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      false_and, and_false, true_and]
  simp only [last, rebuild, mask, point, bind_eq, pure_eq, ev_bind, ev_pure, ev_digest, beq_iff_eq,
    Vector.toList_append, Vector.toList_mk, List.cons_append, List.nil_append]
  exact Iff.rfl

theorem ev_parse (pk msg σ) : ev H (parse C pk msg σ) =
    ⟨(ev H (rebuild C pk (mask C (dig H pk msg) σ))).1, (ev H (rebuild C pk (mask C (dig H pk msg) σ))).2, dig H pk msg⟩ := by
  simp only [parse, bind_eq, pure_eq, ev_bind, ev_pure, ev_digest]

theorem ev_ivpre (k pk r iv) : (ev H (C.preSign k pk r iv)).pub.ivpre = iv := by
  simp only [preSign, bind_eq, pure_eq, ev_bind, ev_pure]

variable {H}

theorem challenge_some {ch2 a mu x} (h : ev H (C.challenge ch2 a mu) = some x) :
    C.admissible x.1 = true ∧ (H (point C ch2 a mu x.2)).setWidth _ = x.1 := by
  suffices ∀ fuel ctr, ev H (C.grind' ch2 a.toList mu fuel ctr) = some x →
      C.admissible x.1 = true ∧ (H (point C ch2 a mu x.2)).setWidth _ = x.1 by
    unfold challenge at h; exact this _ _ h
  intro fuel
  induction fuel with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    intro ctr h
    rw [grind', ev_bind] at h
    split at h
    · next ha => cases h; exact ⟨ha, rfl⟩
    · exact ih _ h

theorem evalIn_graph {m P} (H : Hash m) {p : Prog (RO m) α} (hp : Det P p) {l} (h : Transfer.queries p ⊆ l) :
    evalIn (graph H l) p = some (ev H p) := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact False.elim hp
  | query q k ih =>
    simp only [evalIn, lookup_graph, ite_eq_left (h List.mem_cons_self), Option.bind_some]
    exact ih _ (hp.2 _) fun q' hq => h (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, Enum.complete _, hq⟩))

theorem getD_coms (lv : List (List (C.Key × C.Com))) (i j : Nat) :
    ((lv.map (·.map (·.2))).getD i []).getD j 0 = ((lv.getD i []).getD j (0, 0)).2 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases lv[i]? with
  | none => rfl
  | some l => simp only [Option.map_some, Option.getD_some, List.getElem?_map]; cases l[j]? <;> rfl

attribute [local irreducible] owfProve owfVerify voleHash dTilde in
theorem rebuild_in (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true)
    {c : Cache C.P.M} {r ivpre p ch3 ctr} {σ : Signature C.P} (hp : evalIn c (C.preSign k pk r ivpre) = some p)
    (hadm : C.admissible ch3 = true) (h : bare p (ch3, ctr) = σ) :
    Shaped σ ∧ evalIn c (rebuild C pk σ) = some (p.pub, p.a) := by
  have hP := hC.params
  obtain ⟨top, hcs⟩ := hC.cs
  unfold preSign at hp
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at hp
  obtain ⟨lbl, hlbl, iv, hiv, uh, huh, com, hcom, hs, hhs, ch1, h1, ch2, h2, hp⟩ := hp
  subst hp
  dsimp only
  generalize C.prg r iv (2 ^ 31 - 1) (10 * C.P.w) = uhi at *
  obtain ⟨hgr, hlen⟩ := (admissible_iff hP ch3).1 hadm
  simp only [bare, assemble] at h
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
  have ea : σ.a = tail6 (C.owfProve pk (C.ext pk.x k) (C.liftRows (C.signerPre R uhi).Y)
      (C.signerPre R uhi).ubar (C.maskShares (C.signerPre R uhi).Y (C.gateRow (hs.map (·.1)))) ch2) := by rw [← h]
  have join (a : Vector C.K 7) : #v[a[0]] ++ tail6 a = a :=
    Vector.toList_inj.1 (by rw [Vector.toList_append]; exact (toList_eq_cons_tail6 a).symm)
  refine ⟨⟨e3 ▸ hgr, by rw [e3, hδ]; exact hop⟩, ?_⟩
  unfold rebuild reconstruct
  simp only [bind_eq, pure_eq, evalIn_bind, e3, hδ, eiv, hlbl, hiv, huh, hoc, ec, hY, hcom, hgate,
    Option.bind_some, evalIn_pure, ecm, h1, eut, ed, ea]
  rewrite [dTilde_complete ch1 ⟨com, C.liftRows _, C.verifierMasks _ _ _ _, _⟩ hQ hq]
  simp only [h2, Option.bind_some, qs_complete hcs hk hQ hq, Option.some.injEq, Prod.mk.injEq, true_and]
  exact join _

/-- The verifier recomputes `pub` and `a`. -/
theorem rebuild_bare (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true) {r iv p}
    (hp : ev H (C.preSign k pk r iv) = p) {x} (hadm : C.admissible x.1 = true) :
    Shaped (bare p x) ∧ ev H (rebuild C pk (bare p x)) = (p.pub, p.a) := by
  have h1 := evalIn_graph H (fixed_preSign k pk r iv)
    (List.subset_append_left _ (Transfer.queries (rebuild C pk (bare p x))))
  rw [hp] at h1
  have := rebuild_in hC hk h1 hadm (ctr := x.2) (σ := bare p x) rfl
  rw [evalIn_graph H (fixed_rebuild ..) (List.subset_append_right _ _)] at this
  exact ⟨this.1, Option.some.inj this.2⟩

/-- Some counter always works. -/
def Grindable (H : Hash C.P.M) : Prop := ∀ ch2 a mu, ∃ x, ev H (C.challenge ch2 a mu) = some x

theorem finish_ok (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true) (hH : Grindable H) (msg r iv) :
    ev H (C.verify' pk msg (orZero C (ev H (C.finish (ev H (C.preSign k pk r iv)) (dig H pk msg))))) = true := by
  generalize hp : ev H (C.preSign k pk r iv) = p
  obtain ⟨x, hx⟩ := hH p.pub.ch2 p.a (dig H pk msg)
  obtain ⟨h1, h2⟩ := challenge_some hx
  obtain ⟨h3, h4⟩ := rebuild_bare hC hk hp h1
  rw [finish_eq, ev_bind, hx, ev_pure, Option.map_some, orZero, Option.getD_some, ev_verify, mask_mask, last, h4]
  exact ⟨h3, h2⟩

theorem sign_ok (hC : C.OK) {pk : PK C.P} {k : C.Key} (hk : C.validKey pk k = true) (hH : Grindable H) (msg rho) :
    ev H (C.verify' pk msg (orZero C (ev H (C.sign' k pk msg rho)))) = true := by
  simp only [sign', bind_eq, ev_bind, ev_digest]
  exact finish_ok hC hk hH ..

end Faest.BlackBox
