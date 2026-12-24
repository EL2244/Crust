import Potluck.Single.RealTreeMid
import Faest.Proof.RealG1Fresh
/-! One real presignature against one draft made from the real tree oracle. -/
namespace Faest.Single.RealTree
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

/-- `q` is a hidden gate label of the presignature with masks `m`. -/
def HidM (k : C.Key) (m : C.Masks) (q : Query) : Prop :=
  ∃ e, e < C.P.nmult ∧ e < m.vals.length ∧ q = ⟨.H5, C.h5Input m.iv e (m.vals.getD e 0 ^^^ k)⟩

def masksOf (k : C.Key) (pk : PK C.P) (δ : C.Chal) (iv : BitVec 128) (pre : C.Pre) : C.Masks :=
  ⟨iv, ((C.labels pre.Y).zipIdx.map fun (l, e) =>
    if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l).map (· ^^^ (C.ext pk.x k ^^^ pre.u).setWidth _)⟩

theorem hidM_of_mem (hC : C.OK) (k pk δ iv) (pre : C.Pre) {le : C.Key × Nat} (h : le ∈ (C.labels pre.Y).zipIdx) :
    le.2 < C.P.nmult ∧ HidM k (masksOf k pk δ iv pre) (C.hidQ iv (pre.u.setWidth _) (C.gamma δ).getLsbD le) := by
  obtain ⟨h1, e, he, h2⟩ := hidT_of_mem hC (k := k) (pk := pk) (δ := δ) (ch1 := 0) (ch2 := 0)
    ⟨0, iv, #[], [], 0, pre, []⟩ h
  refine ⟨h1, e, he, by simpa [masksOf, labels_length] using he, h2.trans ?_⟩
  simp only [masksOf]
  rw [getD_masks _ _ (by simpa [labels_length] using he)]
  rfl

/-- The two challenges and the answers to them. -/
def tailP (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ivpre : BitVec 128) (coms : List (List C.Com)) (com : C.Mu)
    (pre : C.Pre) (hs : List (BitVec 10 × BitVec 10)) : Prog C.O (C.Pub × Vector C.K 7) :=
  let cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  (C.hash .H21 (C.z1 lbl com pre.c cmult ivpre) _).bind fun ch1 =>
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 (C.liftRows pre.Y) vbar
  (C.hash .H22 (C.z2 ch1 ut vt (C.ext pk.x k ^^^ pre.u)) _).bind fun ch2 =>
  .pure (⟨ivpre, coms, pre.c, cmult, C.ext pk.x k ^^^ pre.u, ut, vt, ch2⟩,
    C.owfProve pk (C.ext pk.x k) (C.liftRows pre.Y) pre.ubar vbar ch2)

def realRest (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ivpre iv : BitVec 128) (coms : List (List C.Com))
    (pre : C.Pre) (keys : Array C.Key) : Prog C.O C.Presig :=
  (C.hashComs coms).bind fun com => (C.gatesReal iv (pre.u.setWidth _) (C.labels pre.Y).zipIdx).bind fun hs =>
  (tailP k pk lbl ivpre coms com pre hs).bind fun t => .pure ⟨t.1, t.2, keys⟩

def draftRest (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (ivpre iv : BitVec 128) (coms : List (List C.Com))
    (pre : C.Pre) (nodes : List C.Key) : Prog C.O (Draft C × C.Masks) :=
  (C.hashComs coms).bind fun com =>
  (C.gatesTree iv (C.gamma δ).getLsbD ((C.labels pre.Y).zipIdx.map fun le =>
    if (C.gamma δ).getLsbD le.2 then le.1 ^^^ pre.u.setWidth _ else le.1).zipIdx).bind fun hs =>
  (tailP k pk lbl ivpre coms com pre hs).bind fun t => .pure (⟨t.1, t.2, nodes⟩, masksOf k pk δ iv pre)

def realAt (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ivpre : BitVec 128) (r : C.Key)
    (p : BitVec 128 × BitVec (3 * C.P.lam)) : Prog C.O C.Presig :=
  realRest k pk lbl ivpre p.1 ((C.leaves p.2 p.1 (C.fullKeys p.1 r)).map (·.map (·.2))) (C.g1PreOf r p.1 p.2)
    (C.fullKeys p.1 r)

def draftAt (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (o : C.TreeOut)
    (p : BitVec 128 × BitVec (3 * C.P.lam)) : Prog C.O (Draft C × C.Masks) :=
  draftRest k pk lbl δ o.ivpre p.1 (C.openedComs δ o.coms (C.leaves p.2 p.1 (C.openedKeys p.1 δ o.nodes)))
    (C.signerPre ((C.streams p.1 (C.leaves p.2 p.1 (C.openedKeys p.1 δ o.nodes))).zipIdx.map
      fun li => li.1.set (C.idx δ li.2) (o.hid.getD li.2 0)) o.uhi) o.nodes

theorem preSign_eq (k pk r ivpre) : C.preSign k pk r ivpre =
    (C.label pk).bind fun lbl => (C.ivUh ivpre lbl).bind fun p => realAt k pk lbl ivpre r p := by
  simp only [ivUh, realAt, realRest, tailP, bind_assoc', pure_bind']; rfl

theorem treeDraft_eq (k pk lbl δ o) : treeDraft C k pk lbl δ o =
    (C.ivUh o.ivpre lbl).bind fun p => draftAt k pk lbl δ o p := by
  simp only [ivUh, draftAt, draftRest, tailP, bind_assoc', pure_bind']; rfl

theorem draftAt_honest (hP : ParamsOK C.P) (k : C.Key) (pk lbl δ ivpre r p) :
    draftAt k pk lbl δ (C.outOfTree δ ivpre r (Prod.fst p) p.2) p =
      draftRest k pk lbl δ ivpre p.1 ((C.leaves p.2 p.1 (C.fullKeys p.1 r)).map (·.map (·.2))) (C.g1PreOf r p.1 p.2)
        ((C.revealed δ).map fun α => (C.fullKeys p.1 r).getD α 0) := by
  obtain ⟨iv, uh⟩ := p
  have hn : (C.outOfTree δ ivpre r iv uh).nodes.take (C.revealed δ).length =
      (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0 :=
    List.take_of_length_le (by simp [outOfTree])
  have h1 : C.openedComs δ (C.outOfTree δ ivpre r iv uh).coms
      (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes)) =
      (C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)) :=
    openedComs_honest uh iv hP r δ hn fun i hi => vector_ofFn_getD _ _ hi
  have h2 : ((C.streams iv (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes))).zipIdx.map
      fun li => li.1.set (C.idx δ li.2) ((C.outOfTree δ ivpre r iv uh).hid.getD li.2 0)) =
      C.streams iv (C.leaves uh iv (C.fullKeys iv r)) :=
    streams_set_honest uh iv hP r δ hn fun i hi => vector_ofFn_getD _ _ hi
  simp only [draftAt, h1, h2]
  rfl

abbrev DraftOut (C : Ctx) := ((Draft C × C.Masks) × C.St) × Cache C.P.M

def PreR (k : C.Key) (δ : C.Chal) (Hd : Query → Prop) (x : C.Presig × Cache C.P.M) (y : DraftOut C) : Prop :=
  y.1.1.1 = draftOf x.1 δ ∧ C.RelC (fun q => Hd q ∨ HidM k y.1.1.2 q) x.2 y.1.2 y.2
def PreB (k : C.Key) (Hd : Query → Prop) (y : DraftOut C) : Prop :=
  (∃ q ∈ y.1.2.log, Hd q ∨ HidM k y.1.1.2 q) ∨ ∃ q, Hd q ∧ HidM k y.1.1.2 q

theorem preB_of_log {k : C.Key} {Hd} {p : Prog C.O (Draft C × C.Masks)} {st : C.St} {g} (h : ∃ q ∈ st.log, Hd q) :
    All (PreB k Hd) (Faest.run (C.run (ask (S := C.O)) p st) g) :=
  (frame_run p st g).mono fun _ hy => have ⟨q, hq, hd⟩ := h; .inl ⟨q, hy.2.2.2.2 q hq, .inl hd⟩

theorem simLe_gateTail (hP : ParamsOK C.P) {k : C.Key} {δ Hd cR st g} (h : C.RelC Hd cR st g) (iv off γ)
    (L : List C.Key) (m : C.Masks) (keys : Array C.Key) (T : _ → Prog C.O (C.Pub × Vector C.K 7))
    (hmem : ∀ le ∈ L.zipIdx, le.2 < C.P.nmult ∧ HidM k m (C.hidQ iv off γ le)) :
    SimLe (PreR k δ Hd) (PreB k Hd)
      (Faest.run ((C.gatesReal iv off L.zipIdx).bind fun hs => (T hs).bind fun t => .pure ⟨t.1, t.2, keys⟩) cR)
      (Faest.run (C.run (ask (S := C.O))
        ((C.gatesTree iv γ (L.zipIdx.map fun le => if γ le.2 then le.1 ^^^ off else le.1).zipIdx).bind fun hs =>
          (T hs).bind fun t => .pure (⟨t.1, t.2, (C.revealed δ).map fun α => keys.getD α 0⟩, m)) st) g) := by
  by_cases hall : ∀ le ∈ L.zipIdx, cR.lookup (C.hidQ iv off γ le) = none
  · have h' : C.RelC (fun q => Hd q ∨ HidM k m q) cR st g :=
      h.bmono (fun _ => .inl) fun q hq => hq.elim (h.hdTag q) fun ⟨_, _, _, e⟩ => .inr (by rw [e])
    rw [brun_bind, bcrun_bind, zipIdx_map_zipIdx]
    refine (simLe_gates h' iv off γ _ ?_ ?_ ?_).bind ?_ ?_
    · rw [List.zipIdx_map_snd]; exact List.nodup_range'
    · exact fun le hle => Nat.lt_trans (hmem le hle).1 hP.nmult_lt
    · exact fun le hle => ⟨.inr (hmem le hle).2, hall le hle⟩
    · rintro x y ⟨e, hr, -⟩
      rw [brun_bind, bcrun_bind, ← e]
      refine (simLe_logged hr _).bind ?_ fun y hy => Or.inl hy
      rintro x y ⟨e, hr, -⟩
      rw [← e]
      exact SimLe.pure ⟨rfl, hr⟩
    · intro y hy
      rw [bcrun_bind]
      exact (bad_runL _ _ hy).bind fun z hz => Or.inl hz
  · apply SimLe.of_bad
    have ⟨le, hle⟩ := Classical.not_forall.1 hall
    have ⟨hle, hne⟩ := Classical.not_imp.1 hle
    have hH := (hmem le hle).2
    generalize hq : C.hidQ iv off γ le = q at hH hne
    have htag : q.tag = .H5 := by rw [← hq]; rfl
    refine (ball_crun (P := fun t : Draft C × C.Masks => HidM k t.2 q) ?_ st g).mono fun y hy => ?_
    · exact all_bind.2 (all_of_forall (fun hs => all_bind.2 (all_of_forall (fun _ => hH) _)) _)
    by_cases hd : Hd q
    · exact .inr ⟨q, hd, hy.2⟩
    · rw [h.view q hd, h.prog_none (.inr (.inl htag))] at hne
      cases hg : g.lookup q with
      | none => simp [hg] at hne
      | some a =>
        have := h.logged q a hg
        simp only [htag, reduceCtorEq, false_or] at this
        exact .inl ⟨q, hy.1.2.2.2.2 q this, .inr hy.2⟩

theorem simLe_draftRest (hC : C.OK) {k : C.Key} {pk lbl δ Hd cR st g} (h : C.RelC Hd cR st g) (ivpre iv coms pre keys) :
    SimLe (PreR k δ Hd) (PreB k Hd) (Faest.run (realRest k pk lbl ivpre iv coms pre keys) cR)
      (Faest.run (C.run (ask (S := C.O))
        (draftRest k pk lbl δ ivpre iv coms pre ((C.revealed δ).map fun α => keys.getD α 0)) st) g) := by
  unfold realRest draftRest
  rw [brun_bind, bcrun_bind]
  refine (simLe_logged h _).bind ?_ fun y hy => preB_of_log hy
  rintro x y ⟨e, hr, -⟩
  rw [← e]
  exact simLe_gateTail hC.params hr iv _ (C.gamma δ).getLsbD _ _ keys (tailP k pk lbl ivpre coms x.1 pre)
    fun le hle => hidM_of_mem hC k pk δ iv pre hle

theorem simLe_draftAt (hC : C.OK) {k : C.Key} {pk lbl δ Hd cR st g} (h : C.RelC Hd cR st g) (ivpre r) :
    SimLe (PreR k δ Hd) (PreB k Hd)
      (Faest.run ((C.ivUh ivpre lbl).bind fun p => realAt k pk lbl ivpre r p) cR)
      (Faest.run ((C.ivUh ivpre lbl).bind fun p => C.run (ask (S := C.O)) ((C.ivUh ivpre lbl).bind fun p' =>
        draftAt k pk lbl δ (C.outOfTree δ ivpre r p.1 p.2) p') st) g) := by
  rw [brun_bind, brun_bind]
  refine ((simLe_unlogged h _ (atMost_ivUh ivpre lbl)).and_all (run_evalIn (noCoin_ivUh ivpre lbl) cR)
    (all_of_forall (P := fun _ => True) (fun _ => trivial) _)).bind ?_ fun _ hy => hy.elim
  rintro x y ⟨⟨e, hr⟩, hev, -⟩
  have hs := simLe_logged hr (C.ivUh ivpre lbl)
  rw [run_of_evalIn hev] at hs
  rw [bcrun_bind, ← e]
  have hs' := hs.and_all (P := fun x' => x' = (x.1, x.2)) (Q := fun _ => True) (all_pure.2 rfl)
    (all_of_forall (fun _ => trivial) _)
  have := SimLe.bind (R' := PreR k δ Hd) (bad' := PreB k Hd)
    (g₁ := fun x' => Faest.run (realAt k pk lbl ivpre r x.1) x'.2)
    (g₂ := fun y' => Faest.run (C.run (ask (S := C.O)) (draftAt k pk lbl δ
      (C.outOfTree δ ivpre r x.1.1 x.1.2) y'.1.1) y'.1.2) y'.2) hs' ?_
    (fun y hy => preB_of_log hy)
  · rwa [pure_bind'] at this
  · rintro x' y' ⟨⟨e', hr', -⟩, hx, -⟩
    have : y'.1.1 = x.1 := by rw [← e', hx]
    rw [this, draftAt_honest hC.params, realAt]
    exact simLe_draftRest hC hr' _ _ _ _ _

def treeStep (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (st : C.St) : Prog C.O ((Draft C × C.Masks) × C.St) :=
  Prog.bind (α := C.TreeOut) (C.treeReal (.tree lbl δ)) fun o => C.run (ask (S := C.O)) (treeDraft C k pk lbl δ o) st

def treePre (k : C.Key) (pk : PK C.P) (δ : C.Chal) (st : C.St) : Prog C.O ((Draft C × C.Masks) × C.St) :=
  (C.run (ask (S := C.O)) (C.label pk) st).bind fun l => treeStep k pk l.1 δ l.2

theorem treeStep_eq (k : C.Key) (pk lbl δ st) : treeStep k pk lbl δ st =
    (bits 128).bind fun ivpre => (bits C.P.lam).bind fun r => (C.ivUh ivpre lbl).bind fun p =>
      C.run (ask (S := C.O)) ((C.ivUh ivpre lbl).bind fun p' =>
        draftAt k pk lbl δ (C.outOfTree δ ivpre r p.1 p.2) p') st := by
  unfold treeStep
  simp only [treeDraft_eq]
  unfold ivUh
  simp only [treeReal, bind_eq, pure_eq, bind_assoc', pure_bind']
  rfl

theorem frame_treeStep (k : C.Key) (pk lbl δ st g) :
    All (fun y => C.Frame st y.1.2) (Faest.run (treeStep k pk lbl δ st) g) := by
  unfold treeStep
  rw [all_run_bind]
  refine all_of_forall (fun o => ?_) _
  exact frame_run _ st o.2

theorem frame_treePre (k : C.Key) (pk δ st g) : All (fun y => C.Frame st y.1.2) (Faest.run (treePre k pk δ st) g) := by
  unfold treePre
  exact all_run_bind.2 ((frame_run _ st g).mono fun l hl => (frame_treeStep k pk l.1.1 δ l.1.2 l.2).mono fun _ hy => hl.trans hy)

theorem wp_freshPresig (k pk c f) : wp (C.freshPresig k pk) c f =
    wp ((C.label pk).bind fun lbl => (bits 128).bind fun ivpre => (bits C.P.lam).bind fun r =>
      (C.ivUh ivpre lbl).bind fun p => realAt k pk lbl ivpre r p) c f := by
  simp only [freshPresig, bind_eq, preSign_eq, wp_bind, wp_bits, wp_avg_comm]
  exact avg_comm _

theorem simLe_treePre (hC : C.OK) (k : C.Key) (pk δ) {Hd cR st g} (h : C.RelC Hd cR st g) :
    SimLe (PreR k δ Hd) (PreB k Hd) (Faest.run (C.freshPresig k pk) cR) (Faest.run (treePre k pk δ st) g) := by
  refine SimLe.trans_eq (p₁ := Faest.run ((C.label pk).bind fun lbl => (bits 128).bind fun ivpre =>
    (bits C.P.lam).bind fun r => (C.ivUh ivpre lbl).bind fun p => realAt k pk lbl ivpre r p) cR) ?_
    (wp_freshPresig k pk cR) fun _ => rfl
  rw [treePre, brun_bind, brun_bind]
  refine (simLe_logged h _).bind ?_ fun y ⟨q, hq, hd⟩ =>
    (frame_treeStep k pk y.1.1 δ y.1.2 y.2).mono fun _ hy => Or.inl ⟨q, hy.2.2.2.2 q hq, .inl hd⟩
  rintro x y ⟨e, hr, -⟩ f₁ f₂ b₁ b₂ hR hB
  change wp _ x.2 f₁ ≤ wp _ y.2 f₂
  rw [← e, treeStep_eq]
  simp only [wp_bind (p := bits _), wp_bits]
  exact avg_mono fun ivpre => avg_mono fun r => simLe_draftAt hC hr ivpre r f₁ f₂ b₁ b₂ hR hB

end Faest.Single.RealTree
