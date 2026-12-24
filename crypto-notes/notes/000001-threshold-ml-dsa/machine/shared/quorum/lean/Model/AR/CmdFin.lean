import Model.AR.FnD
import Model.AR.Frame
import Model.AR.Box
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1}

theorem fn_assoc {Q A α β γ : Type} (T : Prog Q A α) (k : α → Prog Q A β) (l : β → Prog Q A γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  induction T with
  | ret a => rfl
  | ask q f ih => simp only [Prog.bind, ih]
  | coin d f ih => simp only [Prog.bind, ih]
theorem fn_hashes (P : RProc K) (y : Y) (w : Wt) (G : List Id) : AllQ (DryOr fun k => ∃ a b d, k = .thash a b d) (tagHashes P y w G) :=
  AllQ.each fun _ _ => AllQ.bind (AllQ.getH (.inl rfl)) fun _ => AllQ.map (AllQ.getBig (.inr ⟨trivial, _, _, rfl, _, _, _, rfl⟩)) _
theorem fn_wrap {P Q : RProc K} (e1 : Q.pk = P.pk) (e2 : Q.i = P.i) : wrap P = wrap Q := by
  funext y w G m hs; unfold wrap; rw [e1, e2]
variable {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {Q Pe : RProc K} {rid : Y}
theorem fn_last (I : Inv c none s x σ z) (E : Ends c s σ Q rid) {k : Nat} (sl : SealedAt x Q rid true (others c.U Q) k)
    (W : RWorld K → RWorld K) (hW : W σ.w = erase s) (pi : ∀ R ∈ s.procs, ¬ Corrupted c.U R.p → PInv c s x σ R)
    (len : s.procs.length ≤ c.np) (f : Bytes → RAns K) :
    Tri c (Lost c.U) ((getBytes (.seal k rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2)))).bind fun a => .ret (f a, s))
      ((loc c.cd c.nk c.cm σ (getBytes (.seal k rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2))))).bind fun a =>
        .ret (f a, { σ with w := W σ.w })) x z (Rel c) := by
  refine Tri.bind ((fn_seal I E sl).mono (fun _ _ _ _ h => h) fun _ _ d => d.elim) fun a y a' v ⟨q, I', M⟩ => Tri.ret ?_
  rw [hW, q]
  exact ⟨rfl, I'.setw _ rfl, rfl, fun R a b => (M.pinv I.toInv0.ground (pi R a b)).setw I'.toInv0 _ rfl, len⟩
theorem fn_mid (I : Inv c none s x σ z) (E : Ends c s σ Q rid) (cl : Cool x)
    (sent : ∀ j ∈ others c.U Q, (valAt x.1 (x.1.name (Q.pk j)) (.vtag Q.i j rid true)).isSome)
    (W : RWorld K → RWorld K) (hW : W σ.w = erase s) (pi : ∀ R ∈ s.procs, ¬ Corrupted c.U R.p → PInv c s x σ R)
    (len : s.procs.length ≤ c.np) (f : Bytes → RAns K) :
    Tri c (Lost c.U) ((getH (.vkey rid Q.i true ((others c.U Q).map fun j => (j, Q.pk j)))).bind fun k =>
        (getBytes (.seal k rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2)))).bind fun a => .ret (f a, s))
      ((loc c.cd c.nk c.cm σ (getH (.vkey rid Q.i true ((others c.U Q).map fun j => (j, Q.pk j))))).bind fun sk =>
        .get fun b => M.bind (if b.bytes (b.name sk) = none then .ret { σ with frecs := (b.name sk, rid, Q.hd) :: σ.frecs }
          else burn c.U c.cap { σ with frecs := (b.name sk, rid, Q.hd) :: σ.frecs } rid Q.hd) fun σ' =>
        (loc c.cd c.nk c.cm σ' (getBytes (.seal sk rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2))))).bind fun a =>
          .ret (f a, { σ' with w := W σ'.w })) x z (Rel c) := by
  refine Tri.bind ((fn_vkey I E (cl.at I.sound _ _) sent).mono (fun _ _ _ _ h => h) fun _ _ d => d.elim) fun k y k' v ⟨q2, I₃, M₃, sl, tk, bu⟩ => ?_
  subst q2
  refine Tri.get ?_
  rw [I₃.same.name, I₃.same.bytes]
  obtain ⟨ids, l, nm, _⟩ := SealedAt.isVk sl
  have by' : y.1.bytes (y.1.name k') = look y.1.opened (y.1.name k') := by rw [nm]; rfl
  have E₃ := E.mono M₃
  have pi₃ := fun R a b => M₃.pinv I.toInv0.ground (pi R a b)
  have hw := I.warm.grow I.sound M₃.grow
  by_cases q : y.1.bytes (y.1.name k') = none
  · rw [if_pos q]
    exact fn_last ⟨I₃, tk, fun a i u w o => (bu a i u w o).resolve_left fun e => (by rw [e, ← by', q] at o; cases o), hw⟩ E₃ sl W hW pi₃ len f
  · rw [if_neg q]
    have op : (look y.1.opened (y.1.name k')).isSome := by rw [← by']; exact Option.isSome_iff_ne_none.2 q
    rcases fn_burn I₃ tk E₃.two E₃.batch (fn_all I₃ E₃.two E₃.log fun j hj => .inl ((SealedAt.allTags I₃.sound sl op j hj).imp_left .ofVal)) with d | b
    · exact Tri.doom ((Post.triv _).bind fun _ _ _ => Post.ret d)
    · refine Tri.bindR b fun σ₄ z₄ Bn => fn_last (Bn.inv tk (fun a i u w o => (bu a i u w o).imp_left fun e => ?_) hw) (E₃.mono Bn.2.1) sl W
        (by rw [Bn.2.2.1]; exact hW) (fun R a b => Bn.2.1.pinv I₃.ground (pi₃ R a b)) len f
      rw [nm] at e; injection e
theorem fn_tail (I : Inv c none s x σ z) (E : Ends c s σ Q rid) (cl : Cool x) (e1 : Pe.pk = Q.pk) (e2 : Pe.i = Q.i)
    (W : RWorld K → RWorld K) (hW : W σ.w = erase s) (pi : ∀ R ∈ s.procs, ¬ Corrupted c.U R.p → PInv c s x σ R)
    (len : s.procs.length ≤ c.np) (hh : List Bytes) :
    Tri c (Lost c.U) ((wrap Q rid true (others c.U Q) ({}, []) (Q.seeds ++ Q.rk.map (·.2))).map fun r => (RAns.sealed r.1 hh r.2.2, s))
      ((sVtags c.cd c.U c.cap c.nk c.cm Pe rid true (others c.U Q) σ).bind fun r =>
        (loc c.cd c.nk c.cm r.2 (getH (.vkey rid Q.i true ((others c.U Q).map fun j => (j, Q.pk j))))).bind fun sk =>
        .get fun b => M.bind (if b.bytes (b.name sk) = none then .ret { r.2 with frecs := (b.name sk, rid, Q.hd) :: r.2.frecs }
          else burn c.U c.cap { r.2 with frecs := (b.name sk, rid, Q.hd) :: r.2.frecs } rid Q.hd) fun σ' =>
        (loc c.cd c.nk c.cm σ' (getBytes (.seal sk rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2))))).bind fun a =>
          .ret (.sealed r.1 hh a, { σ' with w := W σ'.w })) x z (Rel c) := by
  unfold wrap Prog.map
  rw [fn_assoc]
  refine Tri.bind ((fn_loop e1 e2 _ x σ z (fun _ h => h) I E).mono (fun _ _ _ _ h => h) fun _ _ d => ?_)
    fun vt y r v ⟨q1, I₂, M₂, w₂, sent⟩ => ?_
  · exact (Post.triv _).bind fun _ _ _ => Post.ret d
  · rw [fn_assoc, q1]
    simp only [fn_assoc]
    exact fn_mid I₂ (E.mono M₂) (cl.grow I.sound M₂.grow) sent W (by rw [w₂]; exact hW)
      (fun R a b => M₂.pinv I.toInv0.ground (pi R a b)) len fun a => .sealed vt hh a
theorem fn_th {P Q : RProc K} (e1 : Q.pk = P.pk) (e2 : Q.i = P.i) : tagHashes P = tagHashes Q := by
  funext y w G; unfold tagHashes; rw [e1, e2]
def MayEnd (U : Setup) (P : RProc K) : Prop := P.hd.kind = .batch ∧ ¬ P.t.dead P.i ∧ (P.t.tr P.i).length < (U.par P.hd).k + 6
def endW (h : Nat) (P : RProc K) (rid : Y) (w : RWorld K) : RWorld K :=
  { w.put h { P with dead := true } with log := .failed P.hd rid P.i :: w.log }
theorem fn_eqL {h : Nat} {P : RProc K} (g : MayEnd c.U P) (eh : Q.hd = P.hd) (ei : Q.i = P.i) (ek : Q.pk = P.pk) (es : Q.seeds = P.seeds)
    (er : Q.rk = P.rk) : rfin c.U s h P rid = (tagHashes Q rid true (others c.U Q)).bind fun hh =>
      (wrap Q rid true (others c.U Q) ({}, []) (Q.seeds ++ Q.rk.map (·.2))).map fun r => (RAns.sealed r.1 hh r.2.2, endW h P rid s) := by
  unfold others; rw [← fn_wrap ek ei, ← fn_th ek ei, eh, ei, es, er]
  exact if_neg (not_not_intro g)
theorem fn_eqR {h : Nat} {P : RProc K} (g : MayEnd c.U P) (eh : Q.hd = P.hd) (ei : Q.i = P.i) (ek : Q.pk = P.pk) (es : Q.seeds = P.seeds)
    (er : Q.rk = P.rk) : sFin c.cd c.U c.cap c.nk c.cm σ h P rid = (loc c.cd c.nk c.cm σ (tagHashes Q rid true (others c.U Q))).bind fun hh =>
      (sVtags c.cd c.U c.cap c.nk c.cm P rid true (others c.U Q) σ).bind fun r =>
        (loc c.cd c.nk c.cm r.2 (getH (.vkey rid Q.i true ((others c.U Q).map fun j => (j, Q.pk j))))).bind fun sk =>
        .get fun b => M.bind (if b.bytes (b.name sk) = none then .ret { r.2 with frecs := (b.name sk, rid, Q.hd) :: r.2.frecs }
          else burn c.U c.cap { r.2 with frecs := (b.name sk, rid, Q.hd) :: r.2.frecs } rid Q.hd) fun σ' =>
        (loc c.cd c.nk c.cm σ' (getBytes (.seal sk rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2))))).bind fun a =>
          .ret (.sealed r.1 hh a, { σ' with w := endW h P rid σ'.w }) := by
  unfold others; rw [← fn_th ek ei, eh, ei, ek, es, er]
  exact if_neg (not_not_intro g)
theorem fn_no {h : Nat} {P : RProc K} (g : ¬ MayEnd c.U P) :
    rfin c.U s h P rid = still s ∧ sFin c.cd c.U c.cap c.nk c.cm σ h P rid = .ret (.quiet, σ) := ⟨if_pos g, if_pos g⟩
theorem fn_world (H : RInv c s x σ z) {h : Nat} {P : RProc K} (hP : s.procs[h]? = some P) :
    RInv c (endW h P rid s) x { σ with w := erase (endW h P rid s) } z :=
  (H.drop hP).world (s' := endW h P rid s)
    ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun _ h => .inl h) fun _ _ _ h => (List.mem_cons.1 h).resolve_left nofun
theorem fn_erase (h : Nat) (P : RProc K) : endW h (eraseP P) rid (erase s) = erase (endW h P rid s) := by
  simp only [endW, erase, RWorld.put, List.map_set]; rfl
theorem fn_fin (H : RInv c s x σ z) (cl : Cool x) {h : Nat} {P : RProc K} (nf : ¬ Corrupted c.U P.p) (hP : s.procs[h]? = some P)
    (hd : P.dead = false) (hr : P.rid = some rid)
    (hc : P.cs = none) : Tri c (Lost c.U) (rfin c.U s h P rid) (sFin c.cd c.U c.cap c.nk c.cm σ h (eraseP P) rid) x z (Rel c) := by
  have ge : MayEnd c.U (eraseP P) = MayEnd c.U P := rfl
  by_cases g : MayEnd c.U P
  case neg => rw [(fn_no (σ := σ) g).1, (fn_no (s := s) (ge ▸ g)).2]; exact Tri.ret ⟨rfl, H⟩
  obtain ⟨P₀, u, ρ, co, er, an, _, eq⟩ := (H.procs P (List.mem_of_getElem? hP) nf).live rid hr hd (Bool.eq_false_iff.2 g.2.1)
  have e0 : P = P₀ := eq.resolve_right fun ⟨⟨_, _, _, _, _, _, _, e⟩, _⟩ => by
    have := congrArg RProc.cs e; rw [hc] at this; cases this
  subst e0
  obtain ⟨Q, t, _, eh, _, ei, _, ek, erk, es⟩ := H.inv.toInv0.two_of co an
  have H₁ := fn_world (rid := rid) H hP
  have hW : endW h (eraseP P) rid σ.w = erase (endW h P rid s) := by rw [H.shadow, fn_erase]
  have lg : REv.failed Q.hd rid Q.i ∈ (endW h P rid s).log := by rw [eh, ei]; exact List.mem_cons_self
  have rd : σ.w.rids = (endW h P rid s).rids := H.inv.rids
  rw [fn_eqL g eh ei ek es erk, fn_eqR (P := eraseP P) (ge ▸ g) eh ei ek es erk]
  generalize endW h P rid s = s₁ at H₁ hW lg rd ⊢
  have I : Inv c none s₁ x σ z := H₁.inv.setw σ.w rd
  refine Tri.bind ((Tri.loc (plain_tagHashes ..) I.same I.sound).post (Post.newP (fn_hashes Q rid true _)))
    fun hh y hh' v ⟨⟨q1, B, _, _⟩, N⟩ => ?_
  subst q1
  exact fn_tail (Pe := eraseP P) (I.frame0 B (.refl I.toInv0 B.grow) (.inl rfl) (N.mono fun k ⟨_, _, _, e⟩ => Dull.allowed
      ⟨fun _ _ _ _ q => (by rw [e] at q; cases q), fun _ _ _ _ _ q => (by rw [e] at q; cases q), fun _ _ q => by rw [e] at q; cases q⟩))
    ⟨er ▸ t, eh ▸ g.1, lg⟩ (cl.grow I.sound B.grow) ek.symm ei.symm (endW h (eraseP P) rid) hW
    (fun R a b => ((H₁.procs R a b).setw H₁.inv.toInv0 σ.w rd).frame0 I.toInv0 B (.refl s₁)) H₁.len hh'

theorem keeps_fin (c : Cx) (h : Nat) : Keeps (K := K) c (.fin h) := fun s x σ z H cl nf => by
  simp only [rstep, sstep0, H.shadow, erase_get]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    simp only [Option.map_some, show (eraseP P).dead = P.dead from rfl, show (eraseP P).rid = P.rid from rfl,
      show (eraseP P).cs = P.cs from rfl]
    cases hd : P.dead with
    | true => exact Tri.ret ⟨rfl, H⟩
    | false =>
    cases hr : P.rid with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some rid =>
    cases hc : P.cs with
    | some _ => exact Tri.ret ⟨rfl, H⟩
    | none => exact fn_fin H cl (nf _ (by show (s.procs[h]?).map _ = _; rw [hP]; rfl)) hP hd hr hc

end E2E.AR
