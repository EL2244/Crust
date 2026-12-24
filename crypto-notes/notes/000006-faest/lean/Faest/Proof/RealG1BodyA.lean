import Faest.Proof.RealG1Log
import Faest.Proof.TreeLeaves
import Faest.Proof.VoleT3
import Faest.Proof.Encode
/-! The commitment phase of the real signer against the body of the tree game. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem RelC.bmono {Hd Hd' : Query → Prop} {cR st g} (h : C.RelC Hd cR st g) (hm : ∀ q, Hd q → Hd' q)
    (ht : ∀ q, Hd' q → q.tag = .H3 ∨ q.tag = .H5) : C.RelC Hd' cR st g :=
  ⟨fun q hq => h.view q fun a => hq (hm q a), ht, h.progTag, h.logged⟩

theorem Frame.btrans {a b c : St C} (h : C.Frame a b) (h' : C.Frame b c) : C.Frame a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    fun q hq => h'.2.2.2.2 q (h.2.2.2.2 q hq)⟩

theorem brun_bind {m α β} (p : Prog (RO m) α) (f : α → Prog (RO m) β) (c : Cache m) :
    Faest.run (p.bind f) c = (Faest.run p c).bind fun r => Faest.run (f r.1) r.2 := simulate_bind _ _ _ _

theorem bcrun_bind {α β} (p : Prog C.O α) (f : α → Prog C.O β) (st : St C) (g : Cache C.P.M) :
    Faest.run (C.run (ask (S := C.O)) (p.bind f) st) g =
      (Faest.run (C.run (ask (S := C.O)) p st) g).bind fun r =>
        Faest.run (C.run (ask (S := C.O)) (f r.1.1) r.1.2) r.2 := by
  unfold Ctx.run; rw [simulate_bind, brun_bind]

/-- Outputs of a logged run are outputs of the program, and the frame holds. -/
theorem ball_crun {α} {P : α → Prop} {p : Prog C.O α} (hp : All P p) (st : St C) (g : Cache C.P.M) :
    All (fun y => C.Frame st y.1.2 ∧ P y.1.1) (Faest.run (C.run (ask (S := C.O)) p st) g) :=
  (frame_run p st g).and
    (All.simulate (P := fun r : α × St C => P r.1)
      (All.simulate (S := C.O) hp (C.logged (ask (S := C.O))) st) (lazyRO (m := C.P.M)) g)

/-- `iv` and `uhash`. -/
def ivUh (C : Ctx) (ivpre : BitVec 128) (mu : C.Mu) : Prog C.O (BitVec 128 × BitVec (3 * C.P.lam)) :=
  (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv => (C.uhash iv).bind fun uh => .pure (iv, uh)

def g1PreOf (C : Ctx) (r : C.Key) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) : Pre C :=
  C.signerPre (C.streams iv (C.leaves uh iv (C.fullKeys iv r))) (C.prg r iv (2 ^ 31 - 1) _)

def mkD (C : Ctx) (ivpre : BitVec 128) (r : C.Key) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam))
    (com : C.Mu) (hs : List (BitVec 10 × BitVec 10)) : PhA C :=
  ⟨ivpre, iv, C.fullKeys iv r, C.leaves uh iv (C.fullKeys iv r), com, C.g1PreOf r iv uh, hs⟩

def restR (C : Ctx) (ivpre : BitVec 128) (r : C.Key) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) :
    Prog C.O (PhA C) :=
  (C.hashComs ((C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)))).bind fun com =>
  (C.gatesReal iv ((C.g1PreOf r iv uh).u.setWidth _) (C.labels (C.g1PreOf r iv uh).Y).zipIdx).bind fun hs =>
  .pure (C.mkD ivpre r iv uh com hs)

def restT (C : Ctx) (k : C.Key) (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (ivpre : BitVec 128) (r : C.Key) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) :
    Prog C.O (Transcript C) :=
  (C.hashComs ((C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)))).bind fun com =>
  (C.gatesTree iv (C.gamma δ).getLsbD ((C.labels (C.g1PreOf r iv uh).Y).zipIdx.map fun le =>
    (if (C.gamma δ).getLsbD le.2 then le.1 ^^^ (C.g1PreOf r iv uh).u.setWidth _ else le.1, le.2))).bind
  fun hs => .pure (C.trOf k pk (C.mkD ivpre r iv uh com hs) δ ch1 ch2)

def outOfTree (C : Ctx) (δ : C.Chal) (ivpre : BitVec 128) (r : C.Key) (iv : BitVec 128)
    (uh : BitVec (3 * C.P.lam)) : TreeOut C :=
  { ivpre := ivpre
    nodes := (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0
    uhi := C.prg r iv (2 ^ 31 - 1) _
    coms := Vector.ofFn fun i => (C.leafAt uh iv (C.fullKeys iv r) i (C.idx δ i)).2
    hid := Vector.ofFn fun i => C.stream iv i (C.leafAt uh iv (C.fullKeys iv r) i (C.idx δ i)).1 }

/-- `treeBody` after its first two queries. -/
def treeRest (C : Ctx) (k : C.Key) (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (o : TreeOut C) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) : Prog C.O (Transcript C) :=
  let lv := C.leaves uh iv (C.openedKeys iv δ o.nodes)
  (C.hashComs (C.openedComs δ o.coms lv)).bind fun com =>
  let R := (C.streams iv lv).zipIdx.map fun (l, i) => l.set (C.idx δ i) (o.hid.getD i 0)
  let pre := C.signerPre R o.uhi
  let known := (C.labels pre.Y).zipIdx.map fun (l, e) =>
    if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l
  (C.gatesTree iv (C.gamma δ).getLsbD known.zipIdx).bind fun hs =>
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V pre.ubar vbar ch2
  .pure { ivpre := o.ivpre, iv := iv, com := com, c := pre.c
          cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
          ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar, vt := C.voleHash ch1 V vbar
          d := w ^^^ pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
          coms := o.coms, nodes := o.nodes, labels := known }

theorem phaseA_eq (k pk mu rho) : C.phaseA k pk mu rho =
    (C.hash .H3 (C.zH3 pk.x k mu rho) (C.P.lam + 128)).bind fun t =>
    (C.ivUh (t.extractLsb' C.P.lam 128) mu).bind fun p =>
      C.restR (t.extractLsb' C.P.lam 128) (t.extractLsb' 0 _) p.1 p.2 := by
  unfold phaseA ivUh; simp only [bind_assoc', pure_bind']; rfl

theorem treeBody_eq (k pk mu δ ch1 ch2 o) : C.treeBody k pk mu δ ch1 ch2 o =
    (C.ivUh o.ivpre mu).bind fun p => C.treeRest k pk δ ch1 ch2 o p.1 p.2 := by
  unfold ivUh; simp only [bind_assoc', pure_bind']; rfl

theorem body1_eq (k pk mu δ ch1 ch2 st) : C.body1 k pk mu δ ch1 ch2 st =
    (bits 128).bind fun ivpre => (bits C.P.lam).bind fun r => (C.ivUh ivpre mu).bind fun p =>
      C.run (ask (S := C.O)) ((C.ivUh ivpre mu).bind fun p' =>
        C.treeRest k pk δ ch1 ch2 (C.outOfTree δ ivpre r p.1 p.2) p'.1 p'.2) st := by
  unfold body1
  simp only [treeBody_eq]
  unfold ivUh
  simp only [treeReal, bind_eq, pure_eq, bind_assoc', pure_bind']
  rfl

theorem zipIdx_map_zipIdx {α β : Type} (l : List α) (f : α × Nat → β) :
    (l.zipIdx.map f).zipIdx = l.zipIdx.map fun le => (f le, le.2) := by
  apply List.ext_getElem <;> simp

theorem treeRest_honest (hP : ParamsOK C.P) (k pk δ ch1 ch2 ivpre r iv uh) :
    C.treeRest k pk δ ch1 ch2 (C.outOfTree δ ivpre r iv uh) iv uh =
      C.restT k pk δ ch1 ch2 ivpre r iv uh := by
  have hn : (C.outOfTree δ ivpre r iv uh).nodes.take (C.revealed δ).length =
      (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0 :=
    List.take_of_length_le (by simp [outOfTree])
  have h1 : C.openedComs δ (C.outOfTree δ ivpre r iv uh).coms
      (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes)) =
      (C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)) :=
    openedComs_honest uh iv hP r δ hn fun i hi => vector_ofFn_getD _ _ hi
  have h2 : ((C.streams iv (C.leaves uh iv (C.openedKeys iv δ (C.outOfTree δ ivpre r iv uh).nodes))).zipIdx.map
      fun (l, i) => l.set (C.idx δ i) ((C.outOfTree δ ivpre r iv uh).hid.getD i 0)) =
      C.streams iv (C.leaves uh iv (C.fullKeys iv r)) :=
    streams_set_honest uh iv hP r δ hn fun i hi => vector_ofFn_getD _ _ hi
  have h3 : (C.outOfTree δ ivpre r iv uh).coms = Vector.ofFn fun i =>
      (((C.leaves uh iv (C.fullKeys iv r)).getD i []).getD (C.idx δ i) (0, 0)).2 := by
    unfold outOfTree; dsimp only; congr 1; funext i
    rw [leaves_getD_getD uh iv _ i.isLt (idx_lt δ i)]
  unfold treeRest restT
  simp only [h1, h2, zipIdx_map_zipIdx]
  rw [h3]; rfl

/-- The hidden point of gate `le`. -/
def hidQ (C : Ctx) (iv : BitVec 128) (off : C.Key) (γ : Nat → Bool) (le : C.Key × Nat) : Query :=
  ⟨.H5, C.h5Input iv le.2 (if γ le.2 then le.1 else le.1 ^^^ off)⟩

theorem hidT_of_mem (hC : C.OK) {k pk δ ch1 ch2} (D : PhA C) {le : C.Key × Nat}
    (h : le ∈ (C.labels D.pre.Y).zipIdx) :
    le.2 < C.P.nmult ∧ C.HidT k (C.trOf k pk D δ ch1 ch2)
      (C.hidQ D.iv (D.pre.u.setWidth _) (C.gamma δ).getLsbD le) := by
  obtain ⟨top, hcs⟩ := hC.cs
  obtain ⟨l, e⟩ := le
  have h' := List.mem_zipIdx_iff_getElem?.1 h
  have he : e < (C.labels D.pre.Y).length := (List.getElem?_eq_some_iff.1 h').1
  have he' : e < C.P.nmult := by rwa [labels_length] at he
  have hl : (C.labels D.pre.Y)[e] = l := (List.getElem?_eq_some_iff.1 h').2
  refine ⟨he', e, he', ?_⟩
  have hd : ((C.ext pk.x k ^^^ D.pre.u).setWidth C.P.lam) = k ^^^ D.pre.u.setWidth C.P.lam := by
    rw [BitVec.setWidth_xor, hcs.ext_prefix]
  unfold hidQ trOf
  simp only [hd, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem he, hl, Option.map_some, Option.getD_some, Nat.zero_add]
  congr 2
  generalize D.pre.u.setWidth C.P.lam = o
  split <;> (apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
             cases l.getLsbD i <;> cases o.getLsbD i <;> cases k.getLsbD i <;> rfl)

end Ctx
end Faest
