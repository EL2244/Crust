import Potluck.Quantum.Defs
import Faest.QProof.HopCap
import Potluck.Single.Ideal
/-! The sessions of Games 2 to 4, evaluated under a fixed oracle. -/
namespace Faest.Quantum.Sim
open Prog hiding pure bind
open Ctx
open Single (Draft Token sigOf openingOf)
variable {C : Ctx} {d : Nat} {α : Type}

theorem lift_vecs {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) (m : Nat) :
    (vec p m).lift g = vec (p.lift g) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [vec, lift_bind, ih, lift_pure]

theorem qlift_back {S S' : Sig} {m} {g : (q : S.Q) → Prog S' (S.R q)} {h : (q : S'.Q) → Prog S (S'.R q)}
    (e : ∀ q, (g q).lift h = ask q) (p : QProg S m d α) : (p.lift g).lift h = p := by
  induction p with
  | pure a => rfl
  | query q k ih => simp only [QProg.lift, QProg.lift_bind, QProg.lift_ofProg, ih, e]; rfl
  | _ => simp only [QProg.lift, *]

theorem lift_back {S S' : Sig} {g : (q : S.Q) → Prog S' (S.R q)} {h : (q : S'.Q) → Prog S (S'.R q)}
    (e : ∀ q, (g q).lift h = ask q) (p : Prog S α) : (p.lift g).lift h = p := by
  simp only [lift_lift, e]; exact lift_id p

theorem ev_congr' {m} {H : Fn m} {p : Prog (RO m) α} {f g : α → Rat} (h : ∀ a, f a = g a) : p.ev H f = p.ev H g := by
  rw [funext h]

theorem expect_congr' {p : Prog Sig.empty α} {f g : α → Rat} (h : ∀ a, f a = g a) : p.expect f = p.expect g := by
  rw [funext h]

theorem ev_sample (H : Fn C.P.M) (n f) : (C.sampleUntil n).ev H f = (C.sampleUntil (S := Sig.empty) n).expect f := by
  rw [ev_eq_expect, plug, sampleUntil_lift]

def lblV (H : Fn C.P.M) (pk : PK C.P) : C.Mu := (H ⟨.Hlbl, toBits C.vid ++ toBits pk.x ++ toBits pk.y⟩).setWidth _
theorem ev_label (H : Fn C.P.M) (pk f) : (C.label pk).ev H f = f (lblV H pk) := rfl

def ch1V (H : Fn C.P.M) (lbl com : C.Mu) (ivpre : BitVec 128) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (cm : Vector (BitVec C.P.nmult) 10) : C.Ch1 := (H ⟨.H21, C.z1 lbl com c cm ivpre⟩).setWidth _
def ch2V (H : Fn C.P.M) (ch1 : C.Ch1) (ut vt : Vector C.K 4) (d : BitVec C.P.ell) : C.Ch2 :=
  (H ⟨.H22, C.z2 ch1 ut vt d⟩).setWidth _

/-- The signer's computation after the gate hashes. -/
def finD (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ivpre : BitVec 128) (cl : List (List C.Com))
    (nodes : List C.Key) (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (cm : Vector (BitVec C.P.nmult) 10)
    (u : BitVec C.P.ell) (ub : Vector C.K 10) (V : Vector C.K C.P.ell) (vb : Vector C.K 10) : Draft C :=
  let ch1 := ch1V H lbl (C.comV H cl) ivpre c cm
  let ut := C.voleHash ch1 (C.bitsToField u) ub
  let vt := C.voleHash ch1 V vb
  let ch2 := ch2V H ch1 ut vt (C.ext pk.x k ^^^ u)
  ⟨⟨ivpre, cl, c, cm, C.ext pk.x k ^^^ u, ut, vt, ch2⟩, C.owfProve pk (C.ext pk.x k) V ub vb ch2, nodes⟩

def pairsV (H : Fn C.P.M) (iv : BitVec 128) (off : C.Key) (lab : List C.Key) : List (BitVec 10 × BitVec 10) :=
  lab.zipIdx.map fun le => ((H ⟨.H5, C.h5Input iv le.2 le.1⟩).setWidth 10,
    (H ⟨.H5, C.h5Input iv le.2 (le.1 ^^^ off)⟩).setWidth 10)

theorem ev_pairs (H : Fn C.P.M) (iv off) (lab : List C.Key) (f) :
    (mapList (fun le : C.Key × Nat => (C.h5 iv le.2 le.1).bind fun h0 => (C.h5 iv le.2 (le.1 ^^^ off)).bind fun h1 =>
      .pure (h0, h1)) lab.zipIdx).ev H f = f (pairsV H iv off lab) :=
  SimQ.ev_mapList H _ _ (fun _ _ => rfl) _ _

def keyedD (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ivpre iv : BitVec 128) (cl : List (List C.Com))
    (nodes : List C.Key) (pre : C.Pre) : Draft C :=
  let hs := pairsV H iv (pre.u.setWidth _) (C.labels pre.Y)
  finD H k pk lbl ivpre cl nodes pre.c (C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))) pre.u pre.ubar
    (C.liftRows pre.Y) (C.maskShares pre.Y (C.gateRow (hs.map (·.1))))

def ivV (H : Fn C.P.M) (ivpre : BitVec 128) (lbl : C.Mu) : BitVec 128 := (H ⟨.H4, C.zH4 ivpre lbl⟩).setWidth 128
def lvV (H : Fn C.P.M) (iv : BitVec 128) (δ : C.Chal) (nodes : List C.Key) := C.leaves (C.uhV H iv) iv (C.openedKeys iv δ nodes)

theorem ev_treeDraft (H : Fn C.P.M) (k pk lbl δ) (o : C.TreeOut) (f) : (treeDraft C k pk lbl δ o).ev H f =
    f (keyedD H k pk lbl o.ivpre (ivV H o.ivpre lbl) (C.openedComs δ o.coms (lvV H (ivV H o.ivpre lbl) δ o.nodes)) o.nodes
      (C.signerPre (C.setHid (C.streams (ivV H o.ivpre lbl) (lvV H (ivV H o.ivpre lbl) δ o.nodes)) δ o.hid) o.uhi)) := by
  simp only [treeDraft, bind_eq, pure_eq, ev_bind, ev_pure, sev_hash, sev_uhash, sev_hashComs, ev_pairs]
  rfl

theorem ev_treeToken {h : (q : C.TreeQ) → Prog C.O (C.TreeSig.R q)} (e : ∀ q, (treeRO C q).lift h = ask (S := C.O) q)
    (H : Fn C.P.M) (k pk f) : ((treeToken C k pk).lift h).ev H f = (C.sampleUntil (2 ^ 32)).ev H fun ans =>
      Prog.ev (α := C.TreeOut) H (h (.tree (lblV H pk) (openingOf C ans))) fun o =>
        (treeDraft C k pk (lblV H pk) (openingOf C ans) o).ev H fun t => f (t, ans) := by
  unfold treeToken
  generalize 2 ^ 32 = n
  simp only [bind_eq, pure_eq, lift_bind, lift_pure, lift_back (S := C.O) e, sampleUntil_lift, lift_ask (S := C.TreeSig) h (.tree _ _), ev_bind, ev_pure, ev_label]

theorem treeAdv_lift {h : (q : C.TreeQ) → Prog C.O (C.TreeSig.R q)} (e : ∀ q, (treeRO C q).lift h = ask (S := C.O) q)
    (strong A qp) : (treeAdv C strong A qp).lift h = (QProg.ofProg C.keyGen).bind fun kp =>
      (QProg.ofProg (vec ((treeToken C kp.1 kp.2).lift h) qp)).bind fun ts => play C strong A kp.2 (ts.toList.map (fixed C)) := by
  simp only [treeAdv, QProg.lift_bind, QProg.lift_ofProg, keyGen_lift, lift_vecs, qlift_back (S := C.O) e]

theorem run_first {m} {β : Type} (H : Fn m) (p : Prog (RO m) α) (g : α → QProg (RO m) m d β) (ψ f) :
    ((QProg.ofProg p).bind g).run H ψ f = p.ev H fun a => (g a).run H ψ f := runK_ofProg_bind ..

theorem run_overwrite (ov) (H : Fn C.P.M) (p : QProg C.O C.P.M d α) (ψ f) :
    (overwrite C ov p).run H ψ f = p.run (ovr ov H) ψ f := by
  simp only [QProg.run, overwrite, runK_bind, QProg.runK_pure]
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => simp only [runK_sim_unif, QProg.runK_unif, ih]
  | query q k ih =>
    simp only [runK_sim_query, ev_bind, ev_pure, ih]
    simp only [QProg.runK, askOver, ovr]
    cases ov q <;> rfl
  | gate U h k ih => simp only [runK_sim_gate, QProg.runK_gate, ih]
  | measure b k ih => simp only [runK_sim_measure, QProg.runK_measure, ih]
  | qquery x put h k ih => simp only [runK_sim_qquery, QProg.runK_qquery, ih]

end Faest.Quantum.Sim
