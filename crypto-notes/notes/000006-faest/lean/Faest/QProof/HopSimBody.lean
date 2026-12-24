import Faest.QProof.HopSimCore
/-! The two bodies agree in distribution for every fixed oracle, once gates are read at the key. -/
namespace Faest
open Prog
namespace SimQ
variable {m : Nat} {α β : Type} (H : Fn m)

theorem ev_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) (f : β → Rat) :
    (p.bind g).ev H f = p.ev H fun a => (g a).ev H f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [unif_bind, Prog.ev, ih]
  | query q k ih => simp only [query_bind, Prog.ev, ih]
theorem ev_pure (a : α) (f : α → Rat) : (Prog.pure a : Prog (RO m) α).ev H f = f a := rfl

def hH : Handler (RO m) Sig.empty Unit := fun q _ => .pure (H q, ())
theorem ev_eq (p : Prog (RO m) α) (f : α → Rat) : p.ev H f = HW (hH H) p () fun a _ => f a := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev, ih, HW, simulate_unif, expect_unif]
  | query q k ih => simp only [Prog.ev, ih]; rfl
theorem ev_unif [Enum α] {p : Prog (RO m) α} (h : HUnif p) (f : α → Rat) : p.ev H f = avg f := by
  rw [ev_eq, h]
theorem ev_mapList (g : α → Prog (RO m) β) (v : α → β) (hg : ∀ a f, (g a).ev H f = f (v a)) (l : List α)
    (f : List β → Rat) : (mapList g l).ev H f = f (l.map v) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [mapList, ev_bind, hg, ih, ev_pure, List.map_cons]
end SimQ

namespace Ctx
open SimQ
variable {C : Ctx} (H : Fn C.P.M)

theorem sev_hash (t i n) (f : BitVec n → Rat) : (C.hash t i n).ev H f = f ((H ⟨t, i⟩).setWidth n) := rfl
def uhV (C : Ctx) (H : Fn C.P.M) (iv : BitVec 128) : BitVec (3 * C.P.lam) :=
  if C.P.em then 0 else (H ⟨.H0, toBits iv⟩).setWidth _
theorem sev_uhash (iv) (f) : (C.uhash iv).ev H f = f (C.uhV H iv) := by
  unfold uhash uhV; split <;> rfl
def comV (C : Ctx) (H : Fn C.P.M) (l : List (List C.Com)) : C.Mu :=
  (H ⟨.H1, bitsL (l.map fun x => (H ⟨.H1, bitsL x⟩).setWidth (2 * C.P.lam))⟩).setWidth _
theorem sev_hashComs (l) (f) : (C.hashComs l).ev H f = f (C.comV H l) := by
  unfold hashComs
  rw [ev_bind, ev_mapList H _ _ fun _ _ => sev_hash H _ _ _ _]; rfl
def h5V (C : Ctx) (H : Fn C.P.M) (iv : BitVec 128) (lab : List C.Key) : List (BitVec 10) :=
  lab.zipIdx.map fun le => (H ⟨.H5, C.h5Input iv le.2 le.1⟩).setWidth 10
theorem sev_h5 (iv) (lab : List C.Key) (f) :
    (mapList (fun le : C.Key × Nat => C.h5 iv le.2 le.1) lab.zipIdx).ev H f = f (C.h5V H iv lab) :=
  ev_mapList H _ _ (fun _ _ => rfl) _ _
theorem sev_gates (iv δ) (lab : List C.Key) (hl : lab.length = C.P.nmult) (tail : Vector C.Ans C.P.nmult) (f) :
    (mapList (fun le : C.Key × Nat => (C.h5 iv le.2 le.1).bind fun h =>
      .pure (if (C.gamma δ).getLsbD le.2 then ((tail.getD le.2 0).setWidth 10, h)
        else (h, (tail.getD le.2 0).setWidth 10))) lab.zipIdx).ev H f =
      f (C.gatePairs δ lab.zipIdx (C.h5V H iv lab) (C.lows tail)) := by
  rw [ev_mapList H _ (fun le => if (C.gamma δ).getLsbD le.2 then
    ((tail.getD le.2 0).setWidth 10, (H ⟨.H5, C.h5Input iv le.2 le.1⟩).setWidth 10)
    else ((H ⟨.H5, C.h5Input iv le.2 le.1⟩).setWidth 10, (tail.getD le.2 0).setWidth 10)) fun _ _ => rfl]
  congr 1
  apply List.ext_getElem (by simp [gatePairs, h5V, lows, hl])
  intro e h1 h2
  have he : e < C.P.nmult := by simpa [hl] using h1
  simp [gatePairs, h5V, lows, vec_getD_eq _ _ he]

/-- A gate read at the key `k` only. -/
def normG (C : Ctx) (k : C.Key) (g : C.Gate) : C.Gate := fun e _ => if e < C.P.nmult then g e k else 0
def vecG (C : Ctx) (v : Vector C.Ans C.P.nmult) : C.Gate := fun e _ => v.getD e 0

theorem normG_eq (k) (g : C.Gate) (v : Vector C.Ans C.P.nmult) (h : ∀ e (he : e < C.P.nmult), g e k = v[e]) :
    C.normG k g = C.vecG v := by
  funext e k'
  unfold normG vecG
  split
  · rename_i he; rw [h e he, vec_getD_eq _ _ he]
  · rename_i he; simp [Vector.getD, Array.getD, he]

theorem sim_inner (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true)
    (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (ivpre iv : BitVec 128) (com : C.Mu)
    (coms : Vector C.Com C.P.tau) (nodes : List C.Key) {R : List (List C.Stream)} (hR : C.Shape R)
    (f : Transcript C → C.Gate → Rat) :
    (avg fun p : Vector C.Stream C.P.tau × BitVec (10 * C.P.w) => avg fun tail =>
      let pre := C.signerPre (C.setHid R δ p.1) p.2
      let known := (C.labels pre.Y).zipIdx.map fun (l, e) =>
        if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l
      f (C.treeT k pk ch1 ch2 ivpre iv com coms nodes pre known
        (C.gatePairs δ known.zipIdx (C.h5V H iv known) (C.lows tail))) (C.vecG tail)) =
    avg fun c => avg fun cm => avg fun x => avg fun tail =>
      let Y := C.verifierCols δ c R
      let hl := C.h5V H iv (C.labels Y)
      let t := C.simT pk δ ch1 ch2 ivpre iv com coms nodes R c cm x hl
      f t (C.vecG (C.gv (C.unmask pk (C.ext pk.x k)
        ⟨com, C.liftRows Y, C.verifierMasks δ cm Y hl, C.labels Y⟩ (C.delta δ) ch1 ch2 t) hl (cm, tail))) := by
  let hl (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) := C.h5V H iv (C.labels (C.verifierCols δ c R))
  have hlen : ∀ c, (hl c).length = C.P.nmult := fun c => by simp [hl, h5V, labels_length]
  let Ψ (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (cm : Vector (BitVec C.P.nmult) 10)
      (p : BitVec C.P.ell × Vector C.K 10) :=
    C.simMap pk (C.ext pk.x k) (C.liftRows (C.verifierCols δ c R))
      (C.verifierMasks δ cm (C.verifierCols δ c R) (hl c)) (C.delta δ) ch1 ch2 p
  let G (t : BitVec C.P.ell × Vector (BitVec C.P.ell) (C.P.tau - 1) × Vector C.K 10) : Rat :=
    avg fun cm => avg fun tail =>
      f (C.simT pk δ ch1 ch2 ivpre iv com coms nodes R t.2.1 cm (Ψ t.2.1 cm (t.1, t.2.2)) (hl t.2.1))
        (C.vecG (C.gv t.2.2 (hl t.2.1) (cm, tail)))
  refine Eq.trans (avg_congr fun p => ?_) ((reg_signerPre hC.params hC.tables hR δ G).trans ?_)
  · have hR' := hR.setHid δ p.1
    simp only [← T3_labels' hC.params hR' p.2 δ]
    simp only [G, verifierCols_setHid]
    generalize hpre : C.signerPre (C.setHid R δ p.1) p.2 = pre
    rw [← gv_reg pre.ubar (hl pre.c), avg_prod]
    refine avg_congr fun cm => avg_congr fun tail => ?_
    congr 1
    have e := cmult_gv δ pre.ubar (labels_length (C.verifierCols δ pre.c R)) (hlen pre.c) (cm, tail)
    have hz : (C.lows (C.gv pre.ubar (hl pre.c) (cm, tail))).length = C.P.nmult := by simp [lows]
    generalize C.lows (C.gv pre.ubar (hl pre.c) (cm, tail)) = zs at e hz
    have := treeT_eq_simT hC hk δ ch1 ch2 ivpre iv com coms nodes hR' p.2
      (C.gatePairs δ (C.labels (C.verifierCols δ pre.c R)).zipIdx (hl pre.c) zs) (hl pre.c) (fun e he => by
        have g := gatePairs_getD δ (lab := C.labels (C.verifierCols δ pre.c R)) (h := hl pre.c) (zs := zs)
          (e := e) (by rwa [labels_length]) (by rw [hlen]; exact he) (by omega)
        rw [g.1, g.2]; split <;> rfl)
    simp only [hpre, verifierCols_setHid, e] at this
    refine this.trans ?_
    simp only [simT, Ψ, verifierCols_setHid]
  · rw [avg_prod]
    simp only [avg_prod (α := Vector (BitVec C.P.ell) (C.P.tau - 1))]
    rw [avg_comm]
    refine avg_congr fun c => ?_
    simp only [G]
    refine Eq.trans (avg_congr fun u => avg_comm _) ?_
    rw [avg_comm]
    refine avg_congr fun cm => ?_
    rw [← avg_prod fun p : BitVec C.P.ell × Vector C.K 10 => avg fun tail =>
      f (C.simT pk δ ch1 ch2 ivpre iv com coms nodes R c cm (Ψ c cm p) (hl c))
        (C.vecG (C.gv p.2 (hl c) (cm, tail)))]
    refine Eq.trans (avg_congr fun p => ?_) (C.avg_simMap pk (C.ext pk.x k) (C.liftRows (C.verifierCols δ c R))
      (C.verifierMasks δ cm (C.verifierCols δ c R) (hl c)) (C.delta δ) ch1 ch2 _)
    rw [unmask_simMap pk (C.ext pk.x k) ⟨com, _, _, _⟩ (C.delta δ) ch1 ch2 p _ rfl rfl rfl]

theorem body_ev (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true)
    (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (f : Transcript C → C.Gate → Rat) :
    (C.body4 k pk mu δ ch1 ch2).ev H (fun r => f r.1 (C.normG k r.2)) =
      (C.qSimBody pk mu δ ch1 ch2).ev H fun r => f r.1 (C.normG k r.2) := by
  have n1 : ∀ tail : Vector C.Ans C.P.nmult, C.normG k (fun e _ => tail.getD e 0) = C.vecG tail :=
    fun tail => normG_eq k _ _ fun e he => vec_getD_eq _ _ he _
  have n2 : ∀ cm (ub : C.Key → Vector C.K 10) (hl : List (BitVec 10)) (tail : Vector C.Ans C.P.nmult),
      C.normG k (fun e k' => C.gateValue cm (ub k') (hl.getD e 0) (tail.getD e 0) e) =
        C.vecG (C.gv (ub k) hl (cm, tail)) :=
    fun cm ub hl tail => normG_eq k _ _ fun e he => by simp only [gv, Vector.getElem_ofFn]
  have kl : ∀ (Y : C.Cols) (g : C.Key × Nat → C.Key), ((C.labels Y).zipIdx.map g).length = C.P.nmult :=
    fun Y g => by simp [labels_length]
  simp only [body4, qSimBody, reconstruct, bind_eq, pure_eq, bind_assoc', pure_bind', ev_bind, ev_pure,
    ev_unif H (hUnif_bits _), ev_unif H ((hUnif_bits _).vec _), ev_unif H ((hUnif_gf _).vec _),
    sev_hash, sev_uhash, sev_hashComs, sev_h5, sev_gates H _ _ _ (kl _ _), n1]
  refine avg_congr fun ivpre => avg_congr fun nodes => ?_
  rw [avg_comm]
  refine avg_congr fun coms => ?_
  generalize (H ⟨.H4, C.zH4 ivpre mu⟩).setWidth 128 = iv
  generalize C.uhV H iv = uh
  generalize C.comV H _ = com
  have := sim_inner H hC hk δ ch1 ch2 ivpre iv com coms nodes.toList
    (R := C.streams iv (C.leaves uh iv (C.openedKeys iv δ nodes.toList))) (shaped_streams ..) f
  rw [avg_prod, avg_comm] at this
  simp only [avg_prod (α := BitVec C.P.ell), avg_prod (α := Vector C.K 6)] at this
  refine this.trans (avg_congr fun c => avg_congr fun cm => avg_congr fun d => avg_congr fun a =>
    avg_congr fun ut => avg_congr fun tail => ?_)
  exact congrArg (f _) (n2 cm (fun k' => C.unmask pk (C.ext pk.x k') _ _ ch1 ch2 _) _ tail).symm

end Ctx
end Faest
