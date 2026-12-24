import Potluck.Quantum.SimBase
/-! A session with an ideal tree, as a function of its gate hashes. In Game 3 the hidden ones come from
the oracle; the simulator draws them. -/
namespace Faest.Quantum.Sim
open Prog hiding pure bind
open Ctx
open Single (Draft Token sigOf openingOf)
variable {C : Ctx}

structure Raw (C : Ctx) where
  iv : BitVec 128
  /-- the known labels -/
  labs : List C.Key
  len : labs.length = C.P.nmult
  off : C.Key
  /-- the session, given the hashes of the known and of the hidden labels -/
  tok : List (BitVec 10) → Vector C.Ans C.P.nmult → Token C

def hidOf (labs : List C.Key) (off : C.Key) : Vector C.Key C.P.nmult := Vector.ofFn fun e => labs.getD e 0 ^^^ off
def pt (iv : BitVec 128) (X : Vector C.Key C.P.nmult) (e : Fin C.P.nmult) : Query := ⟨.H5, C.h5Input iv e X[e]⟩
def readAt (H : Fn C.P.M) (iv : BitVec 128) (X : Vector C.Key C.P.nmult) : Vector C.Ans C.P.nmult :=
  Vector.ofFn fun e => H (pt iv X e)
def Raw.real (H : Fn C.P.M) (x : Raw C) : Token C := x.tok (C.h5V H x.iv x.labs) (readAt H x.iv (hidOf x.labs x.off))

/-- A session, its IV, its hidden labels and their hashes. -/
abbrev Obs (C : Ctx) := (Token C × BitVec 128) × Vector C.Key C.P.nmult × Vector C.Ans C.P.nmult
def Raw.obs (H : Fn C.P.M) (x : Raw C) (ζ : Vector C.Ans C.P.nmult) : Obs C :=
  ((x.tok (C.h5V H x.iv x.labs) ζ, x.iv), hidOf x.labs x.off, ζ)
def obsOf (k : C.Key) (r : Token C × C.QRec) : Obs C :=
  ((r.1, r.2.masks.iv), hidOf r.2.masks.vals k, Vector.ofFn fun e => r.2.gate e k)

def rawAt (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ans : List C.Ans) (δ : C.Chal) (ivpre iv : BitVec 128)
    (cl : List (List C.Com)) (nodes : List C.Key) (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (Y : C.Cols)
    (u : BitVec C.P.ell) (ub : Vector C.K 10) : Raw C :=
  ⟨iv, C.labels Y, labels_length Y, u.setWidth _, fun hl ζ =>
    let hs := C.gatePairs δ (C.labels Y).zipIdx hl (C.lows ζ)
    let cm := C.cmultOf ub (hs.map (·.1)) (hs.map (·.2))
    (finD H k pk lbl ivpre cl nodes c cm u ub (C.vline (C.liftRows Y) (C.delta δ) (C.bitsToField u))
      (C.vline (C.verifierMasks δ cm Y hl) (C.delta δ) ub), ans)⟩

def rawOf (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (ans : List C.Ans) (ivpre : BitVec 128) (nodes : List C.Key)
    (coms : Vector C.Com C.P.tau) (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) :=
  let iv := ivV H ivpre (lblV H pk)
  let lv := lvV H iv (openingOf C ans) nodes
  rawAt H k pk (lblV H pk) ans (openingOf C ans) ivpre iv (C.openedComs (openingOf C ans) coms lv) nodes c
    (C.verifierCols (openingOf C ans) c (C.streams iv lv))

def raw (n : Nat) (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) : Prog Sig.empty (Raw C) :=
  (C.sampleUntil n).bind fun ans => (bits 128).bind fun ivpre =>
  (vec (bits C.P.lam) (C.revealed (openingOf C ans)).length).bind fun nodes => (vec (bits _) _).bind fun coms =>
  (vec (bits _) _).bind fun c => (bits _).bind fun u =>
  (vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 10).bind fun ub => .pure (rawOf H k pk ans ivpre nodes.toList coms c u ub)

theorem expect_raw (n) (H : Fn C.P.M) (k pk f) : (raw n H k pk).expect f = (C.sampleUntil (S := Sig.empty) n).expect fun ans =>
    avg fun ivpre => avg fun nodes : Vector C.Key (C.revealed (openingOf C ans)).length => avg fun coms => avg fun c =>
      avg fun u => avg fun ub => f (rawOf H k pk ans ivpre nodes.toList coms c u ub) := by
  have g : IsUnif ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) := fun f => by
    simp only [expect_bind, expect_bits, expect_pure]; exact Reg.gf_mk f
  simp only [raw, expect_bind, expect_pure, expect_bits, (isUnif_bits _).vec _ _, g.vec _ _]

theorem raw_congr (n) {H H' : Fn C.P.M} (h : ∀ t i, t ≠ .H5 → H' ⟨t, i⟩ = H ⟨t, i⟩) (k pk) : raw n H' k pk = raw n H k pk := by
  have e1 : finD H' = finD H := by
    unfold finD ch1V ch2V comV
    simp only [h .H1 _ (by decide), h .H21 _ (by decide), h .H22 _ (by decide)]
  have e2 : rawAt H' = rawAt H := by unfold rawAt; rw [e1]
  have e3 : rawOf H' = rawOf H := by
    unfold rawOf ivV lblV lvV uhV
    simp only [e2, h .H0 _ (by decide), h .H4 _ (by decide), h .Hlbl _ (by decide)]
  unfold raw; rw [e3]

theorem pairs_known (H : Fn C.P.M) (iv δ) (off : C.Key) {lab kn : List C.Key} (hl : lab.length = C.P.nmult)
    (hk : kn = lab.zipIdx.map fun (l, e) => if (C.gamma δ).getLsbD e then l ^^^ off else l) :
    pairsV H iv off lab = C.gatePairs δ kn.zipIdx (C.h5V H iv kn) (C.lows (readAt H iv (hidOf kn off))) := by
  subst hk
  apply List.ext_getElem (by simp [pairsV, gatePairs, h5V, lows, hl])
  intro e h1 h2
  have he : e < lab.length := by simpa [pairsV] using h1
  cases hg : (C.gamma δ).getLsbD e <;>
    simp [pairsV, gatePairs, h5V, lows, readAt, pt, hidOf, he, hg, BitVec.xor_assoc]

theorem keyed_raw (hC : C.OK) (H : Fn C.P.M) (k pk lbl ans δ ivpre iv cl nodes) {R : List (List C.Stream)} (hR : C.Shape R) (uhi) :
    (keyedD H k pk lbl ivpre iv cl nodes (C.signerPre R uhi), ans) =
      (rawAt H k pk lbl ans δ ivpre iv cl nodes (C.signerPre R uhi).c (C.verifierCols δ (C.signerPre R uhi).c R)
        (C.signerPre R uhi).u (C.signerPre R uhi).ubar).real H := by
  simp only [keyedD, Raw.real, rawAt]
  rw [pairs_known H iv δ _ (labels_length _) (T3_labels' hC.params hR uhi δ)]
  generalize readAt H iv _ = ζ
  have hlen : (C.h5V H iv (C.labels (C.verifierCols δ (C.signerPre R uhi).c R))).length = C.P.nmult := by
    simp [h5V, labels_length]
  generalize C.h5V H iv _ = hl at hlen
  have cg {V V' v v' c cm u ub} (e1 : V = V') (e2 : v = v') :
      (finD H k pk lbl ivpre cl nodes c cm u ub V v, ans) = (finD H k pk lbl ivpre cl nodes c cm u ub V' v', ans) := by
    rw [e1, e2]
  refine cg (C.eq_vline_of fun i hi => ?_) (C.eq_vline_of fun i hi => ?_) <;> clear cg
  · rw [T3_rows hC.params hR uhi δ, Vector.getElem_ofFn, bitsToField_getElem]
    simp only [Fin.getElem_fin]; grind
  · rw [T3_masks hC.params hR uhi δ hC.tables _ _ hl (fun e he => by
      have g := gatePairs_getD δ (lab := C.labels (C.verifierCols δ (C.signerPre R uhi).c R)) (h := hl)
        (zs := C.lows ζ) (e := e) (by rwa [labels_length]) (by omega) (by simpa [lows] using he)
      rw [g.1, g.2]; split <;> rfl), Vector.getElem_ofFn]
    simp only [Fin.getElem_fin]; grind

theorem token_ideal (hC : C.OK) (H : Fn C.P.M) (k pk f) :
    ((treeToken C k pk).lift C.treeIdeal).ev H f = (raw (2 ^ 32) H k pk).expect fun x => f (x.real H) := by
  rw [ev_treeToken (fun _ => rfl), ev_sample, expect_raw]
  refine expect_congr' fun ans => ?_
  simp only [treeIdeal, bind_eq, pure_eq, ev_bind, ev_pure, ev_bits, ev_vec_bits, ev_treeDraft, rawOf]
  refine avg_congr fun ivpre => avg_congr fun nodes => ?_
  rw [avg_comm]
  refine avg_congr fun coms => ?_
  generalize ivV H ivpre _ = iv
  have hR : C.Shape (C.streams iv (lvV H iv (openingOf C ans) nodes.toList)) := shaped_streams ..
  generalize C.streams iv _ = R at hR
  generalize C.openedComs _ coms _ = cl
  have := reg_signerPre hC.params hC.tables hR (openingOf C ans) fun t =>
    f ((rawAt H k pk (lblV H pk) ans (openingOf C ans) ivpre iv cl nodes.toList t.2.1
      (C.verifierCols (openingOf C ans) t.2.1 R) t.1 t.2.2).real H)
  simp only [avg_prod] at this
  refine Eq.trans ?_ (this.trans (avg_comm _))
  rw [avg_comm]
  refine avg_congr fun hid => avg_congr fun uhi => ?_
  rw [keyed_raw hC H k pk _ ans (openingOf C ans) _ _ _ _ (hR.setHid _ hid), verifierCols_setHid]

/-! ## The simulator -/

def simObs (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (ans : List C.Ans) (Δ : C.K) (ivpre iv : BitVec 128)
    (cl : List (List C.Com)) (nodes : List C.Key) (coms : Vector C.Com C.P.tau) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (cm : Vector (BitVec C.P.nmult) 10) (rc : C.Recon) (hl : List (BitVec 10)) (ch1 : C.Ch1)
    (x : BitVec C.P.ell × Vector C.K 6 × Vector C.K 4) (tail : Vector C.Ans C.P.nmult) : Obs C :=
  let vt := C.dTilde ch1 rc Δ x.2.2
  let ch2 := ch2V H ch1 x.2.2 vt x.1
  let a0 := C.owfVerify pk x.1 rc.Q rc.qbar ch2 Δ x.2.1
  (((⟨⟨ivpre, cl, c, cm, x.1, x.2.2, vt, ch2⟩, #v[a0] ++ x.2.1, nodes⟩, ans), iv),
    hidOf (rc.labels.map (· ^^^ x.1.setWidth _)) k,
    C.gv (C.unmask pk (C.ext pk.x k) rc Δ ch1 ch2 ⟨ivpre, iv, rc.com, c, cm, x.2.2, vt, x.1, a0, x.2.1, coms, nodes, rc.labels⟩)
      hl (cm, tail))

/-- The masks map bijectively to `(d, a, ũ)`, also when the second challenge depends on `d` and `ũ`. -/
theorem avg_staged (pk w Q qbar Δ ch1) (c2 : BitVec C.P.ell → Vector C.K 4 → C.Ch2) (g) :
    (avg fun p : BitVec C.P.ell × Vector C.K 10 =>
      g (C.simMap pk w Q qbar Δ ch1 (c2 (w ^^^ p.1) (C.voleHash ch1 (C.bitsToField p.1) p.2)) p)) = avg g := by
  refine avg_inj_card _ (by simp [← Nat.pow_add]) (fun p p' e => ?_) g
  have e' := e
  simp only [simMap, Prod.mk.injEq] at e'
  rw [e'.1, e'.2.2] at e
  exact C.simMap_injective pk w Q qbar Δ ch1 _ p p' e

theorem hid_eq {labs : List C.Key} (hlen : labs.length = C.P.nmult) {w : BitVec C.P.ell} {k : C.Key} (h : w.setWidth _ = k)
    (u : BitVec C.P.ell) : hidOf (labs.map (· ^^^ (w ^^^ u).setWidth _)) k = hidOf labs (u.setWidth _) := by
  apply Vector.ext; intro e he
  simp [hidOf, hlen, h]
  rw [BitVec.xor_assoc, BitVec.xor_comm _ k, bv_xor_cancel_left]

theorem simObs_eq {top} (hcs : C.CSOK top) {k pk} (hk : C.validKey pk k = true) (H : Fn C.P.M) (ans Δ ivpre iv cl nodes coms c cm)
    (rc : C.Recon) (hl ch1 tail) {ch2 p x} (hx : C.simMap pk (C.ext pk.x k) rc.Q rc.qbar Δ ch1 ch2 p = x)
    (h2 : ch2V H ch1 x.2.2 (C.dTilde ch1 rc Δ x.2.2) x.1 = ch2) :
    simObs H k pk ans Δ ivpre iv cl nodes coms c cm rc hl ch1 x tail =
      (((⟨⟨ivpre, cl, c, cm, x.1, x.2.2, C.dTilde ch1 rc Δ x.2.2, ch2⟩,
        C.owfProve pk (C.ext pk.x k) (C.vline rc.Q Δ (C.bitsToField p.1)) p.2 (C.vline rc.qbar Δ p.2) ch2, nodes⟩, ans), iv),
        hidOf (rc.labels.map (· ^^^ x.1.setWidth _)) k, C.gv p.2 hl (cm, tail)) := by
  have a0 := simMap_a0 hcs hk rc.Q rc.qbar Δ ch1 ch2 p
  have un := unmask_simMap pk (C.ext pk.x k) rc Δ ch1 ch2 p
  have tl : x.2.1 = tail6 (C.owfProve pk (C.ext pk.x k) (C.vline rc.Q Δ (C.bitsToField p.1)) p.2 (C.vline rc.qbar Δ p.2) ch2) := by
    simp only [← hx, simMap]
  rw [hx] at a0 un
  generalize C.owfProve pk (C.ext pk.x k) (C.vline rc.Q Δ (C.bitsToField p.1)) p.2 (C.vline rc.qbar Δ p.2) ch2 = a at a0 tl
  have ha := Single.Ideal.head_tail a
  rw [← tl, a0] at ha
  have un' := fun vt a0 => un ⟨ivpre, iv, rc.com, c, cm, x.2.2, vt, x.1, a0, x.2.1, coms, nodes, rc.labels⟩ rfl rfl rfl
  simp only [simObs, h2, un', ha]

theorem sim_masks (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (H : Fn C.P.M) (lbl ans Δ ivpre iv cl nodes coms c cm)
    (rc : C.Recon) (hlen : rc.labels.length = C.P.nmult) (hl) (f : Obs C → Rat) :
    (avg fun x => avg fun tail =>
      f (simObs H k pk ans Δ ivpre iv cl nodes coms c cm rc hl (ch1V H lbl (C.comV H cl) ivpre c cm) x tail)) =
    avg fun p : BitVec C.P.ell × Vector C.K 10 => avg fun tail =>
      f (((finD H k pk lbl ivpre cl nodes c cm p.1 p.2 (C.vline rc.Q Δ (C.bitsToField p.1)) (C.vline rc.qbar Δ p.2), ans), iv),
        hidOf rc.labels (p.1.setWidth _), C.gv p.2 hl (cm, tail)) := by
  obtain ⟨top, hcs⟩ := hC.cs
  simp only [finD, simMap_vt]
  generalize ch1V H lbl _ ivpre c cm = ch1
  rw [← avg_staged pk (C.ext pk.x k) rc.Q rc.qbar Δ ch1 fun d ut => ch2V H ch1 ut (C.dTilde ch1 rc Δ ut) d]
  refine avg_congr fun p => avg_congr fun tail => congrArg f ?_
  rw [simObs_eq hcs hk H ans Δ ivpre iv cl nodes coms c cm rc hl ch1 tail rfl (by simp only [simMap])]
  simp only [simMap, hid_eq hlen (hcs.ext_prefix _ _)]

theorem ev_simDraft (H : Fn C.P.M) (k pk lbl δ ans ivpre nodes) (f : Obs C → Rat) :
    ((simDraft C pk lbl δ (ivpre, nodes)).ev H fun r => f (obsOf k ((r.1, ans), r.2))) =
    avg fun coms => avg fun c => avg fun cm => avg fun x => avg fun tail =>
      let iv := ivV H ivpre lbl
      let cl := C.openedComs δ coms (lvV H iv δ nodes)
      let Y := C.verifierCols δ c (C.streams iv (lvV H iv δ nodes))
      f (simObs H k pk ans (C.delta δ) ivpre iv cl nodes coms c cm
        ⟨C.comV H cl, C.liftRows Y, C.verifierMasks δ cm Y (C.h5V H iv (C.labels Y)), C.labels Y⟩
        (C.h5V H iv (C.labels Y)) (ch1V H lbl (C.comV H cl) ivpre c cm) x tail) := by
  simp only [simDraft, reconstruct, bind_eq, pure_eq, ev_bind, ev_pure, ev_bits, ev_vec_bits, (eUnif_gf _).vec _ H,
    sev_hash, sev_uhash, sev_hashComs, sev_h5, avg_prod]
  rfl

theorem token_sim (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (H : Fn C.P.M) (f : Obs C → Rat) :
    (((simToken C pk).lift C.sprAnswer).ev H fun r => f (obsOf k r)) =
      (raw (2 ^ 32) H k pk).expect fun x => avg fun ζ => f (x.obs H ζ) := by
  unfold simToken
  generalize 2 ^ 32 = n
  simp only [bind_eq, pure_eq, lift_bind, lift_pure, lift_back (S := C.O) (g := C.sprRO) (h := C.sprAnswer) fun _ => rfl,
    sampleUntil_lift, lift_ask (S := C.SprSig) C.sprAnswer (.new _ _), ev_bind, ev_pure, ev_label, ev_sample, expect_raw]
  refine expect_congr' fun ans => ?_
  simp only [sprAnswer, bind_eq, pure_eq, ev_bind, ev_pure, ev_bits, ev_vec_bits, ev_simDraft, rawOf]
  refine avg_congr fun ivpre => avg_congr fun nodes => avg_congr fun coms => avg_congr fun c => ?_
  generalize C.verifierCols _ c _ = Y
  generalize C.openedComs _ coms _ = cl
  generalize ivV H ivpre _ = iv
  refine (avg_congr fun cm => sim_masks hC hk H _ _ _ _ _ _ _ _ _ _ _ (labels_length Y) _ f).trans ?_
  rw [avg_comm, avg_prod]
  refine avg_congr fun u => avg_congr fun ub => Eq.trans ?_ (gv_reg ub (C.h5V H iv (C.labels Y)) _)
  rw [avg_prod]
  refine avg_congr fun cm => avg_congr fun tail => ?_
  simp only [Raw.obs, rawAt, cmult_gv _ ub (labels_length Y) (hl := C.h5V H iv (C.labels Y)) (by simp [h5V, labels_length])]

end Faest.Quantum.Sim
