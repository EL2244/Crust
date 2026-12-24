import Faest.Proof.G2SimCore
import Faest.Proof.G2SimLift
import Faest.Proof.VoleReg
import Faest.Proof.TreeLeaves
/-! `G₂ = G_sim`: with ideal tree outputs, the keyed signer and the simulator are equivalent. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx} {σ : Type}

/-- The part after the commitment hash. -/
theorem g2_inner (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true)
    (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (ivpre iv : BitVec 128) (com : C.Mu)
    (coms : Vector C.Com C.P.tau) (nodes : List C.Key) {R : List (List C.Stream)} (hR : C.Shape R)
    (h : Handler C.O Sig.empty σ) (s : σ) (f : Transcript C → σ → Rat) :
    (avg fun p : Vector C.Stream C.P.tau × BitVec (10 * C.P.w) =>
      let pre := C.signerPre (C.setHid R δ p.1) p.2
      let known := (C.labels pre.Y).zipIdx.map fun (l, e) =>
        if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l
      HW h (mapList (fun (le : C.Key × Nat) => (C.h5 iv le.2 le.1).bind fun x => (bits 10).bind fun ζ =>
          .pure (if (C.gamma δ).getLsbD le.2 then (ζ, x) else (x, ζ))) known.zipIdx) s
        fun hs s' => f (C.treeT k pk ch1 ch2 ivpre iv com coms nodes pre known hs) s') =
    avg fun c => avg fun cm => avg fun x =>
      HW h (mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1)
          (C.labels (C.verifierCols δ c R)).zipIdx) s
        fun hl s' => f (C.simT pk δ ch1 ch2 ivpre iv com coms nodes R c cm x hl) s' := by
  let Ψ (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (cm : Vector (BitVec C.P.nmult) 10)
      (hl : List (BitVec 10)) (p : BitVec C.P.ell × Vector C.K 10) :=
    C.simMap pk (C.ext pk.x k) (C.liftRows (C.verifierCols δ c R))
      (C.verifierMasks δ cm (C.verifierCols δ c R) hl) (C.delta δ) ch1 ch2 p
  let G (t : BitVec C.P.ell × Vector (BitVec C.P.ell) (C.P.tau - 1) × Vector C.K 10) : Rat :=
    HW h (mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1)
        (C.labels (C.verifierCols δ t.2.1 R)).zipIdx) s
      fun hl s' => avg fun cm =>
        f (C.simT pk δ ch1 ch2 ivpre iv com coms nodes R t.2.1 cm (Ψ t.2.1 cm hl (t.1, t.2.2)) hl) s'
  refine Eq.trans (avg_congr fun p => ?_) ((reg_signerPre hC.params hC.tables hR δ G).trans ?_)
  · have hR' := hR.setHid δ p.1
    simp only [← T3_labels' hC.params hR' p.2 δ]
    rw [HW_mapList_bits (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1)
      fun le x ζ => if (C.gamma δ).getLsbD le.2 then (ζ, x) else (x, ζ)]
    simp only [G, ← verifierCols_setHid δ _ R p.1]
    refine HW_congr_on (all_mapList_length _ _) _ fun hl s' hlen => ?_
    rw [List.length_zipIdx, labels_length] at hlen
    have hn : (C.labels (C.verifierCols δ (C.signerPre (C.setHid R δ p.1) p.2).c
      (C.setHid R δ p.1))).zipIdx.length = C.P.nmult := by rw [List.length_zipIdx, labels_length]
    refine Eq.trans (avg_congr fun zs => ?_)
      (cmult_reg δ (C.signerPre (C.setHid R δ p.1) p.2).ubar hn (labels_length (C.verifierCols δ
        (C.signerPre (C.setHid R δ p.1) p.2).c (C.setHid R δ p.1))) hlen _)
    have := treeT_eq_simT hC hk δ ch1 ch2 ivpre iv com coms nodes hR' p.2
      (C.gatePairs δ (C.labels (C.verifierCols δ (C.signerPre (C.setHid R δ p.1) p.2).c
        (C.setHid R δ p.1))).zipIdx hl zs.toList) hl (fun e he => by
          have g := gatePairs_getD δ (lab := C.labels (C.verifierCols δ
            (C.signerPre (C.setHid R δ p.1) p.2).c (C.setHid R δ p.1))) (h := hl) (zs := zs.toList)
            (e := e) (by rwa [labels_length]) (by omega) (by rw [Vector.length_toList]; omega)
          rw [g.1, g.2]; split <;> rfl)
    refine (congrArg (f · s') this).trans ?_
    simp only [simT, Ψ, verifierCols_setHid]
  · rw [avg_prod]
    simp only [avg_prod (α := Vector (BitVec C.P.ell) (C.P.tau - 1))]
    rw [avg_comm]
    refine avg_congr fun c => ?_
    simp only [G, ← HW_avg]
    refine HW_congr _ _ fun hl s' => ?_
    refine Eq.trans (avg_congr fun u => avg_comm _) ?_
    rw [avg_comm]
    refine avg_congr fun cm => ?_
    rw [← avg_prod fun p : BitVec C.P.ell × Vector C.K 10 =>
      f (C.simT pk δ ch1 ch2 ivpre iv com coms nodes R c cm (Ψ c cm hl p) hl) s']
    exact C.avg_simMap _ _ _ _ _ _ _ fun x =>
      f (C.simT pk δ ch1 ch2 ivpre iv com coms nodes R c cm x hl) s'

theorem body_equiv (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true)
    (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) :
    HEquiv ((C.treeIdeal (.tree mu δ)).bind (C.treeBody k pk mu δ ch1 ch2))
      (C.simBody pk mu δ ch1 ch2) := by
  intro σ h s f
  simp only [treeIdeal, treeBody, simBody, reconstruct, bind_eq, pure_eq, bind_assoc', pure_bind',
    HW_bind (p := bits _), HW_bind (p := vec _ _), HW_bits, (hUnif_bits _).vec _ σ h,
    (hUnif_gf _).vec _ σ h]
  refine avg_congr fun ivpre => avg_congr fun nodes => ?_
  rw [avg_comm]
  refine avg_congr fun coms => ?_
  simp only [HW_bind (p := C.hash _ _ _), HW_bind (p := C.uhash _), HW_bind (p := C.hashComs _)]
  simp only [← HW_avg (p := C.hash _ _ _), ← HW_avg (p := C.uhash _), ← HW_avg (p := C.hashComs _)]
  refine HW_congr _ _ fun iv s => HW_congr _ _ fun uh s => HW_congr _ _ fun com s => ?_
  have := g2_inner hC hk δ ch1 ch2 ivpre iv com coms nodes.toList
    (R := C.streams iv (C.leaves uh iv (C.openedKeys iv δ nodes.toList))) (shaped_streams ..) h s f
  rw [avg_prod, avg_comm] at this
  simp only [avg_prod (α := BitVec C.P.ell), avg_prod (α := Vector C.K 6)] at this
  simp only [HW_bind, HW_pure]
  exact this

/-- The body that `treeAdv` passes to `simRun`. -/
abbrev treeAdvBody (k : C.Key) (pk : PK C.P) : Body C C.TreeSig := fun mu δ ch1 ch2 st =>
  (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
    C.run (fun q => ask (S := C.TreeSig) (.ro q)) (C.treeBody k pk mu δ ch1 ch2 o) st

/-- Per-key form: the ideal-world run of `treeAdv` is equivalent to the simulated game. -/
theorem simRun_ideal_equiv (hC : C.OK) (A : C.Forger) {k : C.Key} {pk : PK C.P}
    (hk : C.validKey pk k = true) :
    HEquiv ((C.simRun (fun q => ask (S := C.TreeSig) (.ro q)) pk (treeAdvBody k pk) A).lift C.treeIdeal)
      (C.simGame A pk) := by
  simp only [simRun_lift, lift_bind, run_lift]
  refine simRun_equiv _ pk (fun mu δ c1 c2 st => ?_) A
  have := (body_equiv hC hk mu δ c1 c2).simulate (C.logged (ask (S := C.O))) st
  refine fun τ h t f => Eq.trans ?_ (this τ h t f)
  congr 1
  refine Eq.trans (congrArg (Prog.bind · _) (lift_ask (S := C.TreeSig) C.treeIdeal (TreeQ.tree mu δ))) ?_
  simp only [treeIdeal, bind_eq, pure_eq, bind_assoc', pure_bind', simulate_bind, simulate_bits,
    simulate_vec (simulate_bits _ _ _)]
  rfl

theorem simRun_ideal_eq (hC : C.OK) (A : C.Forger) {k : C.Key} {pk : PK C.P}
    (hk : C.validKey pk k = true) (c f) :
    wp ((C.simRun (fun q => ask (S := C.TreeSig) (.ro q)) pk (treeAdvBody k pk) A).lift C.treeIdeal) c f
      = wp (C.simGame A pk) c f :=
  (simRun_ideal_equiv hC A hk).wp c f

theorem treeIdeal_eq_sim (hC : C.OK) (A : C.Forger) :
    probROM ((C.treeAdv A).lift C.treeIdeal) =
      (C.keyGen (S := Sig.empty)).expect fun kp =>
        wp (C.simGame A kp.2) [] fun r => ind (C.simEvent kp.1 r.1 = true) := by
  rw [probROM_eq]
  simp only [treeAdv, bind_eq, pure_eq, lift_bind, keyGen_lift, lift_pure]
  rw [wp_keyGen_bind]
  refine expect_congr_on keyGen_valid_g2 fun kp hk => ?_
  rw [wp_bind]
  exact simRun_ideal_eq hC A hk _ _

end Ctx
end Faest
