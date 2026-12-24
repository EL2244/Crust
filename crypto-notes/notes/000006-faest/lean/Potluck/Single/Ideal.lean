import Potluck.Single.Count
import Faest.Proof.G2Sim
/-! With a uniform hidden tree, the keyed signer and the simulator are equivalent. The first two
challenges come from the oracle, so the masks are spent in stages. -/
namespace Faest.Single
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {σ : Type}
namespace Ideal

theorem staged {S : Sig} {h : Handler S Sig.empty σ} {P D A U X : Type} [Enum P] [Enum D] [Enum A] [Enum U] (c0 : X)
    (d : P → D) (u : P → U) (a : X → P → A) (hcard : card P = card (D × A × U))
    (hinj : ∀ c p p', (d p, a c p, u p) = (d p', a c p', u p') → p = p') (m : D → U → Prog S X)
    (F : D → U → X → A → σ → Rat) (s : σ) :
    avg (fun p => HW h (m (d p) (u p)) s fun c s' => F (d p) (u p) c (a c p) s') =
      avg fun d => avg fun u => HW h (m d u) s fun c s' => avg fun a => F d u c a s' := by
  obtain ⟨inv, hi⟩ := Classical.skolem.1 (surj_of_inj_card hcard (hinj c0))
  have hd (x) : d (inv x) = x.1 := congrArg (·.1) (hi x)
  have hu (x) : u (inv x) = x.2.2 := congrArg (·.2.2) (hi x)
  have inj (x y) (e : inv x = inv y) : x = y := (hi x).symm.trans (e ▸ hi y)
  rw [← avg_inj_card inv hcard.symm inj, avg_prod]
  refine avg_congr fun x => ?_
  rw [avg_prod, avg_comm]
  refine avg_congr fun y => ?_
  simp only [hd, hu, ← HW_avg]
  refine HW_congr _ _ fun c s' => avg_inj (fun z => a c (inv (x, z, y))) (fun z z' e => ?_) fun z => F x y c z s'
  exact congrArg (·.2.1) (inj (x, z, y) (x, z', y) (hinj c _ _ (by simp only [hd, hu]; exact congrArg (x, ·, y) e)))

/-- Up to the first challenge, for any continuation `K`. -/
theorem gates (hC : C.OK) (δ : C.Chal) (iv : BitVec 128) {R : List (List C.Stream)} (hR : C.Shape R)
    (h : Handler C.O Sig.empty σ) (s : σ)
    (K : Vector (BitVec C.P.ell) (C.P.tau - 1) → Vector (BitVec C.P.nmult) 10 → List C.Key →
      BitVec C.P.ell → Vector C.K 10 → Vector C.K C.P.ell → Vector C.K 10 → σ → Rat) :
    (avg fun p : Vector C.Stream C.P.tau × BitVec (10 * C.P.w) =>
      let pre := C.signerPre (C.setHid R δ p.1) p.2
      let known := (C.labels pre.Y).zipIdx.map fun (l, e) =>
        if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l
      HW h (mapList (fun (le : C.Key × Nat) => (C.h5 iv le.2 le.1).bind fun x => (bits 10).bind fun ζ =>
          .pure (if (C.gamma δ).getLsbD le.2 then (ζ, x) else (x, ζ))) known.zipIdx) s
        fun hs s' => K pre.c (C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))) known pre.u pre.ubar
          (C.liftRows pre.Y) (C.maskShares pre.Y (C.gateRow (hs.map (·.1)))) s') =
    avg fun c => avg fun cm =>
      HW h (mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) (C.labels (C.verifierCols δ c R)).zipIdx) s
        fun hl s' => avg fun p : BitVec C.P.ell × Vector C.K 10 => K c cm (C.labels (C.verifierCols δ c R)) p.1 p.2
          (C.vline (C.liftRows (C.verifierCols δ c R)) (C.delta δ) (C.bitsToField p.1))
          (C.vline (C.verifierMasks δ cm (C.verifierCols δ c R) hl) (C.delta δ) p.2) s' := by
  let G (t : BitVec C.P.ell × Vector (BitVec C.P.ell) (C.P.tau - 1) × Vector C.K 10) : Rat :=
    HW h (mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) (C.labels (C.verifierCols δ t.2.1 R)).zipIdx) s
      fun hl s' => avg fun cm => K t.2.1 cm (C.labels (C.verifierCols δ t.2.1 R)) t.1 t.2.2
          (C.vline (C.liftRows (C.verifierCols δ t.2.1 R)) (C.delta δ) (C.bitsToField t.1))
          (C.vline (C.verifierMasks δ cm (C.verifierCols δ t.2.1 R) hl) (C.delta δ) t.2.2) s'
  refine Eq.trans (avg_congr fun p => ?_) ((reg_signerPre hC.params hC.tables hR δ G).trans ?_)
  · have hR' := hR.setHid δ p.1
    simp only [← T3_labels' hC.params hR' p.2 δ]
    rw [HW_mapList_bits (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1)
      fun le x ζ => if (C.gamma δ).getLsbD le.2 then (ζ, x) else (x, ζ)]
    simp only [G, ← verifierCols_setHid δ _ R p.1]
    generalize C.setHid R δ p.1 = R' at hR'
    refine HW_congr_on (all_mapList_length _ _) _ fun hl s' hlen => ?_
    rw [List.length_zipIdx, labels_length] at hlen
    have hn : (C.labels (C.verifierCols δ (C.signerPre R' p.2).c R')).zipIdx.length = C.P.nmult := by
      rw [List.length_zipIdx, labels_length]
    refine Eq.trans (avg_congr fun zs => ?_)
      (cmult_reg δ (C.signerPre R' p.2).ubar hn (labels_length (C.verifierCols δ (C.signerPre R' p.2).c R')) hlen _)
    have cg {V V' v v' c cm l u ub} (e1 : V = V') (e2 : v = v') : K c cm l u ub V v s' = K c cm l u ub V' v' s' := by
      rw [e1, e2]
    refine cg (C.eq_vline_of fun i hi => ?_) (C.eq_vline_of fun i hi => ?_)
    · rw [T3_rows hC.params hR' p.2 δ, Vector.getElem_ofFn, bitsToField_getElem]
      simp only [Fin.getElem_fin]; grind
    · rw [T3_masks hC.params hR' p.2 δ hC.tables _ _ hl (fun e he => by
        have g := gatePairs_getD δ (lab := C.labels (C.verifierCols δ (C.signerPre R' p.2).c R')) (h := hl)
          (zs := zs.toList) (e := e) (by rwa [labels_length]) (by omega) (by rw [Vector.length_toList]; omega)
        rw [g.1, g.2]; split <;> rfl), Vector.getElem_ofFn]
      simp only [Fin.getElem_fin, gatePairs]; grind
  · rw [avg_prod]
    simp only [avg_prod (α := Vector (BitVec C.P.ell) (C.P.tau - 1))]
    rw [avg_comm]
    refine avg_congr fun c => ?_
    simp only [G, ← HW_avg]
    refine HW_congr _ _ fun hl s' => ?_
    refine Eq.trans (avg_congr fun u => avg_comm _) ?_
    rw [avg_comm]
    exact avg_congr fun cm => by rw [avg_prod]

theorem head_tail (a : Vector C.K 7) : (#v[a[0]] ++ tail6 a : Vector C.K (1 + 6)) = a :=
  Vector.toList_inj.1 (Vector.toList_append.trans (toList_eq_cons_tail6 a).symm)

/-- After the first challenge. -/
theorem masks (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (rc : C.Recon) (Δ : C.K) (ch1 : C.Ch1)
    (h : Handler C.O Sig.empty σ) (s : σ)
    (K : BitVec C.P.ell → Vector C.K 4 → Vector C.K 4 → C.Ch2 → Vector C.K 7 → σ → Rat) :
    (avg fun p : BitVec C.P.ell × Vector C.K 10 =>
      HW h (C.hash .H22 (C.z2 ch1 (C.voleHash ch1 (C.bitsToField p.1) p.2)
        (C.voleHash ch1 (C.vline rc.Q Δ (C.bitsToField p.1)) (C.vline rc.qbar Δ p.2)) (C.ext pk.x k ^^^ p.1)) _) s
      fun ch2 s' => K (C.ext pk.x k ^^^ p.1) (C.voleHash ch1 (C.bitsToField p.1) p.2)
        (C.voleHash ch1 (C.vline rc.Q Δ (C.bitsToField p.1)) (C.vline rc.qbar Δ p.2)) ch2
        (C.owfProve pk (C.ext pk.x k) (C.vline rc.Q Δ (C.bitsToField p.1)) p.2 (C.vline rc.qbar Δ p.2) ch2) s') =
    avg fun d => avg fun ut => HW h (C.hash .H22 (C.z2 ch1 ut (C.dTilde ch1 rc Δ ut) d) _) s fun ch2 s' =>
      avg fun a : Vector C.K 6 => K d ut (C.dTilde ch1 rc Δ ut) ch2 (#v[C.owfVerify pk d rc.Q rc.qbar ch2 Δ a] ++ a) s' := by
  obtain ⟨top, hcs⟩ := hC.cs
  refine Eq.trans (avg_congr fun p => ?_) (staged (P := BitVec C.P.ell × Vector C.K 10) (0 : C.Ch2)
    (fun p => C.ext pk.x k ^^^ p.1) (fun p => C.voleHash ch1 (C.bitsToField p.1) p.2)
    (fun c p => tail6 (C.owfProve pk (C.ext pk.x k) (C.vline rc.Q Δ (C.bitsToField p.1)) p.2 (C.vline rc.qbar Δ p.2) c))
    (by simp [← Nat.pow_add]) (C.simMap_injective pk (C.ext pk.x k) rc.Q rc.qbar Δ ch1)
    (fun d ut => C.hash .H22 (C.z2 ch1 ut (C.dTilde ch1 rc Δ ut) d) _)
    (fun d ut ch2 a s' => K d ut (C.dTilde ch1 rc Δ ut) ch2 (#v[C.owfVerify pk d rc.Q rc.qbar ch2 Δ a] ++ a) s') s)
  simp only [simMap_vt]
  refine HW_congr _ _ fun ch2 s' => ?_
  have := simMap_a0 hcs hk rc.Q rc.qbar Δ ch1 ch2 p
  simp only [simMap] at this
  rw [← this, head_tail]

theorem draft_equiv (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (l : C.Mu) (δ : C.Chal) :
    HEquiv ((C.treeIdeal (.tree l δ)).bind (treeDraft C k pk l δ)) ((C.sprAnswer (.new l δ)).bind (simDraft C pk l δ)) := by
  intro σ h s f
  simp only [treeIdeal, sprAnswer, treeDraft, simDraft, reconstruct, bind_eq, pure_eq, bind_assoc', pure_bind',
    HW_bind, HW_pure, HW_bits, (hUnif_bits _).vec _ σ h, (hUnif_gf _).vec _ σ h]
  refine avg_congr fun ivpre => avg_congr fun nodes => ?_
  rw [avg_comm]
  refine avg_congr fun coms => ?_
  simp only [← HW_avg (p := C.hash .H4 _ _), ← HW_avg (p := C.uhash _), ← HW_avg (p := C.hashComs _)]
  refine HW_congr _ _ fun iv s => HW_congr _ _ fun uh s => HW_congr _ _ fun com s => ?_
  have hR : C.Shape (C.streams iv (C.leaves uh iv (C.openedKeys iv δ nodes.toList))) := shaped_streams ..
  generalize C.streams iv _ = R at hR
  generalize C.openedComs δ coms _ = cl
  have := gates hC δ iv hR h s fun c cm lab u ub V vb s =>
    HW h (C.hash .H21 (C.z1 l com c cm ivpre) _) s fun ch1 s =>
    HW h (C.hash .H22 (C.z2 ch1 (C.voleHash ch1 (C.bitsToField u) ub) (C.voleHash ch1 V vb) (C.ext pk.x k ^^^ u)) _) s
      fun ch2 s => f (⟨⟨ivpre, cl, c, cm, C.ext pk.x k ^^^ u, C.voleHash ch1 (C.bitsToField u) ub, C.voleHash ch1 V vb, ch2⟩,
        C.owfProve pk (C.ext pk.x k) V ub vb ch2, nodes.toList⟩, ⟨iv, lab.map (· ^^^ (C.ext pk.x k ^^^ u).setWidth _)⟩) s
  rw [avg_prod, avg_comm] at this
  refine this.trans (avg_congr fun c => avg_congr fun cm => HW_congr _ _ fun hl s => ?_)
  rw [← HW_avg]
  refine HW_congr _ _ fun ch1 s => ?_
  exact masks hC hk ⟨com, C.liftRows (C.verifierCols δ c R), C.verifierMasks δ cm (C.verifierCols δ c R) hl,
      C.labels (C.verifierCols δ c R)⟩ (C.delta δ) ch1 h s fun d ut vt ch2 a s =>
    f (⟨⟨ivpre, cl, c, cm, d, ut, vt, ch2⟩, a, nodes.toList⟩,
      ⟨iv, (C.labels (C.verifierCols δ c R)).map (· ^^^ d.setWidth _)⟩) s

theorem pre_equiv (hC : C.OK) {k pk} (hk : C.validKey pk k = true) (n s) :
    HEquiv (Count.simPre (ο := C.TreeOut) n (ask (S := C.O)) (fun l δ => C.treeIdeal (.tree l δ)) (treeDraft C k pk) pk s)
      (Count.simPre (ο := BitVec 128 × List C.Key) n (ask (S := C.O)) (fun l δ => C.sprAnswer (.new l δ)) (simDraft C pk) pk s) := by
  unfold Count.simPre
  refine (HEquiv.refl _).bind fun ans => (HEquiv.refl _).bind fun l => ?_
  have := ((draft_equiv hC hk l.1 (openingOf C ans)).simulate (C.logged (ask (S := C.O))) l.2).bind
    fun r => HEquiv.refl (Prog.pure ((r.1.1.pub, r.1.1, ans), r.2, r.1.2 :: s.2))
  simp only [treeIdeal, sprAnswer, bind_eq, pure_eq, bind_assoc', pure_bind', simulate_bind, simulate_bits,
    simulate_vec (simulate_bits _ _ _), Ctx.run] at this ⊢
  exact this

end Ideal

theorem treePlay_ideal (hC : C.OK) (strong) (A : C.PreForger) {k pk} (hk : C.validKey pk k = true) (c f) :
    wp (treePlay C C.treeIdeal strong A k pk) c f = wp (simPlay C strong A pk) c f := by
  unfold treePlay simPlay
  refine (HEquiv.handlers (fun x s => ?_) _ _).wp c f
  cases x with
  | ro x => exact HEquiv.refl _
  | pre => rw [Count.simSigner_pre, Count.simSigner_pre]; exact Ideal.pre_equiv hC hk _ s
  | fin t mu => exact HEquiv.refl _

end Faest.Single
