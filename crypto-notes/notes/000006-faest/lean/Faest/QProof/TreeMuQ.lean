import Faest.QProof.TreeMuQA
/-! A2 and A2* from single-key PRP security against quantum adversaries. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx} {d : Nat}

abbrev muRO (C : Ctx) (q : Query) : Prog C.MuSig C.Ans := ask (S := C.MuSig) (.ro q)
noncomputable def clM (B : QProg C.MuSig C.P.M d Bool) : Prog C.MuSig Rat := cl C.muRO B (qinit d) 1
noncomputable def qKeyProb (B : QProg C.MuSig C.P.M d Bool) (J : Nat) : Rat :=
  ((clM B).simulate (C.keyHyb J) ([], 0)).expect (·.1)

theorem probQ_mu (b) (B : QProg C.MuSig C.P.M d Bool) :
    probQROM (B.lift (C.muOracle b)) = wp ((clM B).lift (C.muOracle b)) [] (·.1) :=
  probQROM_lift_cl (fun q => lift_ask (S := C.MuSig) _ (.ro q)) B

/-- The blocks of one call, over the classical PRP interface. -/
def blocksP (C : Ctx) (J n : Nat) (iv : BitVec 128) (sets : List (List (Nat × Nat))) :
    Prog PrpSig (List (List Block)) :=
  mapList (fun (sc : List (Nat × Nat) × Nat) =>
    if n * C.P.tau + sc.2 < J then unifSet sc.1
    else if n * C.P.tau + sc.2 = J ∧ sc.2 < C.P.tau then
      mapList (fun tj => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) sc.1
    else C.encSet iv sc.1) sets.zipIdx

abbrev inj (C : Ctx) (x : Block) : Prog C.QPrpSig Block := ask (S := C.QPrpSig) (.prp x)

theorem qPrpHandler_new (J mu sets n) : C.qPrpHandler J (.new mu sets) n =
    (bits 128).bind fun ivpre => (ask (S := C.QPrpSig) (.ro ⟨.H4, C.zH4 ivpre mu⟩)).bind fun (a : C.Ans) =>
      ((C.blocksP J n (a.setWidth 128) sets).lift (S := PrpSig) C.inj).bind fun bl =>
        .pure ((ivpre, bl), n + 1) := by
  simp only [qPrpHandler, Bind.bind, Pure.pure, blocksP, lift_mapList]
  congr 1; funext ivpre; congr 1; funext a; congr 2; funext sc
  split
  · exact (lift_unifSet (S := PrpSig) _ _).symm
  · split
    · rw [lift_mapList]; rfl
    · rfl

theorem prpHandler_new (J mu sets c n) : C.prpHandler J (.new mu sets) (c, n) =
    (bits 128).bind fun ivpre => ((C.hash .H4 (C.zH4 ivpre mu) 128).simulate lazyRO c).noOracle.bind fun r =>
      (C.blocksP J n r.1 sets).bind fun bl => .pure ((ivpre, bl), (r.2, n + 1)) := rfl

theorem lift_inj_real {α} (k : C.Key) (p : Prog PrpSig α) :
    (p.lift (S := PrpSig) C.inj).lift (C.qPrpRealOracle k) =
      (p.lift (S := PrpSig) (S' := Sig.empty) fun x => .pure (C.E k x)).embed := by
  induction p with
  | pure a => rfl
  | unif n f ih => exact congrArg (Prog.unif n) (funext ih)
  | query q f ih => exact ih _

theorem sim_inj_ideal {α} (p : Prog PrpSig α) (t) :
    (p.lift (S := PrpSig) C.inj).simulate C.qPrpIdealOracle t =
      (p.simulate (S := PrpSig) lazyPerm t).embed := by
  induction p generalizing t with
  | pure a => rfl
  | unif n f ih => exact congrArg (Prog.unif n) (funext fun i => ih i t)
  | query q f ih =>
    simp only [lift_query, simulate_bind, simulate_query, ih, pi_embed_bind]
    exact congrArg (Prog.bind · _) (simulate_ask (S := C.QPrpSig) _ (.prp q) t)

theorem wp_h4 (z c) (G : BitVec 128 × Cache C.P.M → Rat) :
    wp (ask (S := C.O) ⟨.H4, z⟩) c (fun r => G (r.1.setWidth 128, r.2)) =
      ((C.hash .H4 z 128).simulate lazyRO c).expect G := by
  show _ = wp (C.hash .H4 z 128) c G
  rw [hash, wp_bind]; rfl

theorem qPrpReal_adv (B : QProg C.MuSig C.P.M d Bool) (J : Nat) :
    C.qPrpReal (C.qPrpAdv B J) = qKeyProb B J := by
  rw [qPrpReal, probQROM_bits, qKeyProb, ← avg_sim_realHyb J (clM B)]
  refine avg_congr fun k => ?_
  rw [qPrpAdv, QProg.lift_bind, QProg.lift_simulate]
  refine (probQROM_cl (ro := C.muRO) (fun q s => simulate_ask (S := C.MuSig) _ (.ro q) s) B 0).trans ?_
  refine wp_sim_move (S := C.MuSig) (m := C.P.M) (h' := C.realHyb J k) (fun n c => (c, n)) (fun q n c G => ?_) _ 0 [] id
  rw [← lift_prpHandler]
  cases q with
  | ro q =>
    show wp ((ask (S := C.O) q).bind fun a => .pure (a, n)) c _ = _
    simp only [wp_bind, wp_pure, prpHandler, lift_bind, Prog.noOracle_eq, pr_lift_embed, lift_pure,
      expect_bind, expect_pure]
    rw [wp, run_ask]
  | new mu sets =>
    simp only [qPrpHandler_new, prpHandler_new, lift_bind, lift_bits, lift_pure, lift_inj_real,
      Prog.noOracle_eq, pr_lift_embed, wp_bind, wp_bits, expect_bind, expect_bits, wp_embed, wp_pure,
      expect_pure]
    refine avg_congr fun ivpre => ?_
    rw [← wp_h4]; rfl

theorem qPrpIdeal_adv (B : QProg C.MuSig C.P.M d Bool) (J : Nat) :
    C.qPrpIdeal (C.qPrpAdv B J) =
      (((clM B).simulate (C.prpHandler J) ([], 0)).simulate (S := PrpSig) lazyPerm []).expect (·.1.1) := by
  have e : ((C.qPrpAdv B J).simulate C.qPrpIdealOracle (fun _ _ => none) []).bind (fun r => .pure r.1) =
      (B.simulate (comp (C.qPrpHandler J) C.qPrpIdealOracle) (fun _ _ => none) (0, [])).bind
        fun r => .pure r.1 := by
    rw [qPrpAdv, QProg.simulate_bind, qsim_sim, QProg.bind_assoc, QProg.bind_assoc]; rfl
  rw [qPrpIdeal, e, simulate_simulate, expect_bind]
  refine (probQROM_cl (ro := C.muRO) (fun q s => simulate_ask (S := C.MuSig) _ (.ro q) s) B _).trans ?_
  refine wp_sim_move (S := C.MuSig) (m := C.P.M)
    (h' := comp (S := C.MuSig) (S' := PrpSig) (C.prpHandler J) lazyPerm)
    (fun s c => ((c, s.1), s.2)) (fun q s c G => ?_) _ (0, []) [] id
  obtain ⟨n, t⟩ := s
  cases q with
  | ro q =>
    show wp ((ask (S := C.O) q).bind fun a => .pure (a, (n, t))) c _ = _
    simp only [wp_bind, wp_pure, comp, prpHandler, simulate_bind, Prog.noOracle_eq, pr_simulate_embed,
      simulate_pure, expect_bind, expect_pure]
    rw [wp, run_ask]
  | new mu sets =>
    have e1 : ∀ z, (ask (S := C.QPrpSig) (.ro z)).simulate C.qPrpIdealOracle t =
      (ask (S := C.O) z).bind fun a => .pure (a, t) := fun z => simulate_ask (S := C.QPrpSig) _ (.ro z) t
    simp only [comp, qPrpHandler_new, prpHandler_new, simulate_bind, simulate_bits, simulate_pure,
      sim_inj_ideal, Prog.noOracle_eq, pr_simulate_embed, wp_bind, wp_bits, expect_bind, expect_bits,
      wp_embed, wp_pure, expect_pure, e1]
    refine avg_congr fun ivpre => ?_
    rw [← wp_h4]

theorem clM_bounded {B : QProg C.MuSig C.P.M d Bool} {qs n} (hB : C.QMuBounded B qs n) :
    (clM B).AtMost C.isNew qs ∧ (clM B).AtMost (C.badNew n) 0 :=
  ⟨cl_atMost (fun q => atMost_ask (S := C.MuSig) (p := C.isNew) (.ro q)) hB.1 _ _,
   cl_atMost (fun q => atMost_ask (S := C.MuSig) (p := C.badNew n) (.ro q)) hB.2 _ _⟩

theorem qPrpIdeal_le {B : QProg C.MuSig C.P.M d Bool} {qs n} (hB : C.QMuBounded B qs n)
    (hn : n < 2 ^ 128) (J : Nat) :
    C.qPrpIdeal (C.qPrpAdv B J) ≤ ((2 ^ 128 : Rat) / (2 ^ 128 - n)) ^ n * qKeyProb B (J + 1) := by
  have := pi_main hn J (clM B) (clM_bounded hB).2 [] 0 (fun r => max 0 r.1) fun _ => by grind
  have a : All (0 ≤ ·) (clM B) := cl_nonneg C.muRO B (qinit d) (c := 1) (by decide)
  rw [qPrpIdeal_adv]
  refine Rat.le_trans (expect_mono _ fun r => by grind) (Rat.le_trans this ?_)
  rw [expect_congr_on (f := fun r => max 0 r.1) (g := (·.1)) (All.simulate a _ _) fun r h => by grind]
  exact Rat.le_refl

theorem qmu_le_prp {B : QProg C.MuSig C.P.M d Bool} {qs n} (hB : C.QMuBounded B qs n) {η : Rat} (hη : 0 ≤ η)
    (hn : n < 2 ^ 128) (hq : C.P.tau * qs * n ^ 2 < 2 ^ 128) :
    probQROM (B.lift (C.muOracle true)) ≤
      (1 + η) ^ (C.P.tau * qs) * (1 / (1 - ((C.P.tau * qs * n ^ 2 : Nat) : Rat) / 2 ^ 128)) *
        (probQROM (B.lift (C.muOracle false)) +
          sumTo (C.P.tau * qs) fun J => C.advQPRP η (C.qPrpAdv B J)) := by
  have ⟨r1, r2⟩ := renyi_le (N := 2 ^ 128) (n := n) (Q := C.P.tau * qs) (Rat.pow_pos (by decide))
    (by exact_mod_cast hn) (by exact_mod_cast hq)
  have r3 := one_le_pow' r1 n
  have ha : ∀ J, 0 ≤ C.advQPRP η (C.qPrpAdv B J) := fun J => by unfold advQPRP; grind
  have h1 := chain_le (P := qKeyProb B) (a := fun J => C.advQPRP η (C.qPrpAdv B J))
    (c := (1 + η) * ((2 ^ 128 : Rat) / (2 ^ 128 - n)) ^ n)
    (by have := Rat.mul_le_mul_of_nonneg_left r3 (c := 1 + η) (by grind); grind) ha (C.P.tau * qs)
    fun J _ => by
      rw [← qPrpReal_adv]; exact le_of_adv hη r3 (qPrpIdeal_le hB hn J)
  have z : qKeyProb B 0 = probQROM (B.lift (C.muOracle true)) := by
    rw [probQ_mu]; exact sim_keyHyb_zero (clM B) [] 0 id
  have l : qKeyProb B (C.P.tau * qs) = probQROM (B.lift (C.muOracle false)) := by
    rw [probQ_mu]
    exact sim_keyHyb_last (clM B) [] 0 (clM_bounded hB).1 (clM_bounded hB).2 (by omega) id
  rw [z, l, mul_pow'] at h1
  refine Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left r2 (Rat.pow_nonneg (by grind))) ?_)
  have := sumTo_nonneg ha (C.P.tau * qs)
  have := probQROM_nonneg (B.lift (C.muOracle false))
  grind

theorem qtree_le_prp (hP : ParamsOK C.P) {B : QProg C.TreeSig C.P.M d Bool} {qs}
    (hB : B.AtMost C.isTree (fun _ => false) qs)
    {η : Rat} (hη : 0 ≤ η) (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) :
    probQROM (B.lift C.treeReal) ≤ ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh *
      (probQROM (B.lift C.treeIdeal) + sumTo C.nh fun h => sumTo (C.P.tau * qs) fun J =>
        C.advQPRP η (C.qPrpAdv (C.qMuAdv B h) J)) := by
  rw [← qhyb_zero hP, ← qhyb_last]
  refine chain_le (P := fun h => probQROM (B.lift (C.hybHandler h)))
    (a := fun h => sumTo (C.P.tau * qs) fun J => C.advQPRP η (C.qPrpAdv (C.qMuAdv B h) J))
    (c := (1 + η) ^ (C.P.tau * qs) * C.renyi qs) ?_
    (fun i => sumTo_nonneg (fun J => by unfold advQPRP; grind) _) C.nh fun h hh => ?_
  · have h1 := one_le_pow' (c := 1 + η) (by grind) (C.P.tau * qs)
    have := Rat.mul_le_mul_of_nonneg_left (one_le_renyi hq hP) (c := (1 + η) ^ (C.P.tau * qs)) (by grind)
    grind
  · rw [← qMuAdv_real hP B hh, ← qMuAdv_ideal hP B h]
    exact qmu_le_prp (qMuAdv_bounded hP hB h) hη (muBlocks_lt hP) hq

end Ctx
end Faest
