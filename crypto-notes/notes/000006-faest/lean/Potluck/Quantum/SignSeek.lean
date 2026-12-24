import Potluck.Spec.QuantumSignSanity
import Potluck.Quantum.SignMemo
/-! A forger that has the key tells the signer's IV from a fresh one. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx Sign
variable {C : Ctx}

def in3 (k : C.Key) (pk : PK C.P) (a : C.Ans) : Query := ⟨.H3, toBits C.vid ++ C.zH3 pk.x k (a.setWidth _) 0⟩
def in7 (a b : C.Ans) : Query :=
  ⟨.H7, toBits ((b.setWidth (3 * C.P.lam)).extractLsb' C.P.lam (2 * C.P.lam)) ++ toBits (a.setWidth (2 * C.P.lam))⟩
def ivOf (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) : BitVec 128 :=
  (H (in7 (H ⟨.H20, C.z0 pk [true]⟩) (H (in3 k pk (H ⟨.H20, C.z0 pk [true]⟩))))).setWidth _

noncomputable def seek (find : PK C.P → C.Key) : C.QPreForger := ⟨1, fun pk =>
  .query (.ro ⟨.H20, C.z0 pk [true]⟩) fun a => .query (.ro (in3 (find pk) pk a)) fun b => .query (.ro (in7 a b)) fun c =>
    .query (.sign [true] 0) fun σ =>
      if Option.map (·.ivpre) σ = some (BitVec.setWidth 128 c) then .ofProg (viaRO C ((keySearch C pk).bind fun s => .pure ([], s)))
      else .pure ([], [])⟩

theorem pre_iv (H k pk r iv) {F : C.Presig → Rat} {c} (h : ∀ p, p.pub.ivpre = iv → F p ≤ c) : (C.preSign k pk r iv).ev H F ≤ c := by
  simp only [Ctx.preSign, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure]
  exact Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ =>
    Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => h _ rfl

theorem sign_iv (H k pk σ) (h : signV k pk H [true] 0 = some σ) : σ.ivpre = ivOf (C := C) H k pk := by
  have : (C.sign' k pk [true] 0).ev H (fun o => ind (∃ σ, o = some σ ∧ σ.ivpre ≠ ivOf H k pk)) ≤ 0 := by
    simp only [Ctx.sign', Ctx.finish, Ctx.digest, bind_eq, pure_eq, Prog.ev_bind, Ctx.ev_hash, Prog.ev_pure]
    refine pre_iv _ _ _ _ _ fun p hp => Prog.ev_le _ _ fun o => ?_
    rw [ind_false]; exact Rat.le_refl
    rintro ⟨σ, e, n⟩
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact n hp
  rw [ev_signV, h] at this
  exact Classical.byContradiction fun n => by rw [ind_true ⟨σ, rfl, n⟩] at this; exact absurd this (by decide)

theorem prob_three {m d} {p w f : Prog (RO m) Bool} {g : QProg (RO m) m d Bool}
    (h : ∀ H, p.ev H b2r + w.ev H b2r ≤ g.run H (qinit d) b2r + f.ev H b2r + 1) :
    probROM p + probROM w ≤ probQROM g + probROM f + 1 := by
  obtain ⟨N, hN⟩ := exists_within g
  obtain ⟨N', hw⟩ := exists_within (QProg.ofProg w : QProg (RO m) m 1 Bool)
  obtain ⟨L, _, c, a, b⟩ := exists_list (QProg.ofProg p : QProg (RO m) m 1 Bool) (QProg.ofProg f : QProg (RO m) m 1 Bool) (max N N')
  rw [probQROM_eq (hN L (c.mono (by omega))), probROM_eq_Es (within_ofProg.1 a), probROM_eq_Es (within_ofProg.1 b),
    probROM_eq_Es (within_ofProg.1 (hw L (c.mono (by omega))))]
  refine Rat.le_trans ?_ (Rat.le_trans (Es_mono (L := L) h) (by rw [Es_add, Es_add, Es_const]; exact Rat.le_refl))
  rw [Es_add]; exact Rat.le_refl

theorem seek_real (find) : probROM (C.keyGen.bind fun kp => .pure (find kp.2 == kp.1) : Prog C.O Bool) +
    probROM (C.keyGen.bind fun kp => (keySearch C kp.2).bind (C.verifyBits' kp.2 [])) ≤
    probQROM (C.qPreGame false (seek find)) +
      probROM (C.keyGen.bind fun kp => (C.sign' kp.1 kp.2 [true] 0).bind fun σ => .pure σ.isNone) + 1 := prob_three fun H => by
  rw [← Prog.ev_const H C.keyGen 1]
  simp only [Ctx.qPreGame, seek, QProg.run, runK_ofProg_bind, Prog.ev_bind (p := C.keyGen), ← Prog.ev_add]
  refine Prog.ev_mono _ _ fun kp => ?_
  have v : ((keySearch C kp.2).bind (C.verifyBits' kp.2 [])).ev H b2r ≤ 1 := Prog.ev_le _ _ fun b => (b2r_range b).2
  have g := (run_QF H (((seek find).run kp.2 |>.simulate (C.preOracles kp.1 kp.2) (fun _ _ => none) {}).bind fun ((msg, σ), s) => .ofProg do
    let ok ← C.verifyBits' kp.2 msg σ
    pure (ok && C.isFresh false s.signed msg σ)) b2r_range).nonneg (qinit 1)
  have n : 0 ≤ ((C.sign' kp.1 kp.2 [true] 0).bind fun σ => .pure σ.isNone).ev H b2r := Prog.ev_nonneg _ _ fun b => (b2r_range b).1
  simp only [seek, QProg.run] at g
  by_cases e : find kp.2 = kp.1
  case neg => rw [Prog.ev_pure, beq_false_of_ne e, show b2r false = 0 from rfl]; grind
  rw [Prog.ev_pure, e, beq_self_eq_true, show b2r true = 1 from rfl]
  rw [e] at g
  have ro : ∀ q s f, Prog.ev (α := no_index _) H (C.preOracles kp.1 kp.2 (.ro q) s) f = f (H q, s) := fun _ _ _ => rfl
  cases hs : signV kp.1 kp.2 H [true] 0 with
  | none => rw [Prog.ev_bind (p := C.sign' _ _ _ _), ev_signV, hs, Prog.ev_pure, show b2r (Option.isNone none) = 1 from rfl]; grind
  | some σ =>
    have i := sign_iv H _ _ _ hs
    rw [runK_bind, runK_sim_query, ro, runK_sim_query, ro, runK_sim_query, ro, runK_sim_query, ev_signs, hs, ite_eq_left (by exact congrArg some i)]
    simp only [QProg.simulate_ofProg, Sign.via_sim, runK_ofProg,
      Prog.ev_bind, Prog.ev_pure, bind_eq, pure_eq, ext_qnorm_init, Rat.mul_one, Ctx.isFresh] at n ⊢
    simp only [List.any_cons, List.any_nil, show (([true] : Bits) == []) = false from rfl, Bool.false_and, Bool.or_self, Bool.not_false, Bool.and_true]
    grind

theorem seek_bounded {ε} (h : Fine C ε) (find) : C.QPreBounded (seek find) (2 ^ 33) 1 0 := fun pk => by
  have k : ∀ (P : C.PreQ → Bool) V n, (∀ x, P (.ro x) = V x) → (keySearch C pk).AtMost V n → ∀ P' (b : Prop) [Decidable b],
      QProg.AtMost (m := C.P.M) (d := 1) P P' (if b then .ofProg (viaRO C ((keySearch C pk).bind fun s => .pure (([] : Bits), s))) else .pure ([], [])) n :=
    fun P V n e hp P' b _ => by
      split
      · exact QProg.atMost_ofProg (Sign.via_count e (hp.map _))
      · trivial
  refine ⟨fun t => ?_, ?_, ?_⟩
  · refine QProg.atMost_query.2 ⟨fun _ => by decide, fun a => QProg.atMost_query.2 ⟨fun _ => by split <;> decide, fun b =>
      QProg.atMost_query.2 ⟨fun _ => by split <;> split <;> decide, fun c => QProg.atMost_query.2 ⟨nofun, fun σ =>
        (k _ _ _ (fun _ => rfl) (keySearch_count h pk t) _ _).mono ?_⟩⟩⟩⟩
    repeat' split
    all_goals decide
  · exact QProg.atMost_query.2 ⟨nofun, fun a => QProg.atMost_query.2 ⟨nofun, fun b => QProg.atMost_query.2 ⟨nofun, fun c =>
      QProg.atMost_query.2 ⟨fun _ => Nat.le_refl _, fun σ => k _ _ _ (fun _ => rfl) (Ctx.atMost_false _ 0) _ _⟩⟩⟩⟩
  · exact QProg.atMost_query.2 ⟨nofun, fun a => QProg.atMost_query.2 ⟨nofun, fun b => QProg.atMost_query.2 ⟨nofun, fun c =>
      QProg.atMost_query.2 ⟨nofun, fun σ => k _ _ _ (fun _ => rfl) (Ctx.atMost_false _ 0) _ _⟩⟩⟩⟩

theorem seek_play (hl : C.P.sigLen ≠ 0) (find H pk) (t : Single.Token C) :
    (Quantum.play C false (withoutSign C 0 (remembered C (seek find))) pk [fixed C t]).run H (qinit _) b2r ≤
      ind (t.1.pub.ivpre = ivOf H (find pk) pk) := by
  by_cases h : t.1.pub.ivpre = ivOf H (find pk) pk
  · rw [ind_true h]; exact Rat.le_trans ((run_QF H _ b2r_range).le _) (qnorm_init_le _)
  rw [ind_false h]
  have e : ∀ a, ¬ Option.map (·.ivpre) (Single.sigOf C t a) = some (ivOf H (find pk) pk) := fun a => by
    unfold Single.sigOf
    split <;> simp [Ctx.assemble, h]
  have : Signature.parse C.P [] = none := Signature.parse_eq_none.2 (Ne.symm hl)
  have q : ∀ {β : Type} (x : C.PreQ) (k : C.PreSig.R x → QProg C.PreSig C.P.M 1 β), (QProg.ofProg (ask (S := C.PreSig) x)).bind k = .query x k :=
    fun _ _ => rfl
  have qb : ∀ {β γ : Type} (x : C.PreQ) (k : C.PreSig.R x → QProg C.PreSig C.P.M 1 β) (f : β → QProg C.PreSig C.P.M 1 γ),
      (QProg.query x k).bind f = .query x fun r => (k r).bind f := fun _ _ _ => rfl
  simp only [Quantum.play, Quantum.online, withoutSign, remembered, seek, again, List.lookup_nil, vec, QProg.ofProg_pure, QProg.pure_bind,
    QProg.simulate, viaPre, QProg.ofProg_bind, QProg.bind_assoc, QProg.run, q, qb]
  simp only [ivOf, Option.map_eq_some_iff] at e
  simp [runK_bind, runK_ofProg, oracles, ev_askOver, ovr, fixed, Prog.ev_bind, e, QProg.simulate, QProg.pure_bind, QProg.runK_pure, Quantum.wins, Ctx.verifyBits', this, b2r]

theorem one_le {β : Type} (H : Fn C.P.M) {p : Prog C.O β} (iv : β → BitVec 128) (c)
    (h : p.ev H (fun t => ind (iv t = c)) ≤ 1 / 2 ^ 128) {F : Vector β 1 → Rat}
    (hF : ∀ t, F (#v[].push t) ≤ ind (iv t = c)) : (vec p 1).ev H F ≤ 1 / 2 ^ 128 := by
  simp only [vec, Prog.ev_bind, Prog.ev_pure]
  exact Rat.le_trans (Prog.ev_mono _ _ fun t => hF t) h

theorem seek_pk (hl : C.P.sigLen ≠ 0) (find pk) :
    probQROM (pkAdv C false (withoutSign C 0 (remembered C (seek find))) 1 pk) ≤ 1 / 2 ^ 128 := by
  obtain ⟨N, hN⟩ := probQROM_large (pkAdv C false (withoutSign C 0 (remembered C (seek find))) 1 pk)
  obtain ⟨L, _, c⟩ := exists_covers N
  rw [hN L c]
  refine Es_le fun H => ?_
  simp only [pkAdv, QProg.run, QProg.runK_unif, runK_ofProg_bind]
  refine avg_le fun s => Prog.ev_le _ _ fun a => Prog.ev_le _ _ fun b => ?_
  generalize (fun k' => _ : C.Key → Bool) = sel
  simp only [Quantum.simGame, runK_ofProg_bind]
  refine one_le H (fun t => t.1.1.pub.ivpre) (ivOf H (find pk) pk) ?_ fun t => ?_
  · simp only [simToken, bind_eq, pure_eq, lift_bind, lift_pure, Prog.ev_bind, Prog.ev_pure]
    refine Prog.ev_le _ _ fun ans => Prog.ev_le _ _ fun lbl => ?_
    have back : ∀ {β : Type} (p : Prog C.O β), (p.lift C.sprRO).lift C.sprAnswer = p := fun p => Sim.lift_back (S := C.O) (fun _ => rfl) p
    rw [lift_ask (S := C.SprSig) C.sprAnswer (.new _ _)]
    simp only [back, Ctx.sprAnswer, simDraft, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure, Prog.ev_const, Prog.ev_bits]
    exact hit _
  · have same : ivOf (ovr (C.overrideCap sel { recs := [t.2] }) H) (find pk) pk = ivOf H (find pk) pk := by
      simp [ivOf, in3, in7, ovr, Ctx.overrideCap, Ctx.override]
    rw [← same]
    exact Rat.le_trans (by rw [← Sim.run_overwrite]; exact Rat.le_refl) (seek_play hl find _ pk t.1)

theorem seek_tree (hl : C.P.sigLen ≠ 0) (find) :
    probQROM ((treeAdv C false (withoutSign C 0 (remembered C (seek find))) 1).lift C.treeReal) ≤ 1 / 2 ^ 128 := by
  obtain ⟨N, hN⟩ := probQROM_large ((treeAdv C false (withoutSign C 0 (remembered C (seek find))) 1).lift C.treeReal)
  obtain ⟨L, _, c⟩ := exists_covers N
  rw [hN L c]
  refine Es_le fun H => ?_
  simp only [Sim.treeAdv_lift (h := C.treeReal) (fun _ => rfl), QProg.run, runK_ofProg_bind]
  refine Prog.ev_le _ _ fun kp => one_le H (fun t => t.1.pub.ivpre) (ivOf H (find kp.2) kp.2) ?_ fun t => seek_play hl find _ kp.2 t
  have back : ∀ {β : Type} (p : Prog C.O β), (p.lift (treeRO C)).lift C.treeReal = p := fun p => Sim.lift_back (S := C.O) (fun _ => rfl) p
  simp only [treeToken, bind_eq, pure_eq, lift_bind, lift_pure, Prog.ev_bind, Prog.ev_pure, back]
  refine Prog.ev_le _ _ fun ans => Prog.ev_le _ _ fun lbl => ?_
  rw [lift_ask (S := C.TreeSig) C.treeReal (.tree _ _)]
  simp only [Ctx.treeReal, treeDraft, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure, Prog.ev_const, Prog.ev_bits]
  exact hit _

theorem watchNeeded : WatchNeeded := fun s T b hT he find => by
  have h := fine s T b hT
  have hl : (faest s T b).P.sigLen ≠ 0 := by show s.params.sigLen ≠ 0; cases s <;> decide
  let at' (C : Ctx) (q : Nat) : Rat := 23 * C.P.lam * (1 / 2 ^ 128 + stat C q 1) + 17 / 16 * (1 / 2 ^ 128) + 200 * (1 : Nat) * 2 ^ 17 / 2 ^ 64
  have n : ((2 ^ 33 : Nat) + 1 : Rat) * at' (faest s T b) (2 ^ 33 + 2 ^ 32) ≤ 1 / 2 ^ 4 ∧
      (1 + 1) * at' (faest s T b) (2 ^ 33) + (1 + 1 / 1) * (4 * ((2 ^ 33 : Nat) : Rat) ^ 2 * (1 : Nat) / 2 ^ (faest s T b).P.lam) ≤ 1 / 2 ^ 30 := by
    simp only [at', stat, show (faest s T b).P = s.params from rfl]; clear h hT he hl find T; cases s <;> decide +kernel
  have f := signingSucceeds s T b hT
  generalize faest s T b = C at *
  have u : (0 : Rat) ≤ 1 / 2 ^ 128 := by decide +kernel
  have η : (0 : Rat) ≤ 1 / 2 ^ 10 := by decide +kernel
  have w := seek_real find
  have w' := keySearch_wins h
  have f' : probROM (C.keyGen.bind fun kp => (C.sign' kp.1 kp.2 [true] 0).bind fun σ => .pure σ.isNone) ≤ (1 / 2) ^ 4096 := by
    rw [← probQROM_ofProg, QProg.ofProg_bind, probQROM_keyGen]
    exact expect_le _ fun kp => by rw [probQROM_ofProg]; exact (f _ _ _ _).1
  have p : probROM (C.keyGen.bind fun kp => .pure (find kp.2 == kp.1) : Prog C.O Bool) = (C.keyGen.bind fun kp => .pure (find kp.2 == kp.1)).prob := by
    rw [← probQROM_ofProg, QProg.ofProg_bind, probQROM_keyGen, Prog.prob, expect_bind]
    simp only [probQROM_ofProg]; rfl
  have k : keyTerms C false (withoutSign C 0 (remembered C (seek find))) 1 ≤ 1 / 2 ^ 128 := by
    simp only [keyTerms, he, Ctx.advQPrg, Bool.false_eq_true, ite_false, Rat.add_zero]
    exact adv_le (by rw [probQROM_keyGen]; exact expect_le _ fun kp => seek_pk hl _ _) u (probQROM_nonneg _) η
  have t : C.advQTree (1 / 2 ^ 10) (treeAdv C false (withoutSign C 0 (remembered C (seek find))) 1) ≤ 1 / 2 ^ 128 :=
    adv_le (seek_tree hl _) u (probQROM_nonneg _) η
  have e : ∀ q, eps C false (withoutSign C 0 (remembered C (seek find))) q 1 1
      (C.advQTree (1 / 2 ^ 10) (treeAdv C false (withoutSign C 0 (remembered C (seek find))) 1)) (2 ^ 17) ≤ at' C q := fun q =>
    Rat.add_le_add_right.2 (add_le (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 k)
      (Rat.mul_nonneg (show (0 : Rat) ≤ 23 by decide) (Rat.natCast_nonneg (a := C.P.lam))))
      (Rat.mul_le_mul_of_nonneg_left t (by decide +kernel)))
  have r : ∀ q : Nat, (q : Rat) + 1 ≤ (2 ^ 17) ^ 2 → Root C q (2 ^ 17) := fun q hq => ⟨by decide +kernel, Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left leafClash_range.2 (Rat.add_nonneg Rat.natCast_nonneg (by decide))) (by rw [Rat.mul_one]; exact hq)⟩
  refine ⟨seek find, 2 ^ 33, 2 ^ 17, seek_bounded h _, fun pk => (seek_bounded h _ pk).1 _, repeats_all (seek_bounded h _),
    r _ (by decide +kernel), r _ (by decide +kernel),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (e _) (by decide +kernel)) n.1,
    Rat.le_trans (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (e _) (by decide +kernel))) n.2, ?_⟩
  rw [← p]; clear e r k t n u η p f h; grind

end Faest.Quantum.Sanity
