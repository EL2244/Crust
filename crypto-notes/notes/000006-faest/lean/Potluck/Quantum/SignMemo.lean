import Potluck.Spec.QuantumSignSanity
import Potluck.Quantum.SanityTree
import Potluck.Quantum.SignMain
/-! A forger that asks twice for one signature tells the signer from fresh presignatures. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx Sign
variable {C : Ctx}

def sameIv (a b : Option (Signature C.P)) : Bool := a.isSome && a.map (·.ivpre) == b.map (·.ivpre)

noncomputable def twiceAsk (C : Ctx) : C.QPreForger := ⟨1, fun pk =>
  .query (.sign [true] 0) fun a => .query (.sign [true] 0) fun b =>
    if sameIv a b then .ofProg (viaRO C ((keySearch C pk).bind fun s => .pure ([], s))) else .pure ([], [])⟩

theorem prob_le_add {m d} {p f : Prog (RO m) Bool} {g : QProg (RO m) m d Bool}
    (h : ∀ H, p.ev H b2r ≤ g.run H (qinit d) b2r + f.ev H b2r) : probROM p ≤ probQROM g + probROM f := by
  obtain ⟨N, hN⟩ := exists_within g
  obtain ⟨L, _, c, a, b⟩ := exists_list (QProg.ofProg p : QProg (RO m) m 1 Bool) (QProg.ofProg f : QProg (RO m) m 1 Bool) N
  rw [probQROM_eq (hN L c), probROM_eq_Es (within_ofProg.1 a), probROM_eq_Es (within_ofProg.1 b)]
  exact Rat.le_trans (Es_mono h) (by rw [Es_add]; exact Rat.le_refl)

theorem twice_real (C : Ctx) : probROM (C.keyGen.bind fun kp => (keySearch C kp.2).bind (C.verifyBits' kp.2 [])) ≤
    probQROM (C.qPreGame false (twiceAsk C)) +
      probROM (C.keyGen.bind fun kp => (C.sign' kp.1 kp.2 [true] 0).bind fun σ => .pure σ.isNone) := prob_le_add fun H => by
  simp only [Ctx.qPreGame, twiceAsk, QProg.run, runK_ofProg_bind, Prog.ev_bind (p := C.keyGen), ← Prog.ev_add]
  refine Prog.ev_mono _ _ fun kp => ?_
  rw [runK_bind, runK_sim_query, ev_signs, runK_sim_query, ev_signs, Prog.ev_bind (p := C.sign' _ _ _ _), ev_signV]
  generalize signV kp.1 kp.2 H [true] 0 = σ
  cases σ with
  | none =>
    simp only [sameIv, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, runK_sim_pure, Prog.ev_pure]
    exact Rat.le_trans (Prog.ev_le _ _ fun b => (b2r_range b).2) (by
      have := (run_QF H (QProg.ofProg (d := 1) (do
        let ok ← C.verifyBits' kp.2 [] []
        pure (ok && C.isFresh false [([true], none), ([true], none)] [] []))) b2r_range).nonneg (qinit 1)
      simp only [QProg.run] at this
      show (1 : Rat) ≤ _ + 1
      grind)
  | some σ =>
    simp only [sameIv, Option.isSome_some, beq_self_eq_true, Bool.and_self, ite_true, QProg.simulate_ofProg, Sign.via_sim, runK_ofProg,
      Prog.ev_bind, Prog.ev_pure, bind_eq, pure_eq, ext_qnorm_init, Rat.mul_one, Ctx.isFresh]
    simp [b2r, Rat.add_zero]
    exact Rat.le_refl

theorem twice_bounded {ε} (h : Fine C ε) : C.QPreBounded (twiceAsk C) (2 ^ 32) 2 0 := fun pk => by
  have k : ∀ (P : C.PreQ → Bool) V n, (∀ x, P (.ro x) = V x) → (keySearch C pk).AtMost V n → ∀ P' (a b : Option (Signature C.P)),
      QProg.AtMost (m := C.P.M) (d := 1) P P' (if sameIv a b then .ofProg (viaRO C ((keySearch C pk).bind fun s => .pure (([] : Bits), s))) else .pure ([], [])) n :=
    fun P V n e hp P' a b => by
      split
      · exact QProg.atMost_ofProg (Sign.via_count e (hp.map _))
      · trivial
  exact ⟨fun t => QProg.atMost_query.2 ⟨nofun, fun a => QProg.atMost_query.2 ⟨nofun, fun b => k _ _ _ (fun _ => rfl) (keySearch_count h pk t) _ a b⟩⟩,
    QProg.atMost_query.2 ⟨fun _ => by decide, fun a => QProg.atMost_query.2 ⟨fun _ => Nat.le_refl _, fun b => k _ _ _ (fun _ => rfl) (Ctx.atMost_false _ 0) _ a b⟩⟩,
    QProg.atMost_query.2 ⟨nofun, fun a => QProg.atMost_query.2 ⟨nofun, fun b => k _ _ _ (fun _ => rfl) (Ctx.atMost_false _ 0) _ a b⟩⟩⟩

theorem twice_play (hl : C.P.sigLen ≠ 0) (H pk) (s t : Single.Token C) :
    (Quantum.play C false (withoutSign C 0 (watched C (twiceAsk C))) pk [fixed C s, fixed C t]).run H (qinit _) b2r ≤
      ind (t.1.pub.ivpre = s.1.pub.ivpre) := by
  by_cases h : t.1.pub.ivpre = s.1.pub.ivpre
  · rw [ind_true h]; exact Rat.le_trans ((run_QF H _ b2r_range).le _) (qnorm_init_le _)
  rw [ind_false h]
  have e : ∀ a b, sameIv (Single.sigOf C s a) (Single.sigOf C t b) = false := fun a b => by
    unfold Single.sigOf sameIv
    split <;> split <;> simp [Ctx.assemble, Ne.symm h]
  have : Signature.parse C.P [] = none := Signature.parse_eq_none.2 (Ne.symm hl)
  simp only [Quantum.play, Quantum.online, withoutSign, watched, twiceAsk, watch, keyOfCall, vec, QProg.ofProg_pure, QProg.pure_bind,
    QProg.simulate, viaPre, QProg.ofProg_bind, QProg.bind_assoc, QProg.run]
  have q : ∀ (x : C.PreQ) (k : C.PreSig.R x → QProg C.PreSig C.P.M 1 (Bits × Bits)), (QProg.ofProg (ask (S := C.PreSig) x)).bind k = .query x k :=
    fun _ _ => rfl
  rw [runK_bind]
  simp only [q, runK_sim_query, oracles, Prog.ev_pure]
  simp [fixed, Prog.ev_bind, e, watch, QProg.simulate, QProg.runK_pure, runK_ofProg, Quantum.wins, Ctx.verifyBits', this, b2r]

theorem two_le {β : Type} (H : Fn C.P.M) {p : Prog C.O β} (iv : β → BitVec 128)
    (h : ∀ c, p.ev H (fun t => ind (iv t = c)) ≤ 1 / 2 ^ 128) {F : Vector β 2 → Rat}
    (hF : ∀ s t, F (#v[].push s |>.push t) ≤ ind (iv t = iv s)) : (vec p 2).ev H F ≤ 1 / 2 ^ 128 := by
  simp only [vec, Prog.ev_bind, Prog.ev_pure]
  exact Prog.ev_le _ _ fun s => Rat.le_trans (Prog.ev_mono _ _ fun t => hF s t) (h _)

theorem hit (c : BitVec 128) : avg (fun a : BitVec 128 => ind (a = c)) ≤ 1 / 2 ^ 128 := by
  have := avg_ind_setWidth_eq (Nat.le_refl 128) c
  simp only [BitVec.setWidth_eq] at this
  rw [this]; exact Rat.le_refl

theorem twice_pk (hl : C.P.sigLen ≠ 0) (pk) :
    probQROM (pkAdv C false (withoutSign C 0 (watched C (twiceAsk C))) 2 pk) ≤ 1 / 2 ^ 128 := by
  obtain ⟨N, hN⟩ := probQROM_large (pkAdv C false (withoutSign C 0 (watched C (twiceAsk C))) 2 pk)
  obtain ⟨L, _, c⟩ := exists_covers N
  rw [hN L c]
  refine Es_le fun H => ?_
  simp only [pkAdv, QProg.run, QProg.runK_unif, runK_ofProg_bind]
  refine avg_le fun s => Prog.ev_le _ _ fun a => Prog.ev_le _ _ fun b => ?_
  simp only [Quantum.simGame, runK_ofProg_bind]
  refine two_le H (fun t => t.1.1.pub.ivpre) (fun c => ?_) fun s t => ?_
  · simp only [simToken, bind_eq, pure_eq, lift_bind, lift_pure, Prog.ev_bind, Prog.ev_pure]
    refine Prog.ev_le _ _ fun ans => Prog.ev_le _ _ fun lbl => ?_
    have back : ∀ {β : Type} (p : Prog C.O β), (p.lift C.sprRO).lift C.sprAnswer = p := fun p => Sim.lift_back (S := C.O) (fun _ => rfl) p
    rw [lift_ask (S := C.SprSig) C.sprAnswer (.new _ _)]
    simp only [back, Ctx.sprAnswer, simDraft, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure, Prog.ev_const, Prog.ev_bits]
    exact hit c
  · exact Rat.le_trans (by rw [← Sim.run_overwrite]; exact Rat.le_refl) (twice_play hl _ pk s.1 t.1)

theorem twice_tree (hl : C.P.sigLen ≠ 0) :
    probQROM ((treeAdv C false (withoutSign C 0 (watched C (twiceAsk C))) 2).lift C.treeReal) ≤ 1 / 2 ^ 128 := by
  obtain ⟨N, hN⟩ := probQROM_large ((treeAdv C false (withoutSign C 0 (watched C (twiceAsk C))) 2).lift C.treeReal)
  obtain ⟨L, _, c⟩ := exists_covers N
  rw [hN L c]
  refine Es_le fun H => ?_
  simp only [Sim.treeAdv_lift (h := C.treeReal) (fun _ => rfl), QProg.run, runK_ofProg_bind]
  refine Prog.ev_le _ _ fun kp => two_le H (fun t => t.1.pub.ivpre) (fun c => ?_) fun s t => twice_play hl _ kp.2 s t
  have back : ∀ {β : Type} (p : Prog C.O β), (p.lift (treeRO C)).lift C.treeReal = p := fun p => Sim.lift_back (S := C.O) (fun _ => rfl) p
  simp only [treeToken, bind_eq, pure_eq, lift_bind, lift_pure, Prog.ev_bind, Prog.ev_pure, back]
  refine Prog.ev_le _ _ fun ans => Prog.ev_le _ _ fun lbl => ?_
  rw [lift_ask (S := C.TreeSig) C.treeReal (.tree _ _)]
  simp only [Ctx.treeReal, treeDraft, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure, Prog.ev_const, Prog.ev_bits]
  exact hit c

theorem adv_le {x y η c : Rat} (h : x ≤ c) (c0 : 0 ≤ c) (y0 : 0 ≤ y) (e : 0 ≤ η) : max 0 (x - (1 + η) * y) ≤ c := by
  have := Rat.mul_nonneg e y0
  grind

theorem memoryNeeded : MemoryNeeded := fun s T b hT he => by
  have h := fine s T b hT
  have hl : (faest s T b).P.sigLen ≠ 0 := by show s.params.sigLen ≠ 0; cases s <;> decide
  have n : ((2 ^ 32 : Nat) + 1 : Rat) * (23 * (faest s T b).P.lam * (1 / 2 ^ 128 + stat (faest s T b) (2 ^ 32 + 2 ^ 32) 2) +
      17 / 16 * (1 / 2 ^ 128) + 200 * (2 : Nat) * 2 ^ 17 / 2 ^ 64) + 9 / 10 < 1 - (1 / 2) ^ 4096 - (1 / 2) ^ 4096 := by
    simp only [stat, show (faest s T b).P = s.params from rfl]; clear h hT he hl T; cases s <;> decide +kernel
  have f := signingSucceeds s T b hT
  generalize faest s T b = C at *
  have u : (0 : Rat) ≤ 1 / 2 ^ 128 := by decide +kernel
  have η : (0 : Rat) ≤ 1 / 2 ^ 10 := by decide +kernel
  have w := Rat.le_trans (keySearch_wins h) (twice_real C)
  have f' : probROM (C.keyGen.bind fun kp => (C.sign' kp.1 kp.2 [true] 0).bind fun σ => .pure σ.isNone) ≤ (1 / 2) ^ 4096 := by
    rw [← probQROM_ofProg, QProg.ofProg_bind, probQROM_keyGen]
    exact expect_le _ fun kp => by rw [probQROM_ofProg]; exact (f _ _ _ _).1
  have k : keyTerms C false (withoutSign C 0 (watched C (twiceAsk C))) 2 ≤ 1 / 2 ^ 128 := by
    simp only [keyTerms, he, Ctx.advQPrg, Bool.false_eq_true, ite_false, Rat.add_zero]
    exact adv_le (by rw [probQROM_keyGen]; exact expect_le _ fun kp => twice_pk hl _) u (probQROM_nonneg _) η
  have t : C.advQTree (1 / 2 ^ 10) (treeAdv C false (withoutSign C 0 (watched C (twiceAsk C))) 2) ≤ 1 / 2 ^ 128 :=
    adv_le (twice_tree hl) u (probQROM_nonneg _) η
  refine ⟨twiceAsk C, 2 ^ 32, 2 ^ 17, twice_bounded h, fun pk => (twice_bounded h pk).1 _, ⟨by decide +kernel, Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left leafClash_range.2 (by decide +kernel)) (by decide +kernel)⟩, ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left (c := ((2 ^ 32 : Nat) + 1 : Rat)) (Rat.add_le_add_right (c := 200 * (2 : Nat) * 2 ^ 17 / 2 ^ 64).2 (add_le
    (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right (c := stat C (2 ^ 32 + 2 ^ 32) 2).2 k)
      (Rat.mul_nonneg (show (0 : Rat) ≤ 23 by decide) (Rat.natCast_nonneg (a := C.P.lam))))
    (Rat.mul_le_mul_of_nonneg_left (c := 17 / 16) t (by decide +kernel)))) (by decide +kernel)
  simp only [epsChosen, eps]
  generalize ((2 ^ 32 : Nat) + 1 : Rat) * _ = x at this
  generalize ((2 ^ 32 : Nat) + 1 : Rat) * _ = y at this n
  clear k t h f u η hl he; grind

end Faest.Quantum.Sanity
