import Sylvanite.Proof.Impl.ReducePubDefs
import Sylvanite.Proof.Impl.ProtoKeys
import Sylvanite.Proof.Impl.ReduceGauss
/-! publish.rs: KeyGen attempts, their routing, and the numbers of coins. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Reduce
open Cost Hash Nizk Consts

theorem digest_at_of (w : Slice U64) (hl : num(digestWords) ≤ w.length) :
    wire.digest_at w ⦃ d => digestV d = digestOf (wordsV w.val) 0 ⦄ := by
  refine WP.spec_mono (digest_at_spec w hl) fun d hd => funext fun i => ?_
  have := congrArg (·.getD i 0) hd
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, dif_pos, List.getElem?_take,
    if_pos, Option.getD_some] at this
  simpa [digestOf] using this

theorem try_key_spec (E : Env) (a : Fin E.S.P.keyTries) (ha : a.val = 0) (seed : Slice U64)
    (hl : seed.length = num(digestWords)) :
    publish.try_key E.cx seed ⦃ b =>
      (Cost.succeeds E.Z a (digestOf (wordsV seed.val) 0)).val E.H = some b ⦄ := by
  have e : (Cost.succeeds E.Z a (digestOf (wordsV seed.val) 0)).val E.H =
      some (E.keyOf (E.sigmaOf (digestOf (wordsV seed.val) 0) a)).isSome := by
    have := E.val_attempt (digestOf (wordsV seed.val) 0) a
    rw [← Seeding.val_lift] at this
    refine Eq.trans (Comp.val_map _ _ _) ?_
    exact congrArg (Option.map Option.isSome) this
  unfold publish.try_key
  step with digest_at_of seed hl.ge as ⟨d, hd⟩
  step with key_attempt_spec E d 0#u32 as ⟨o, ho⟩
  rw [e, ha, ← hd]
  change match E.keyOf (E.sigmaOf (digestV d) 0) with | some k => _ | none => _ at ho
  cases ek : E.keyOf (E.sigmaOf (digestV d) 0) with
  | none => rw [ek] at ho; subst ho; simp
  | some k => rw [ek] at ho; obtain ⟨x, rfl, -⟩ := ho; simp

omit [Hashing 𝒪] in
theorem kindOf_getD (b : List Byte) : kindOf b = (b.getD 4 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [kindOf, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · have := Fips202.getLsbD_laneOfBytes (b.take 8) (i + 32) (by omega) (by simp)
    rw [show (i + 32) / 8 = 4 by omega, show (i + 32) % 8 = i by omega] at this
    simpa [hi, wordAt, BitVec.getLsbD, List.getD_eq_getElem?_getD, List.getElem?_take] using this
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow ((b.getD 4 0).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {cx : params_ctx.Ctx}

omit [Hashing 𝒪] in
theorem is_public_spec (nZ zS) (b : Slice U8) :
    publish.is_public b ⦃ r => r = (C.parts c k nZ zS).shared (bytesV b.val) ⦄ := by
  change _ ⦃ r => r = decide (kindOf _ = 0x10 ∨ (0x80 ≤ kindOf _ ∧ kindOf _ ≠ 0x87)) ⦄
  rw [kindOf_getD]
  unfold publish.is_public
  have e1 : tags.X_A.val = 0x10 := by simp [tags.X_A]
  have e2 : tags.SYS_PK.val = 0x80 := by simp [tags.SYS_PK]
  have e3 : (tags.SYS_PK ||| tags.N_COINS).val = 0x87 := by simp [tags.SYS_PK, tags.N_COINS]
  simp only [lift, bind_tc_ok]
  split
  · have hl : 4 < b.val.length := by scalar_tac
    step as ⟨x, hx⟩
    have : ((bytesV b.val).getD 4 0).toNat = x.val := by simp [bytesV, hx, hl]
    rw [this]
    split
    · simp only [WP.spec_ok]; rw [eq_comm, decide_eq_true_iff]; left; scalar_tac
    · split
      · simp only [WP.spec_ok]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne, ne_eq, UScalar.eq_equiv, e3]
        have : x.val ≠ 0x10 := by scalar_tac
        have : 0x80 ≤ x.val := by scalar_tac
        omega
      · simp only [WP.spec_ok]
        rw [eq_comm, decide_eq_false_iff_not]
        have : x.val ≠ 0x10 := by scalar_tac
        have : x.val < 0x80 := by scalar_tac
        omega
  · have hl : b.val.length ≤ 4 := by scalar_tac
    simp [bytesV, List.getD_eq_getElem?_getD, hl]

omit [Hashing 𝒪] in
theorem coins_b_spec {z} {p : nizk_pk.ParamsPk} (hp : ParamsPk.Rep z p k) :
    nizk_b.coins_b p.b ⦃ n => n.val = k.nCoins ∧ n.val ≤ 2 ^ 22 ⦄ := by
  obtain ⟨logq, ψq, hb⟩ := hp.b
  obtain ⟨d1, d2, d3, d4, d5⟩ := hp.decs
  have um := usize_max_ge
  have r1 := hb.decs.rows; have r2 := hb.decs.ell; have r3 := hb.nr; have r4 := hb.rho; have r5 := hb.d1
  have r6 : p.b.k.val ≤ 512 := hp.lay.k ▸ hp.lay.small.2.2.2.2.2
  have m1 : p.b.m.val * (p.b.decs.ell.val + 1) ≤ 2 ^ 12 * 2 ^ 9 := Nat.mul_le_mul (by omega) (by omega)
  have m2 : (4 * p.b.rho.val + p.b.decs.eta.val) * p.b.decs.d1.val ≤ 2 ^ 9 * 2 ^ 10 :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold nizk_b.coins_b
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩
  step as ⟨a5, e5⟩
  step as ⟨a6, e6⟩
  refine ⟨?_, by rw [e6, e5, e4, e3, e2, e1]; omega⟩
  rw [e6, e5, e4, e3, e2, e1, r5, hp.lay.rows, hp.lay.k, d3, d4, hp.tail.1, KeyCfg.nCoins, hp.tail.2.1]; ring

omit [Hashing 𝒪] in
theorem leaves_spec {z} {p : nizk_pk.ParamsPk} (hp : ParamsPk.Rep z p k) :
    (1#usize <<< p.b.decs.logn : Result Usize) ⦃ n => n.val = 2 ^ k.logD ∧ n.val ≤ 2 ^ 16 ⦄ := by
  obtain ⟨logq, ψq, hb⟩ := hp.b
  have l := hb.decs.logn
  have : 2 ^ p.b.decs.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) l
  have um := usize_max_ge
  have nb := System.Platform.le_numBits
  have : p.b.decs.logn.val < System.Platform.numBits := by omega
  step as ⟨n, hn, _⟩
  have : n.val = 2 ^ p.b.decs.logn.val := by
    rw [hn, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
  exact ⟨hp.decs.1 ▸ this, by omega⟩

omit [Hashing 𝒪] in
theorem words_spec (wf : Ctx.WF cx C) (ha : PkAgrees cx.s suites.COS_T k) (zS)
    (cs : Slice U64) (hl : cs.length ≤ 64) :
    publish.words cx cs ⦃ a => a.val.map (·.val) =
      (C.parts c k (k.J * (2048 * (cs.length + 1))) zS).sizes ⦄ := by
  have eJ := ha.pk.2.2.2.2.2.2.2.1
  have um := usize_max_ge
  have hJ := ha.guard.2.1
  unfold publish.words params.HW
  simp only [bind_tc_ok, mul_lit (a := 2#usize) (b := num(digestWords)#usize) num(2 * digestWords)#usize (by simp),
    mul_lit (a := 4#usize) (b := num(digestWords)#usize) num(4 * digestWords)#usize (by simp)]
  step with params_pk_spec wf.rg.zq ha as ⟨p, hp, _⟩
  step with gauss_words_spec cs cx.s.pk.jg hl (by omega) as ⟨i, hi⟩
  step with coins_b_spec hp as ⟨n, hn, _⟩
  have e : draw.WIDE.val = 5 := by simp [draw.WIDE]
  have : draw.WIDE.val * n.val ≤ Usize.max := by rw [e]; omega
  step as ⟨i2, h2⟩
  step with leaves_spec hp as ⟨i3, h3, _⟩
  step as ⟨i4, h4⟩
  simp only [Array.make_val, List.map, parts, hi, h2, h4, h3, hn, e, eJ, gaussTries]
  simp; omega

end Sylvanite.Impl.Reduce
