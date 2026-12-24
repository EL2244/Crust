import Potluck.Quantum.SanityWin
import Potluck.Tight.Main
/-! The bounds need `keyTerms`, against key search, and `stat`, against a guess. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx
variable {α : Type}

theorem lift_same {C : Ctx} {d} {B : QProg C.TreeSig C.P.M d α} (h : B.AtMost C.isTree (fun _ => false) 0) :
    B.lift C.treeReal = B.lift C.treeIdeal := by
  induction B with
  | pure a => rfl
  | unif n k ih => simp only [QProg.lift]; exact congrArg _ (funext fun i => ih i (h i))
  | query q k ih =>
    rw [QProg.atMost_query] at h
    cases q with
    | ro q => simp only [QProg.lift]; exact congrArg _ (funext fun r => ih r (h.2 r))
    | tree mu δ => exact absurd (h.1 rfl) (by decide)
  | gate U _ k ih => simp only [QProg.lift, ih h]
  | measure b k ih => simp only [QProg.lift]; exact congrArg _ (funext fun i => ih i (h i))
  | qquery x put _ k ih =>
    rw [QProg.atMost_qquery, QProg.touches_false] at h
    simp only [QProg.lift, ih h.2]

theorem tree_zero {C : Ctx} {d} {B : QProg C.TreeSig C.P.M d Bool} (h : B.AtMost C.isTree (fun _ => false) 0) {η : Rat} (e : 0 ≤ η) :
    C.advQTree η B = 0 := by
  have := Rat.mul_nonneg e (probQROM_nonneg (B.lift C.treeIdeal))
  simp only [Ctx.advQTree, lift_same h]; grind

theorem hides_zero (s T b strong) (hT : (faest s T b).TablesOK) (hW : (faest s T b).WtreeInjective) {A q}
    (hA : (faest s T b).QPreBounded A q 0 0) (K) : Tight.TreeHides (faest s T b) strong A 0 K 0 :=
  have r := Tight.resources s T b strong hT hW A q 0 hA (by decide)
  ⟨by rw [tree_zero (Res.tree_calls strong A 0) Rat.le_refl]; exact Rat.le_refl, by rw [tree_zero r.1.1 Rat.le_refl]; exact Rat.le_refl,
    fun f l _ B hB => by rw [tree_zero (r.2 f l B hB).1 Rat.le_refl]; exact Rat.le_refl⟩

theorem bounds_eq {C : Ctx} (strong A q) : ∀ ε ∈ bounds C strong A q, ε = 44 * C.P.lam * (keyTerms C strong A 0 + stat C q 0) := by
  have t := tree_zero (Res.tree_calls strong A 0) (η := 1 / 2 ^ 10) (by decide +kernel)
  have p : prpSum C A 0 = 0 := rfl
  simp [bounds, Ctx.qPreBound, Ctx.qPreBoundPRP, Tight.bound, t, p, Final.sumTo_eq, lsum_zero, Rat.add_zero]

theorem keyTermsNeeded : KeyTermsNeeded := fun strong s T b hT hW => by
  have h := fine s T b hT
  have hA := preSearch_bounded h
  have w : 1 - (1 / 2) ^ 4096 ≤ probQROM ((faest s T b).qPreGame strong (preSearch _)) := by rw [preSearch_prob]; exact keySearch_wins h
  have n : 44 * ((faest s T b).P.lam : Rat) * stat (faest s T b) (2 * (faest s T b).P.M * 2 ^ 32) 0 + 9 / 10 < 1 - (1 / 2) ^ 4096 := by
    simp only [stat, show (faest s T b).P = s.params from rfl]; clear w hA h hT hW T; cases s <;> decide +kernel
  refine ⟨_, _, hA, fun _ => via_unitary _, hides_zero s T b strong hT hW hA 0, fun ε e => ?_⟩
  rw [bounds_eq _ _ _ ε e, Rat.mul_add]
  clear e hA h; grind

/-- A signature of zeros. -/
def zeroSig (C : Ctx) : Signature C.P :=
  ⟨.replicate _ 0, .replicate _ 0, .replicate _ 0, 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, 0, 0, 0⟩
def guess (C : Ctx) : C.QPreForger := ⟨1, fun _ => .pure ([], (zeroSig C).toBits)⟩

theorem verify_zero {C : Ctx} (hP : Ctx.ParamsOK C.P) (h0 : C.admissible 0 = true) (pk) :
    probROM (C.verifyBits' pk [] (zeroSig C).toBits) = 1 / 2 ^ C.P.lam := by
  have a := (Ctx.admissible_iff hP _).1 h0
  have g : C.grindOk (zeroSig C).ch3 = true := a.1
  have o : C.openingOk ((zeroSig C).ch3.setWidth _) (zeroSig C).nodes.toList = true := by
    have := a.2
    simp only [Ctx.openingOk, zeroSig, Vector.toList_replicate, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨this, by simp⟩
  rw [verifyBits_toBits, probROM_eq]
  unfold Ctx.verify' Ctx.digest Ctx.label
  simp only [bind_eq, pure_eq, g, o, Bool.not_true, Bool.false_eq_true, ite_false]
  refine skip (atMost_hash ..) (fun _ _ => rfl) fun _ _ h => skip (atMost_hash ..) h fun _ _ h => skip (atMost_hash ..) h fun _ _ h =>
    skip (atMost_uhash _) h fun _ _ h => skip ((atMost_reconstruct ..).mono (by simp [Ctx.costRec, tg])) h fun _ _ h =>
    skip (atMost_hash ..) h fun _ _ h => skip (atMost_hash ..) h fun _ _ h => ?_
  rw [Ctx.hash, bind_assoc', wp_bind, wp_ask_miss (h _ rfl)]
  simp only [pure_bind', wp_pure, beq_iff_eq]
  exact avg_ind_setWidth_eq (by unfold Params.M; omega) _

theorem guess_game (C : Ctx) (strong) : probQROM (C.qPreGame strong (guess C)) =
    probROM (C.keyGen.bind fun kp => C.verifyBits' kp.2 [] (zeroSig C).toBits) := prob_eq_classical fun H => by
  simp only [Ctx.qPreGame, guess, QProg.run, runK_ofProg_bind, QProg.simulate, QProg.pure_bind, runK_ofProg, ext_qnorm_init,
    Rat.mul_one, bind_eq, pure_eq, isFresh_nil, Bool.and_true, bind_pure', Prog.ev_bind]

theorem guess_pk (C : Ctx) (strong pk) : probQROM (pkAdv C strong (guess C) 0 pk) =
    probROM (C.verifyBits' pk [] (zeroSig C).toBits) := prob_eq_classical fun H => by
  have e : ∀ sel, C.overrideCap sel { recs := [] } = fun _ => none := fun sel => funext fun q => by
    simp [Ctx.overrideCap, Ctx.override]
  have a : askOver C (fun _ => none) = fun q => ask (S := C.O) q := rfl
  have b : askOver C (fun q => List.lookup q ([] : Cache C.P.M)) = fun q => ask (S := C.O) q := rfl
  simp only [pkAdv, Quantum.simGame, vec, QProg.run, QProg.runK_unif, runK_ofProg_bind, Prog.ev_pure, Vector.toList_mk, List.map_nil, List.reverse_nil, e,
    overwrite, Quantum.play, Quantum.online, guess, QProg.simulate, QProg.pure_bind, Quantum.wins, a, b, QProg.simulate_ofProg, isFresh_nil, Bool.and_true, bind_pure']
  have f := simulate_forward (S := C.O) (S' := C.O) (σ := Unit) (fun q => ask (S := C.O) q) (C.verifyBits' pk [] (zeroSig C).toBits) ()
  have i : ∀ p : Prog C.O Bool, p.lift (fun q => ask (S := C.O) q) = p := fun p => lift_id p
  simp only [i] at f ⊢
  simp only [f, Prog.ev_bind, Prog.ev_pure, QProg.runK_pure, ext_qnorm_init, Rat.mul_one, Prog.ev_const, avg_const]

theorem hides_mono {C : Ctx} {strong A qp K} {a b : Rat} (h : Tight.TreeHides C strong A qp K a) (e : a ≤ b) :
    Tight.TreeHides C strong A qp K b :=
  ⟨Rat.le_trans h.1 e, Rat.le_trans h.2.1 e, fun f l hl B hB => Rat.le_trans (h.2.2 f l hl B hB) e⟩

theorem statNeeded : StatNeeded := fun s T b hT hW he => by
  have hP := (faest_OK s T b hT).params
  have v := verify_zero hP (admissible_zero s T b)
  have hA : ∀ q, (faest s T b).QPreBounded (guess _) q 0 0 := fun q pk => ⟨fun _ => trivial, trivial, trivial⟩
  have hh := hides_zero s T b false hT hW (hA 0)
  generalize faest s T b = C at *
  have u := Rat.le_of_lt (Tight.Early.inv_pow_pos C.P.lam)
  have k : keyTerms C false (guess C) 0 = 0 := by
    simp only [keyTerms, he, Ctx.advQPrg, probQROM_keyGen, probQROM_bits, guess_pk, v, expect_const, avg_const, Bool.false_eq_true, ite_false]
    grind
  have g : ∀ p : Rat, 0 ≤ (64 * p ^ 2 + 8 * 2 ^ 86) / 2 ^ C.P.lam := fun p => by
    have := pow_two_nonneg p
    rw [Rat.div_def, Rat.one_mul] at u
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by clear u; grind) u
  refine ⟨guess C, fun _ => trivial, hh 0, ?_, fun q => ⟨hA q, ⟨?_, ?_⟩, fun ε e => by rw [bounds_eq _ _ _ ε e, k, Rat.zero_add]⟩⟩
  · rw [guess_game, ← probQROM_ofProg, QProg.ofProg_bind, probQROM_keyGen]
    simp only [probQROM_ofProg, v, expect_const]
  · rw [k]; exact g _
  · exact hides_mono (hh 64) (Rat.add_nonneg (g _) (by decide +kernel))

end Faest.Quantum.Sanity
