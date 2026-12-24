import Potluck.Spec.QuantumThreshold
import Potluck.Quantum.LiftClassical
import Potluck.Quantum.NoKeyPred
import Potluck.Threshold.Main
import Faest.QProof.Rec
import Faest.QProof.QSanityExt
/-! The threshold theorem for quantum forgers. -/
namespace Faest.Quantum.Lift
open Prog hiding pure bind val
open Group Thr.Asm Thr.Count
open Thr (ex ex_bind ex_pure)
variable {G : Group} {m d : Nat} {α : Type}

theorem ev_ex (H : Fn m) (p : Prog (RO m) α) (f) : p.ev H f = ex H p f := ev_eq_expect H p f

theorem qProbWith_eq (H : Fn m) (p : QProg (RO m) m d Bool) : qProbWith H p = p.run H (qinit d) b2r := by
  have := ev_weight H p (qinit d) 0
  simp only [Rat.zero_add] at this
  exact (ev_eq_expect H _ _).symm.trans this

theorem b2r_ind : b2r = fun b => ind (b = true) := funext b2r_eq

section fixed
variable (H : Fn G.C.P.M) {A : G.QuantumForger} {B : G.Forger} (hB : ∀ pk, Acts H (·.2 = []) (qinit A.d) (A.run pk) (B pk))

/-- The quantum experiment, with payoff `F`. -/
noncomputable def qreal (A : G.QuantumForger) (F : PK G.C.P → Bits × List Bits → State G → Rat) : Rat :=
  (G.C.keyGen (S := Sig.empty)).expect fun kp => (G.deal (S := Sig.empty) ⟨kp.1⟩).expect fun sh => avg fun keys : G.PairKeys =>
    ((A.run kp.2).against (G.oracles kp.1 kp.2 sh keys) {}).runK H (qinit A.d) fun r χ => F kp.2 r.1 r.2 * qnorm χ

theorem play_eq (f) : qProbWith H (G.quantumPlay A f) = qreal H A fun pk o s => ex H (f pk (o, s)) b2r := by
  simp only [qProbWith_eq, quantumPlay, run_bind, runK_ofProg, run_ofProg, ev_ex, ex_keyGen, ex_deal, samples_keys.ex, qreal]

include hB in
theorem qreal_eq {F} (hF : ∀ pk o s, o.2 = [] → F pk o s = 0) : qreal H A F = qnorm (qinit A.d) * real H B F := by
  simp only [qreal, real, ← expect_mul_left, ← avg_mul_left]
  refine congrArg _ (funext fun kp => congrArg _ (funext fun sh => avg_congr fun keys => ?_))
  rw [← ev_ex]; exact hB kp.2 _ _ _ (fun r => F kp.2 r.1 r.2) fun r => hF _ _ _

theorem forges_ne {strong pk o} {s : State G} (h : Forges H strong pk o s) : o.2 ≠ [] :=
  List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h.2.2.1)

include hB in
theorem qgame_eq (strong) : qProbWith H (G.quantumGame strong A) =
    qnorm (qinit A.d) * real H B fun pk o s => ind (G.singleUse s = true ∧ Forges H strong pk o s) := by
  rw [← qreal_eq H hB fun pk o s e => ind_false fun h => forges_ne H h.2 e, quantumGame, play_eq]
  have hm (pk msg l f) := ex_mapList H (noCoin_verify G.C pk msg) l f
  simp only [b2r_eq, bind_eq, pure_eq, ex_bind, ex_pure, hm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, id, Forges, and_assoc]

include hB in
theorem qreduction_eq (strong) : qProbWith H (G.C.qPreGame strong (G.quantumReduction A)) =
    qnorm (qinit A.d) * probWith H (G.C.preGame strong (G.reduction B)) := by
  have sim (pk) : Acts H (·.2 = []) (qinit A.d) _ (G.simulated pk (B pk)) :=
    Acts.after (G.deal 0) fun share => Acts.after (vec (vec (bits _) _) _) fun keys =>
      ((((hB pk).simulate (G.outer share keys) {}).simulate (G.middle pk) {}).simulate (G.inner pk) {}).map (·.1.1.1) fun _ h => h
  have red (pk) : Acts H (·.2 = []) (qinit A.d) ((G.quantumReduction A).run pk) (G.reduction B pk) :=
    ((sim pk).simulate G.recordIssued []).map (fun r => (r.1.1, pick G r.1 r.2)) fun r h => by
      simp only [pick, show r.1.2 = [] from h]; rfl
  rw [qProbWith_eq, Thr.probWith_eq, ← ev_ex, ← b2r_ind]
  simp only [Ctx.qPreGame, Ctx.preGame, run_bind, runK_ofProg, run_ofProg, bind_eq, pure_eq, ev_bind, ev_pure]
  rw [← ev_mul_left]
  refine congrArg _ (funext fun kp => red kp.2 _ _ _ _ fun r h => ?_)
  have : Signature.parse G.C.P [] = none := ite_eq_right (by simp [Params.sigLen])
  simp only [show r.1.2 = [] from h, Ctx.verifyBits', this]; rfl

include hB in
theorem qcoll_le : qnorm (qinit A.d) * real H B (fun pk o s => ind (o.2 ≠ [] ∧ Hashed H pk s.votes ∧ Coll H pk o.1 s)) ≤
    qProbWith H (G.quantumCollision A) := by
  rw [← qreal_eq H hB fun pk o s e => ind_false fun h => h.1 e, quantumCollision, play_eq]
  refine expect_mono _ fun kp => expect_mono _ fun sh => avg_mono fun keys =>
    runK_mono _ _ (fun r χ => Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)) _
  have hd (pk m) : G.C.hash .H20 (G.C.z0 pk m) (2 * G.C.P.lam) = G.C.digest pk m := rfl
  simp only [Ctx.collisionGame, bind_eq, pure_eq, ex_bind, ex_pure, hd, ex_digest, b2r_eq]
  refine ind_mono ?_
  rintro ⟨-, hr, e, he, hc⟩
  generalize hf : List.find? _ _ = x
  cases x with
  | none => exact absurd (decide_eq_true hc) (List.find?_eq_none.1 hf e he)
  | some x =>
    have h1 := List.find?_some hf
    rw [decide_eq_true_eq, hr x (List.mem_of_find?_eq_some hf)] at h1
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨fun h => h1.1 (List.append_cancel_left h).symm, h1.2.symm⟩

theorem over_pow_nonneg (a n : Nat) : (0 : Rat) ≤ a / 2 ^ n := by
  rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))

theorem scale {w a b c i e x : Rat} (w0 : 0 ≤ w) (w1 : w ≤ 1) (e0 : 0 ≤ e) (h1 : a ≤ b + c) (h2 : b ≤ i + e) (h3 : w * c ≤ x) :
    w * a ≤ w * i + x + e := by
  have := Rat.mul_le_mul_of_nonneg_left h1 w0
  have := Rat.mul_le_mul_of_nonneg_left h2 w0
  have := Rat.mul_le_mul_of_nonneg_right w1 e0
  grind

theorem fixed_le (h : Hops G) {q} (hA : G.QuantumBounded A q) (strong) :
    qProbWith H (G.quantumGame strong A) ≤ qProbWith H (G.C.qPreGame strong (G.quantumReduction A))
      + qProbWith H (G.quantumCollision A) + G.epsThreshold q := by
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun pk =>
    dequantise H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run pk) (qinit A.d)
  have acts := fun pk => (hB pk).1
  have lim : Limited B q := fun pk => by
    obtain ⟨-, a, -, b, -, c⟩ := hA pk
    exact ⟨(hB pk).2 _ _ _ b, (hB pk).2 _ _ _ a, (hB pk).2 _ _ _ c⟩
  rw [qgame_eq H acts, qreduction_eq H acts, reduction_eq]
  refine scale (qnorm_nonneg _) (qnorm_init_le _) (Rat.add_nonneg (over_pow_nonneg _ _) (over_pow_nonneg _ _)) ?_
    (hops H h lim (Picks H strong)) (qcoll_le H acts)
  simp only [real, ex, ← expect_add, ← avg_add]
  refine expect_mono _ fun kp => expect_mono _ fun sh => avg_mono fun keys => expect_mono_on (hashed H _ _ _ _ _) fun r hr =>
    Rat.le_trans (ind_mono fun w => Classical.or_iff_not_imp_right.2 fun hn => ?_) (ind_or_le _ _)
  exact winsMid H w.1 (fun c => hn ⟨forges_ne H w.2, hr, c⟩) fun L => picks H strong _ _ _ L w.2
end fixed

/-! ## Counting -/
variable {A : G.QuantumForger} {q : Budget}

theorem hash_calls (hA : G.QuantumBounded A q) (pk t) :
    (A.run pk).AtMost (topC (· = t) false false (Tag.H20 = t)) (·.tag = t) (qReduction q t) := by
  obtain ⟨h, -, -, -, h1, h2⟩ := hA pk
  unfold qReduction; split <;> rename_i e
  · exact count_union (h t) (count_union (S := G.Api) (c := fun x => Call.isRound1 x || Call.isRound2 x) h1 h2 (by simp)) fun x => by
      cases x <;> simp [topC, Call.isRO, Call.isRound1, Call.isRound2]
  · exact count_mono (h t) fun x => by cases x <;> simp [topC, Call.isRO, Ne.symm e]

theorem reduction_count {r sg pr c' n pk} (h : (A.run pk).AtMost (topC r sg pr (r .H20)) c' n) :
    ((G.quantumReduction A).run pk).AtMost (lowC r sg pr) c' n :=
  QProg.AtMost.map (count_sim (g := G.recordIssued) (fun h => sim1 (fun q _ => (atMost_ask q).map _) h)
    (QProg.AtMost.bind0 (QProg.atMost_ofProg (deal0 G 0)) fun sh =>
      QProg.AtMost.bind0 (QProg.atMost_ofProg (vec0 (vec0 (atMost_bits _ _) _) _)) fun keys =>
      (count_sim (fun h => inner_count h pk) (count_sim (fun h => middle_count h pk)
        (count_sim (fun h => outer_count h sh keys) h {}) {}) {}).map (·.1.1.1)) []) fun r => (r.1.1, pick G r.1 r.2)

theorem bounded (hA : G.QuantumBounded A q) {Q} (hQ : ∀ t, qReduction q t ≤ Q) :
    G.C.QPreBounded (G.quantumReduction A) Q q.sign q.presign := fun pk => by
  obtain ⟨-, -, hs, hp, -⟩ := hA pk
  refine ⟨fun t => (count_mono (reduction_count (hash_calls hA pk t)) fun x => ?_).mono (hQ t),
    count_mono (reduction_count (r := fun _ => false) (sg := true) (pr := false) (count_mono hs fun x => ?_)) fun x => ?_,
    count_mono (reduction_count (r := fun _ => false) (sg := false) (pr := true) (count_mono hp fun x => ?_)) fun x => ?_⟩ <;>
  cases x <;> exact id

theorem collision_count (hA : G.QuantumBounded A q) :
    (G.quantumCollision A).AtMost is20 is20 (qReduction q .H20 + q.sign + 3) :=
  QProg.AtMost.bind0 (QProg.atMost_ofProg (keyGen0 G)) fun kp => QProg.AtMost.bind0 (QProg.atMost_ofProg (deal0 G _)) fun sh =>
  QProg.AtMost.bind0 (QProg.atMost_ofProg (vec0 (vec0 (atMost_bits _ _) _) _)) fun keys =>
  QProg.AtMost.bind (count_sim (fun h => oracles_digests h kp.1 kp.2 sh keys)
    (count_union (hash_calls hA kp.2 .H20) (hA kp.2).2.2.1 fun x => by cases x <;> simp [topC, Call.isSign]) {}) fun _ =>
  QProg.atMost_ofProg ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩

/-! ## The random oracle -/

theorem allLog_skip {β : Type} {H : Fn m} {g : α → QProg (RO m) m d β} {Q} (h : ∀ a c, (g a).AllLog H c Q)
    (p : QProg (RO m) m d α) (c) : (p.bind g).AllLog H c Q := by
  induction p generalizing c <;> simp [QProg.bind, QProg.AllLog, *]

theorem near_root (n : Nat) : ∃ j, 3 ≤ j ∧ 5 * (n + 1) ≤ j * j ∧ j * j ≤ 9 * (n + 1) := by
  induction n with
  | zero => exact ⟨3, by decide⟩
  | succ n ih =>
    obtain ⟨j, a, b, c⟩ := ih
    by_cases h : 5 * (n + 2) ≤ j * j
    · exact ⟨j, by omega⟩
    · have := Nat.mul_le_mul_right j a
      exact ⟨j + 1, by simp only [Nat.mul_succ, Nat.succ_mul j]; omega⟩

theorem collision_bound (C : Ctx) {p : QProg C.O C.P.M d Bool} {n : Nat} (hn : p.AtMost is20 is20 (n + 1))
    (h : ∀ H, p.AllLog H [] fun b c => b = true → C.CollT .H20 (2 * C.P.lam) c) :
    probQROM p ≤ 9 * ((n + 2 : Nat) : Rat) ^ 3 / 2 ^ (2 * C.P.lam) := by
  obtain ⟨j, j3, lo, hi⟩ := near_root n
  have two : ∀ k : Nat, (0 : Rat) < (2 ^ k)⁻¹ := fun k => Rat.inv_pos.2 (Rat.pow_pos (by decide))
  have split : ∀ a b : Nat, ((2 : Rat) ^ (a + b))⁻¹ = (2 ^ a)⁻¹ * (2 ^ b)⁻¹ := fun a b => by
    rw [Lean.Grind.Semiring.pow_add, Rat.inv_mul_rev, Rat.mul_comm]
  have small : ∀ k, ((2 : Rat) ^ (2 * C.P.lam + k))⁻¹ ≤ (2 ^ (2 * C.P.lam))⁻¹ := fun k => by
    induction k with
    | zero => exact Rat.le_refl
    | succ k ih =>
      rw [← Nat.add_assoc, split _ 1]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by decide +kernel : ((2 : Rat) ^ 1)⁻¹ ≤ 1) (Rat.le_of_lt (two _))) (by rwa [Rat.mul_one])
  have sm := small (6 * C.P.lam + 64)
  rw [show 2 * C.P.lam + (6 * C.P.lam + 64) = C.P.M by unfold Params.M; omega] at sm
  have cast : ∀ {a b : Nat}, a ≤ b → (a : Rat) * (2 ^ (2 * C.P.lam))⁻¹ ≤ b * (2 ^ (2 * C.P.lam))⁻¹ := fun h =>
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (Rat.le_of_lt (two _))
  obtain ⟨r, r0, rr⟩ : ∃ r : Rat, 0 < r ∧ r * r = (j * j : Nat) * (2 ^ (2 * C.P.lam))⁻¹ :=
    ⟨j * (2 ^ C.P.lam)⁻¹, Rat.mul_pos (Rat.natCast_pos.2 (by omega)) (two _), by
      rw [Nat.two_mul, split, Rat.natCast_mul]
      generalize ((2 : Rat) ^ C.P.lam)⁻¹ = y; clear cast sm small split two h hn lo hi; grind⟩
  refine Rat.le_trans (record (tags := [.H20]) (by decide) (NoKey.recP_digest C (n + 1) Rat.le_refl) (r := fun _ => r) (r0 := r)
    (fun _ _ => ⟨r0, ?_⟩) ⟨r0, ?_⟩ p (fun _ => n + 1) (fun t ht => by rw [List.mem_singleton.1 ht]; exact hn) (Nat.le_refl _) h) ?_
  · have := cast lo; rwa [← rr, Rat.natCast_mul, Rat.mul_assoc] at this
  · rw [rr]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left sm Rat.natCast_nonneg) (cast (by omega))
  · have := cast (show j * j ≤ 9 * (n + 2) by omega)
    rw [← rr] at this
    have := Rat.mul_le_mul_of_nonneg_left this (sq_pos ((n : Rat) + 2))
    revert this
    simp only [lsum_cons, lsum_nil, Rat.div_def, Rat.natCast_mul, Rat.natCast_add]
    generalize ((2 : Rat) ^ (2 * C.P.lam))⁻¹ = y
    clear this rr cast sm small split two h hn lo hi; grind

theorem collision_le (hA : G.QuantumBounded A q) :
    probQROM (G.quantumCollision A) ≤ 9 * ((qReduction q .H20 + q.sign + 4 : Nat) : Rat) ^ 3 / 2 ^ (2 * G.C.P.lam) := by
  refine collision_bound G.C (n := qReduction q .H20 + q.sign + 2) (collision_count hA) fun H => ?_
  iterate 4 refine allLog_skip (fun _ _ => ?_) _ _
  intro h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self, rfl, rfl,
    fun e => h.1 (congrArg Query.inp e), h.2⟩

theorem transfer {d₁ d₂ : Nat} {p : QProg (RO m) m d Bool} {p₁ : QProg (RO m) m d₁ Bool} {p₂ : QProg (RO m) m d₂ Bool} {ε : Rat}
    (h : ∀ H, qProbWith H p ≤ qProbWith H p₁ + qProbWith H p₂ + ε) : probQROM p ≤ probQROM p₁ + probQROM p₂ + ε := by
  obtain ⟨N, hN⟩ := probQROM_large p
  obtain ⟨L, -, c, w₁, w₂⟩ := exists_list p₁ p₂ N
  rw [hN L c, probQROM_eq w₁, probQROM_eq w₂]
  simpa only [qProbWith_eq, Es_add, Es_const, E0] using Es_mono (L := L) (H := fun _ => 0) h

theorem rom_le (h : Hops G) (hA : G.QuantumBounded A q) (strong) :
    probQROM (G.quantumGame strong A) ≤ probQROM (G.C.qPreGame strong (G.quantumReduction A)) + G.epsQuantum q := by
  rw [epsQuantum, ← Rat.add_assoc]
  exact Rat.le_trans (transfer fun H => fixed_le H h hA strong) (Rat.add_le_add_right.2 (Rat.add_le_add_left.2 (collision_le hA)))

/-! ## What holds on every path -/
variable {S S' : Sig} {β σ : Type}

theorem always_bind {Q : β → Prop} {p : QProg S m d α} {f : α → QProg S m d β} (h : p.Always fun a => (f a).Always Q) :
    (p.bind f).Always Q := by
  induction p <;> simp_all [QProg.bind, QProg.Always]

theorem always_ofProg {Q : α → Prop} {p : Prog S α} (h : All Q p) : (QProg.ofProg p : QProg S m d α).Always Q := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun r => ih r (h r)

theorem always_after {Q : β → Prop} {p : Prog S α} {f : α → QProg S m d β} (h : ∀ a, (f a).Always Q) :
    ((QProg.ofProg p).bind f).Always Q := always_bind (always_ofProg (all_of_forall h _))

theorem all_forall {ι : Type} {Q : ι → α → Prop} {p : Prog S α} (h : ∀ i, All (Q i) p) : All (fun a => ∀ i, Q i a) p := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun j => ih j fun i => h i j
  | query q k ih => exact fun r => ih r fun i => h i r

theorem always_sim {g : Handler S S' σ} {Q : α × σ → Prop} {s} (p : QProg S m d α) (h : ∀ P : Prog S α, All Q (P.simulate g s)) :
    (p.against g s).Always Q := by
  induction p generalizing s with
  | pure a => exact h (.pure a)
  | unif n k ih => exact fun i => ih i h
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun r => ih r h
  | qquery x put _ k ih => exact ih h
  | query q k ih =>
    have := all_forall fun P : Prog S α => all_bind.1 (simulate_query .. ▸ h (.query q fun _ => P))
    exact always_bind (always_ofProg (this.mono fun r e => ih r.1 e))

end Quantum.Lift
open Quantum.Lift

theorem qThresholdToPre : QThresholdToPre := fun s T b _ _ _ r hf hn _ _ hA H strong =>
  fixed_le H (Thr.faestHops s T b r hf hn) hA strong

theorem qThresholdToPreROM : QThresholdToPreROM := fun s T b _ _ _ r hf hn _ _ hA strong =>
  rom_le (Thr.faestHops s T b r hf hn) hA strong

theorem qThresholdResources : QThresholdResources := fun _ _ _ _ _ _ _ _ _ _ _ hA =>
  ⟨fun _ hQ => bounded hA hQ, collision_count hA⟩

open Prog Thr.Once in
theorem qSingleUseDigests : QSingleUseDigests := fun G A hf => by
  refine always_after fun kp => always_after fun sh => always_after fun keys => always_bind (always_sim _ fun P => ?_)
  refine (all_simulate (I := fun s : G.State => Thr.Once.Inv (fun _ _ => True) s.corrupt s.votes) (fun q s h => ?_) P (s := {})
    ⟨Nat.zero_le _, nofun, fun _ => nofun⟩).mono fun r h => h.singleUse hf fun _ _ _ _ => id
  have := inv_step (k := kp.1) (pk := kp.2) (share := sh) (keys := keys) ask (fun _ => all_of_forall (fun _ => trivial) _) q s h
  rwa [lift_id] at this

theorem Quantum.Lift.compose (h : QPreUnforgeable) (h' : QPreUnforgeablePRP) : QThresholdUnforgeable := by
  intro s T b n t f r hf hn G A q hA hT hW hs hp strong Q hQ
  have hB := bounded hA hQ
  rw [hs] at hB
  have le := qThresholdToPreROM s T b n t f r hf hn A q hA strong
  exact ⟨Rat.le_trans le (Rat.add_le_add_right.2 (h s T b strong hT hW _ _ _ hB hp)),
    Rat.le_trans le (Rat.add_le_add_right.2 (h' s T b strong hT hW _ _ _ hB hp))⟩

open Group Prog in
theorem qThresholdExtends : QThresholdExtends := by
  refine ⟨fun m p => ⟨probQROM_ofProg p, fun H => ?_⟩, fun G A => ⟨fun strong => ?_, fun pk => ?_, ?_, fun q h pk => ?_⟩⟩
  · rw [qProbWith_eq, run_ofProg, ext_qnorm_init, Rat.mul_one, ev_ex, Thr.probWith_eq, b2r_ind]
  · simp only [quantumGame, quantumPlay, game, Group.play, QProg.simulate_ofProg, bind_eq, pure_eq, bind_assoc', pure_bind', ext_ofProg_bind]
  · simp only [quantumReduction, reduction, simulated, QProg.simulate_ofProg, bind_eq, pure_eq, ← QProg.ofProg_pure, ext_ofProg_bind]
  · simp only [quantumCollision, quantumPlay, Ctx.collisionGame, collisionFinder, Group.play, QProg.simulate_ofProg, bind_eq, pure_eq,
      bind_assoc', pure_bind', ext_ofProg_bind]
  · obtain ⟨a, b, c, d, e, f⟩ := h pk
    exact ⟨fun t => ext_atMost _ (a t), ext_atMost _ b, ext_atMost _ c, ext_atMost _ d, ext_atMost _ e, ext_atMost _ f⟩

end Faest
