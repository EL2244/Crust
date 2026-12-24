import Potluck.Spec.QuantumStatic
import Potluck.Quantum.Lift
import Potluck.Static.Main
/-! The static threshold theorem for quantum forgers. -/
namespace Faest.Static.QLift
open Prog hiding pure bind val
open Thr (ex val ex_bind ex_pure)
open Thr.Asm (Coll Forges Picks Hashed ex_digest)
open Thr.Count (is20 lowC deal0 keyGen0 sim1)
open Quantum.Lift (Acts qProbWith_eq ev_ex b2r_ind forges_ne count_sim count_union count_mono)
open Cnt
variable {G : Group} (E : Setup G) {A : QuantumForger G} {q : Budget}

section fixed
variable (H : Fn G.C.P.M) {B : Forger G} (hB : ∀ pk l, Acts H (·.2 = []) (qinit A.d) (A.run pk l) (B pk l))
include hB

theorem play_eq (F : PK G.C.P × (Bits × List Bits) × G.State → Rat) (hF : ∀ r, r.2.1.2 = [] → F r = 0) :
    ((quantumPlay E A).against idealPrf ([], [])).runK H (qinit A.d) (fun r χ => F r.1 * qnorm χ) =
      qnorm (qinit A.d) * Glue.real E H B fun pk o s => F (pk, o, s) := by
  have a : Acts H (·.2.1.2 = []) (qinit A.d) (quantumPlay E A) (play E B) :=
    Acts.after G.C.keyGen fun kp => Acts.after (hashing (G.C.label kp.2)) fun lbl => Acts.after (G.deal ⟨kp.1⟩) fun sh =>
      ((hB kp.2 (E.leak sh)).simulate (oracles E kp.1 kp.2 lbl sh) {}).map (fun r => (kp.2, r.1, Glue.view E r.2)) fun _ h => h
  rw [← Glue.ex_play, a _ idealPrf ([], []) (fun r => F r.1) fun r => hF r.1, ev_ex]
  simp only [withRandom, bind_eq, pure_eq, ex_bind, ex_pure]

theorem game_eq (strong) : qProbWith H (qWithRandom (quantumExperiment E strong A)) =
    qnorm (qinit A.d) * Glue.real E H B fun pk o s => ind (G.singleUse s = true ∧ Forges H strong pk o s) := by
  refine Eq.trans ?_ (play_eq E H hB (fun r => ind (G.singleUse r.2.2 = true ∧ Forges H strong r.1 r.2.1 r.2.2))
    fun r e => ind_false fun h => forges_ne H h.2 e)
  have hm (pk msg l f) := Thr.Asm.ex_mapList H (Thr.Asm.noCoin_verify G.C pk msg) l f
  simp only [qProbWith_eq, qWithRandom, quantumExperiment, QProg.run, QProg.against, QProg.simulate_bind, QProg.simulate_ofProg,
    runK_bind, runK_ofProg, QProg.runK_pure, ev_ex, b2r_eq, bind_eq, pure_eq, simulate_bind, simulate_pure, Glue.sim_hashing,
    ex_bind, ex_pure, hm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_map, id, Forges, and_assoc]

theorem reduction_eq (strong) : qProbWith H (G.C.qPreGame strong (quantumReduction E A)) =
    qnorm (qinit A.d) * probWith H (G.C.preGame strong (reduction E B)) := by
  have red (pk) : Acts H (·.2 = []) (qinit A.d) ((quantumReduction E A).run pk) (reduction E B pk) :=
    Acts.after (G.deal 0) fun sh =>
      ((((hB pk (E.leak sh)).simulate (outer E pk sh) {}).simulate (inner E pk) {}).simulate G.recordIssued []).map
        (fun r => (r.1.1.1.1, Thr.Asm.pick G r.1.1.1 r.2)) fun r h => by simp only [Thr.Asm.pick, show r.1.1.1.2 = [] from h]; rfl
  rw [qProbWith_eq, Thr.probWith_eq, ← ev_ex, ← b2r_ind]
  simp only [Ctx.qPreGame, Ctx.preGame, run_bind, runK_ofProg, run_ofProg, bind_eq, pure_eq, ev_bind, ev_pure]
  rw [← ev_mul_left]
  refine congrArg _ (funext fun kp => red kp.2 _ _ _ _ fun r h => ?_)
  have : Signature.parse G.C.P [] = none := ite_eq_right (by simp [Params.sigLen])
  simp only [show r.1.2 = [] from h, Ctx.verifyBits', this]; rfl

theorem coll_le : qnorm (qinit A.d) * Glue.real E H B (fun pk o s => ind (o.2 ≠ [] ∧ Hashed H pk s.votes ∧ Coll H pk o.1 s)) ≤
    qProbWith H (quantumCollision E A) := by
  rw [← play_eq E H hB (fun r => ind (r.2.1.2 ≠ [] ∧ Hashed H r.1 r.2.2.votes ∧ Coll H r.1 r.2.1.1 r.2.2))
    fun r e => ind_false fun h => h.1 e]
  simp only [qProbWith_eq, quantumCollision, qWithRandom, run_bind, runK_bind, QProg.runK_pure, run_ofProg]
  refine runK_mono _ _ (fun r χ => Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)) _
  have hd (pk m) : G.C.hash .H20 (G.C.z0 pk m) (2 * G.C.P.lam) = G.C.digest pk m := rfl
  simp only [ev_ex, Ctx.collisionGame, bind_eq, pure_eq, ex_bind, ex_pure, hd, ex_digest, b2r_eq]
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
end fixed

theorem fixed_le (h : KeyHop E ∧ OuterHop E ∧ InnerHop E) (hA : QuantumBounded A q) (strong) (H : Fn G.C.P.M) :
    qProbWith H (qWithRandom (quantumExperiment E strong A)) ≤ qProbWith H (G.C.qPreGame strong (quantumReduction E A))
      + qProbWith H (quantumCollision E A) + ((3 * q.check + q.round2 : Nat) : Rat) / 2 ^ G.C.P.lam := by
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun pk => Classical.axiomOfChoice fun l =>
    Quantum.Lift.dequantise H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run pk l) (qinit A.d)
  have acts := fun pk l => (hB pk l).1
  have lim : Bounded B q := fun pk l => by
    obtain ⟨a, b, c, d, e, f⟩ := hA pk l
    have k := (hB pk l).2
    exact ⟨fun t => k _ _ _ (a t), k _ _ _ b, k _ _ _ c, k _ _ _ d, k _ _ _ e, k _ _ _ f⟩
  rw [game_eq E H acts, reduction_eq E H acts, Glue.reduction_eq]
  refine Quantum.Lift.scale (qnorm_nonneg _) (qnorm_init_le _) (Quantum.Lift.over_pow_nonneg _ _) ?_
    (Glue.hops E H h.1 h.2.1 h.2.2 lim (Picks H strong)) (coll_le E H acts)
  simp only [Glue.real, ex, ← expect_add]
  refine expect_mono _ fun kp => expect_mono _ fun sh => expect_mono_on (Glue.all_random H
    (Votes.inv_run E (D := fun msg mu => mu = val H (G.C.digest kp.2 msg)) (pk := kp.2) (Glue.fixHash H)
      (fun msg => show val H (G.C.digest kp.2 msg) = _ from rfl) _)) fun r hr =>
    Rat.le_trans (ind_mono fun w => Classical.or_iff_not_imp_right.2 fun hn => ?_) (ind_or_le _ _)
  exact Thr.Asm.winsMid H w.1 (fun c => hn ⟨forges_ne H w.2, fun v hv => (hr.valid v hv).2, c⟩)
    fun L => Thr.Asm.picks H strong _ _ _ L w.2

/-! ## Counting -/

theorem when {S : Sig} {m d n} {α : Type} {p : S.Q → Bool} {a : QProg S m d α} (c : Prop) [Decidable c]
    (h : a.AtMost p (fun _ => false) n) : a.AtMost (fun q => c && p q) (fun _ => false) (if c then n else 0) := by
  by_cases e : c <;> simp [e, h, QProg.atMost_false]

theorem either {S : Sig} {m d n n' c'} {α : Type} {p p' : S.Q → Bool} {a : QProg S m d α} (h : a.AtMost p c' n)
    (h' : a.AtMost p' (fun _ => false) n') : a.AtMost (fun q => p q || p' q) c' (n + n') := count_union h h' (by simp)

theorem hash_calls (hA : QuantumBounded A q) (t pk l) :
    (A.run pk l).AtMost (topC (· = t) false (t = .Hlbl ∨ t = .H4) false) (·.tag = t) (qReduction q t) := by
  obtain ⟨hq, -, -, hp, h1, h2⟩ := hA pk l
  refine count_mono (either (either (hq t) (when (t = .H20) (either h1 h2))) (when (t = .Hlbl ∨ t = .H4) hp)) fun x => ?_
  cases x <;> simp [topC, Call.isRO, Call.isRound1, Call.isRound2, Call.isPresign, eq_comm (a := Tag.H20)]

theorem reduction_calls {r sg pr pr' c' n pk} (h : ∀ l, (A.run pk l).AtMost (topC r sg pr' false) c' n)
    (hx : one pr + (one (r .Hlbl) + one (r .H4)) ≤ one pr') : ((quantumReduction E A).run pk).AtMost (lowC r sg pr) c' n :=
  QProg.AtMost.bind0 (QProg.atMost_ofProg (deal0 G 0)) fun sh =>
    (count_sim (g := G.recordIssued) (fun h => sim1 (fun q _ => (atMost_ask q).map _) h)
      (count_sim (fun h => inner_count E h hx pk) (count_sim (fun h => outer_count E h (Bool.and_false _) pk sh) (h _) {}) {}) []).map
        fun r => (r.1.1.1.1, Thr.Asm.pick G r.1.1.1 r.2)

theorem bounded (hA : QuantumBounded A q) {Q} (hQ : ∀ t, qReduction q t ≤ Q) :
    G.C.QPreBounded (quantumReduction E A) Q q.sign q.presign := fun pk => by
  refine ⟨fun t => (count_mono (reduction_calls E (pr := false) (hash_calls hA t pk) (by cases t <;> decide)) fun x => ?_).mono (hQ t),
    count_mono (reduction_calls E (r := fun _ => false) (sg := true) (pr := false) (pr' := false)
      (fun l => count_mono (hA pk l).2.1 fun x => ?_) (by decide)) fun x => ?_,
    count_mono (reduction_calls E (r := fun _ => false) (sg := false) (pr := true) (pr' := true)
      (fun l => count_mono (hA pk l).2.2.2.1 fun x => ?_) (by decide)) fun x => ?_⟩ <;>
  cases x <;> exact id

theorem play_calls {d c m c' n₁ n₂ w} {p₁ p₂ : Call G → Bool} (h₁ : ∀ pk l, (A.run pk l).AtMost p₁ c' n₁)
    (h₂ : ∀ pk l, (A.run pk l).AtMost p₂ (fun _ => false) n₂)
    (hc : ∀ q, cost d c m q ≤ (if p₁ q then 1 else 0) + if p₂ q then w else 0) :
    (quantumPlay E A).AtMost (S := PrfSig G) (prfC d c m) c' (n₁ + w * n₂) :=
  QProg.AtMost.bind0 (QProg.atMost_ofProg (keyGen0 G)) fun kp =>
  QProg.AtMost.bind0 (QProg.atMost_ofProg (hashing0 (Thr.Count.hash0 G.C (t := .Hlbl) (by decide)))) fun lbl =>
  QProg.AtMost.bind0 (QProg.atMost_ofProg (deal0 G _)) fun sh =>
    (QProg.atMost_simulate (S := Api G) (fun q s => (oracles_le E kp.1 kp.2 lbl sh q s).mono (hc q)) (h₁ _ _) (h₂ _ _) _).map
      fun r => (kp.2, r.1, Glue.view E r.2)

theorem experiment_calls {c m n} {p : Call G → Bool} (h : ∀ pk l, (A.run pk l).AtMost p (fun _ => false) n)
    (hc : ∀ q, cost false c m q ≤ if p q then G.n else 0) (strong) :
    (quantumExperiment E strong A).AtMost (S := PrfSig G) (prfC false c m) (fun _ => false) (G.n * n) :=
  QProg.AtMost.bind (n' := 0) ((play_calls E (w := G.n) (fun _ _ => QProg.atMost_false _ 0) h fun q => by simpa using hc q).mono
      (Nat.le_of_eq (Nat.zero_add _)))
    fun _ => QProg.atMost_ofProg (Thr.Count.bind0 (hashing_off _) fun _ => trivial)

theorem collision_calls (hA : QuantumBounded A q) : (quantumCollision E A).AtMost is20 is20 (qReduction q .H20 + q.sign + 3) := by
  have hp := play_calls E (d := true) (c := false) (m := false) (w := 1) (hash_calls hA .H20) (fun pk l => (hA pk l).2.1)
    fun q => by cases q <;> simp [cost, one, topC, Call.isSign]
  rw [Nat.one_mul] at hp
  refine QProg.AtMost.bind ((count_sim (g := idealPrf) (fun h => sim1 (fun q s => ?_) h) hp _).map _) fun _ =>
    QProg.atMost_ofProg ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩
  cases q <;> simp only [idealPrf, bind_eq, pure_eq]
  · exact Thr.Count.query1 fun _ => trivial
  · exact Thr.Count.bind0 (Thr.Count.lazily0 (Thr.Count.coins0 G) _ _) fun _ => trivial
  · exact Thr.Count.bind0 (Thr.Count.lazily0 (Thr.Count.vec0 Thr.Count.random0 _) _ _) fun _ => trivial

theorem collision_le (hA : QuantumBounded A q) :
    probQROM (quantumCollision E A) ≤ 9 * ((qReduction q .H20 + q.sign + 4 : Nat) : Rat) ^ 3 / 2 ^ (2 * G.C.P.lam) := by
  refine Quantum.Lift.collision_bound G.C (n := qReduction q .H20 + q.sign + 2) (collision_calls E hA) fun H =>
    Quantum.Lift.allLog_skip (fun _ _ => ?_) _ _
  intro h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self, rfl, rfl,
    fun e => h.1 (congrArg Query.inp e), h.2⟩

theorem allHops (s : ParamSet) (T b) {n t f r} (hn : n < 2 ^ s.params.lam) (E : Setup ⟨faest s T b, n, t, f, r⟩)
    (hc : E.corrupt.length < t) (hs : ∀ sid, (E.code sid).Safe) : KeyHop E ∧ OuterHop E ∧ InnerHop E :=
  have hF : ∀ s : ParamSet, GF.IsField s.params.lam := fun s => by
    cases s <;> first | exact isField128 | exact isField192 | exact isField256
  haveI : GF.IsField (Group.mk (faest s T b) n t f r).C.P.lam := hF s
  ⟨keyHop E hc hn, outerHop E hc hn hs, innerHop E s.paramsOK⟩

theorem prf_hop {x a i c e : Rat} (h : a ≤ i + c + e) : x ≤ i + c + (x - a) + e := by grind
theorem prf_hop' {x a i c c' e : Rat} (h : a ≤ i + c + e) (k : c ≤ c') : x ≤ i + (x - a + (c' + e)) := by grind

end QLift
open QLift Prog
open Quantum.Lift (count_mono always_after always_bind always_sim)

theorem qToPre : QToPre := fun s T b _ _ _ _ hn E hc hs _ _ hA H _ strong =>
  prf_hop (fixed_le E (allHops s T b hn E hc hs) hA strong H)

theorem qToPreROM : QToPreROM := fun s T b _ _ _ _ hn E hc hs _ _ hA _ strong =>
  prf_hop' (Quantum.Lift.transfer (fixed_le E (allHops s T b hn E hc hs) hA strong)) (collision_le E hA)

theorem qCosts : QCosts := fun _ _ _ _ _ _ _ _ E _ _ _ _ hA =>
  ⟨fun _ hQ => bounded E hA hQ, collision_calls E hA, fun strong =>
    ⟨count_mono (experiment_calls E (c := true) (m := false) (fun pk l => (hA pk l).2.2.2.1)
      (fun q => by cases q <;> simp [Cnt.cost, Cnt.one, Call.isPresign]) strong) fun q => by cases q <;> exact id,
     count_mono (experiment_calls E (c := false) (m := true) (fun pk l => (hA pk l).2.2.2.2.1)
      (fun q => by cases q <;> simp [Cnt.cost, Cnt.one, Call.isRound1]) strong) fun q => by cases q <;> exact id⟩⟩

theorem qRulesGiveSingleUse : QRulesGiveSingleUse := fun G E A hc => by
  refine always_after fun kp => always_after fun lbl => always_after fun sh => always_bind (always_sim _ fun P => ?_)
  have := Votes.inv_run E (D := fun _ _ => True) (k := kp.1) (pk := kp.2) (lbl := lbl) (share := sh) ask
    (fun _ => all_of_forall (fun _ => trivial) _) P
  rw [lift_id] at this
  exact this.mono fun r h => Votes.singleUse (s := Glue.view E r.2) hc h fun _ _ _ _ => id

theorem qSameOnClassical : QSameOnClassical := fun G E A => by
  have e : quantumPlay E ⟨1, fun pk l => .ofProg (A pk l)⟩ = .ofProg (play E A) := by
    simp only [quantumPlay, play, QProg.simulate_ofProg, bind_eq, pure_eq, ← QProg.ofProg_pure, ext_ofProg_bind]
  refine ⟨fun F strong => ?_, fun pk => ?_, ?_, fun q h pk l => ?_⟩
  · simp only [quantumGame, quantumExperiment, qWithPrf, e, game, experiment, withPrf, QProg.simulate_ofProg, bind_eq, pure_eq,
      ← QProg.ofProg_pure, ext_ofProg_bind]
  · simp only [quantumReduction, reduction, QProg.simulate_ofProg, bind_eq, pure_eq, ← QProg.ofProg_pure, ext_ofProg_bind]
  · simp only [quantumCollision, qWithRandom, e, Ctx.collisionGame, collisionFinder, withRandom, QProg.simulate_ofProg, bind_eq,
      pure_eq, bind_assoc', pure_bind', ← QProg.ofProg_pure, ext_ofProg_bind]
  · obtain ⟨a, b, c, d, e, f⟩ := h pk l
    exact ⟨fun t => ext_atMost _ (a t), ext_atMost _ b, ext_atMost _ c, ext_atMost _ d, ext_atMost _ e, ext_atMost _ f⟩

end Faest.Static
