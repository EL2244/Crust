import Potluck.Spec.Counters
import Potluck.NoCounter
import Potluck.Quantum.Lift
import Potluck.Checks.Basic
import Faest.QProof.NoCounter
/-! The theorems of `Potluck/Spec/Counters.lean`. -/
namespace Faest
open Prog hiding pure bind
open Ctx
open Quantum.Lift (qProbWith_eq)
variable {C : Ctx} {S S' : Sig} {m d : Nat} {α β σ τ : Type}

theorem probWith_ev (H : Fn m) (p : Prog (RO m) Bool) : probWith H p = ev H p b2r := by
  rw [ev_eq_expect]; rfl

theorem hasCounters_of_live {H : Fn C.P.M} (h : ∀ P : Bits, P.length = 10 * C.P.lam + 64 → C.Live H P) : C.HasCounters H :=
  live_v3 h
theorem hasCounters'_of_live {H : Fn C.P.M} (h : ∀ P : Bits, P.length = 12 * C.P.lam + 64 → C.Live H P) : C.HasCounters' H :=
  fun ch2 a mu => h (toBits ch2 ++ bitsK a.toList ++ toBits mu) (by simp; omega)

theorem prob_full (H : Fn C.P.M) (P) : probWith H ((C.full P).bind fun o => .pure o.isNone) = 0 ↔ C.Live H P := by
  rw [probWith_ev, ev_bind, ev_noCoin (noCoin_full P), ← Classical.not_not (a := C.Live H P), ← val_full]
  cases val H (C.full P) <;> simp [b2r, ev]

theorem searchIsExact : SearchIsExact := fun C H ch2 a =>
  ⟨by rw [grind_eq, full_eq]; exact prob_full H _, fun mu => by rw [challenge, grind'_eq, full_eq]; exact prob_full H _⟩

theorem rare' {p : QProg C.O C.P.M d Bool} (h : ∀ H, C.HasCounters' H → qProbWith H p = 0) :
    probQROM p ≤ 2 ^ (12 * C.P.lam + 64) * C.epsNone :=
  rare _ fun H k => qProbWith_eq H p ▸ h H (hasCounters'_of_live k)

theorem fewHashesLackCounters : FewHashesLackCounters := fun s T b _ p =>
  ⟨fun h => Rat.le_trans (rare _ fun H k => qProbWith_eq H p ▸ h H (hasCounters_of_live k)) (stems_epsNone_le s T b),
   fun h => Rat.le_trans (rare' h) (preSomeSignFails s T b).1⟩

theorem mixed_rare {random : Tag → Bool} (hr : random .H23) (H₀ : Fn C.P.M) {p : Prog C.O Bool} (n : Nat)
    (h : ∀ H, (∀ q, random q.tag = false → H q = H₀ q) → (∀ P : Bits, P.length = n → C.Live H P) → probWith H p = 0) :
    probROM (p.lift (S := C.O) fun q => if random q.tag then ask (S := C.O) q else .pure (H₀ q)) ≤ 2 ^ n * C.epsNone := by
  rw [← (qThresholdExtends.1 _ _).1]
  refine rare n fun H k => ?_
  rw [← qProbWith_eq, (qThresholdExtends.1 _ _).2, ← h (fun q => if random q.tag then H q else H₀ q) (fun q e => by simp [e])
    fun P e => by simpa only [Live, hr, ite_true] using k P e]
  simp only [probWith, lift_lift]
  congr 2; funext q; split <;> rfl

theorem fewMixedHashesLackCounters : FewMixedHashesLackCounters := fun s T b _ hr H₀ _ =>
  ⟨fun h => Rat.le_trans (mixed_rare hr H₀ _ fun H a k => h H a (hasCounters_of_live k)) (stems_epsNone_le s T b),
   fun h => Rat.le_trans (mixed_rare hr H₀ _ fun H a k => h H a (hasCounters'_of_live k)) (preSomeSignFails s T b).1⟩

theorem rare_of_never {s T b} {p : QProg (faest s T b).O (faest s T b).P.M d Bool}
    (h : ∀ H, (faest s T b).HasCounters' H → p.AllH H (· = false)) : (faest s T b).Rare p :=
  have k H hH : qProbWith H p = 0 := (qProbWith_eq H p).trans (run_zero (h H hH) _)
  ⟨k, (fewHashesLackCounters s T b _ p).2 k⟩

theorem hashesOfBothKinds : HashesOfBothKinds := fun s T b => by
  have few := fewHashesLackCounters s T b 1 (.ofProg (.pure true))
  rw [(qThresholdExtends.1 _ _).1, show probROM (.pure true) = 1 from rfl] at few
  refine ⟨Classical.byContradiction fun k => absurd (few.1 fun H h => (k ⟨H, h⟩).elim) (by decide +kernel),
    Classical.byContradiction fun k => absurd (few.2 fun H h => (k ⟨H, h⟩).elim) (by decide +kernel), fun _ => .allOnes _, ?_⟩
  have no : (faest s T b).grindOk ((BitVec.allOnes (faest s T b).P.M).setWidth _) = false := by
    show (((BitVec.allOnes s.params.M).setWidth s.params.lam).extractLsb' s.params.nD s.params.w == 0) = false
    clear few T; cases s <;> decide +kernel
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, h⟩ := h 0 default; simp [Admits, admissible, no] at h
  · obtain ⟨_, h⟩ := h 0 default 0; simp [Admits, admissible, no] at h

theorem noSignFails : NoSignFails := fun _ H h rho k pk A => by
  simp only [qProbWith_eq]; exact qFails_zero h rho k pk _

/-! ## FAEST′ -/

section
variable {H : Fn C.P.M} (h : C.HasCounters' H)
include h

theorem challenge_found (ch2 a mu) : AllH H (·.isNone = false) (C.challenge ch2 a mu) := by
  rw [challenge, grind'_eq, full_eq]; exact Live.found (h ch2 a mu)

theorem finish_found (p mu) : AllH H (·.isNone = false) (C.finish p mu) :=
  allH_bind.2 ((challenge_found h ..).mono fun o e => by cases o <;> first | rfl | cases e)

theorem sign'_found (k pk msg rho) : AllH H (·.isNone = false) (C.sign' k pk msg rho) := by
  simp only [sign', bind_eq]
  exact allH_after fun _ => allH_after fun _ => allH_after fun _ => allH_after fun _ => finish_found h ..

theorem pre_found (k pk q s) : AllH H (fun r => C.preFailed q r.1 = false) (C.preOracles k pk q s) := by
  cases q with
  | ro | pre => exact allH_after fun _ => rfl
  | sign msg rho => exact allH_bind.2 (sign'_found h ..)
  | fin j msg =>
    simp only [preOracles]
    split
    · exact allH_after fun _ => allH_bind.2 (finish_found h ..)
    · rfl
end

theorem qPreSomeSignFails : QPreSomeSignFails := fun _ _ _ k pk _ =>
  rare_of_never fun _ h => failsAt_never (pre_found h k pk) _ _

theorem qPreFailuresAreSeen : QPreFailuresAreSeen := fun C k pk =>
  ⟨fun A => by rw [prob_failsAt_ofProg, preFailuresAreSeen C k pk A]; rfl,
   fun A => recorded_le (bad := fun s : PreState C => s.signed.any (·.2.isNone)) (fun q s => by
    cases q with
    | fin j msg =>
      simp only [preOracles]
      split
      · exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => id) _)) _)
      · exact id
    | _ => exact all_bind.2 (all_of_forall (fun _ => id) _)) _ rfl⟩

/-! ## Direct signing -/

theorem Prog.allH_simulate {H : Fn m} {h : Handler S (RO m) σ} {I : σ → Prop}
    (hI : ∀ q s, I s → AllH H (fun r => I r.2) (h q s)) (p : Prog S α) {s} (hs : I s) : AllH H (fun r => I r.2) (p.simulate h s) := by
  induction p generalizing s with
  | pure a => exact hs
  | unif n k ih => exact fun i => ih i hs
  | query q k ih => exact allH_bind.2 ((hI q s hs).mono fun r => ih r.1)

theorem Prog.AllH.and {H : Fn m} {P Q : α → Prop} {p : Prog (RO m) α} (h : AllH H P p) (k : AllH H Q p) :
    AllH H (fun a => P a ∧ Q a) p := by
  induction p with
  | pure a => exact ⟨h, k⟩
  | unif n g ih => exact fun i => ih i (h i) (k i)
  | query q g ih => exact ih _ h k

namespace Unmodified
theorem signWith_found {H : Fn C.P.M} (h : C.HasCounters H) (k pk mu t) : AllH H (·.2.isNone = false) (signWith C k pk mu t) := by
  have key (ch2 a) := grind_found (h ch2 a)
  unfold signWith
  generalize 2 ^ 32 = fuel at key
  simp only [bind_eq, pure_eq]
  iterate 6 refine allH_after fun _ => ?_
  exact allH_bind.2 ((key _ _).mono fun o e => by cases o <;> first | rfl | cases e)

theorem call_found {G : Group} {H : Fn G.C.P.M} (h : G.C.HasCounters H) (corrupt k pk share) (q : Call G) (s) :
    AllH H (fun r : (Api G).R q × State => failed q r.1 = false) (oracles corrupt k pk share q s) := by
  cases q with
  | ro => exact allH_after fun _ => rfl
  | sign msg =>
    simp only [oracles, signBits, bind_eq, pure_eq, bind_assoc', pure_bind']
    exact allH_after fun _ => allH_bind.2 ((sign_found h ..).mono fun σ e => by cases σ <;> first | rfl | cases e)
  | run Q msgs x =>
    simp only [oracles, bind_eq, pure_eq]
    refine allH_after fun mu => ?_
    split
    · rfl
    simp only [box, bind_eq, pure_eq, bind_assoc', ite_bind, pure_bind']
    refine allH_after fun _ => ?_
    split
    · exact allH_after fun _ => rfl
    · exact allH_after fun _ => allH_bind.2 (signWith_found h ..)

theorem call_records {G : Group} (corrupt k pk share) (q : Call G) (s) :
    All (fun r : (Api G).R q × State => r.2.stuck = true → (failed q r.1 || s.stuck) = true) (oracles corrupt k pk share q s) := by
  cases q with
  | ro | sign => exact all_bind.2 (all_of_forall (fun _ e => by simp [show s.stuck = true from e]) _)
  | run Q msgs x =>
    simp only [oracles, bind_eq, pure_eq]
    refine all_bind.2 (all_of_forall (fun mu => ?_) _)
    split
    · exact fun e => by simp [show s.stuck = true from e]
    · exact all_bind.2 (all_of_forall (fun o e => Bool.or_comm .. ▸ e) _)

theorem directFails : DirectFails := fun s T b _ _ _ _ corrupt k pk share _ A =>
  have never H h := (qProbWith_eq H _).trans (run_zero (failsAt_never (call_found h corrupt k pk share) A {}) _)
  ⟨never, (fewHashesLackCounters s T b _ _).1 never⟩

theorem directFailuresAreSeen : DirectFailuresAreSeen := fun G corrupt k pk share =>
  ⟨fun _ A => recorded_le (bad := State.stuck) (call_records corrupt k pk share) A rfl, fun msg => by
    refine (prob_failsAt_ofProg (S := Api G) failed _ (.query (.sign msg) fun _ => .pure ()) _).trans ?_
    simp only [Prog.noticing, oracles, failed, signBits, pickRho, simulate_query, simulate_pure, bind_eq, pure_eq, bind_assoc', pure_bind',
      Bool.or_false, Option.isNone_map, Bool.false_eq_true, ite_false, probROM_eq, wp_bind, wp_bits, wp_pure,
      Option.isNone_iff_eq_none, sign_none, avg_const, epsNone_eq]⟩

theorem directNotStuck : DirectNotStuck := fun G corrupt A H h => by
  rw [probWith_ev, ev_congr_H (P := (· = false)) (g := fun _ => 0) ?_ fun _ e => by simp [e, b2r], ev_const]
  simp only [getsStuck, play, bind_eq, pure_eq, bind_assoc', pure_bind']
  refine allH_after fun kp => allH_after fun share => allH_bind.2
    (allH_simulate (I := fun s : State => s.stuck = false) (fun q s hs => ?_) _ rfl)
  refine ((call_found h corrupt _ _ share q s).and ((call_records corrupt _ _ share q s).allH H)).mono fun r ⟨a, b⟩ => ?_
  simpa [a, hs] using b
end Unmodified

/-! ## Round 2 -/

theorem Group.call_found {G : Group} {H : Fn G.C.P.M} (h : G.C.HasCounters' H) (k pk share keys q s) :
    AllH H (fun r => G.failed q r.1 = false) (G.oracles k pk share keys q s) := by
  cases q with
  | sign msg rho => exact allH_bind.2 (sign'_found h ..)
  | round2 sid i msg a mac =>
    simp only [Group.oracles]
    split
    · rfl
    split
    · rfl
    refine allH_after fun mu => allH_bind.2 ?_
    unfold Group.round2
    split
    · rfl
    · exact allH_bind.2 ((challenge_found h ..).mono fun o e => by rcases o with _ | ⟨_, _⟩ <;> first | rfl | cases e)
  | _ => exact (all_of_forall (fun _ => rfl) _).allH H

theorem round2Fails : Round2Fails := fun _ _ _ _ _ _ _ k pk share keys _ =>
  rare_of_never fun _ h => failsAt_never (Group.call_found h k pk share keys) _ _

/-- Two layers of oracles are one. -/
theorem failsAt_against (failed : (q : S.Q) → S.R q → Bool) (h : Handler S S' σ) (g : Handler S' (RO m) τ) (A : QProg S m d α) (s t) :
    ((A.failsAt failed h s).against g t).bind (.pure ·.1) = A.failsAt failed (comp h g) (s, t) := by
  unfold QProg.failsAt QProg.against
  generalize A.untilFailure failed = B
  simp only [QProg.simulate_bind, QProg.simulate, QProg.bind_assoc, QProg.bind]
  induction B generalizing s t <;>
    simp [QProg.simulate, QProg.bind, QProg.bind_assoc, QProg.simulate_bind, QProg.simulate_ofProg, QProg.ofProg_bind, comp, *]

namespace Static
variable {G : Group} {g : Handler (PrfSig G) G.C.O τ}

theorem call_found (hg : ∀ {β} (p : Prog G.C.O β) t, (hashing p).simulate g t = p.bind fun a => .pure (a, t))
    {H : Fn G.C.P.M} (h : G.C.HasCounters' H) (E : Setup G) (k pk lbl share) (q : Call G) (s) :
    AllH H (fun r : (Api G).R q × _ => failed q r.1 = false) (comp (S := Api G) (oracles E k pk lbl share) g q s) := by
  rw [comp, allH_bind]
  cases q with
  | sign msg rho =>
    simp only [oracles, bind_eq, pure_eq, simulate_bind, hg, bind_assoc', pure_bind', simulate_pure]
    exact allH_bind.2 (sign'_found h ..)
  | round2 sid i msg a mac =>
    simp only [oracles]
    split
    · rfl
    split
    · rfl
    simp only [bind_eq, pure_eq, simulate_bind, hg, bind_assoc', pure_bind']
    refine allH_after fun mu => ?_
    split
    · rfl
    · simp only [simulate_bind, hg, bind_assoc', pure_bind', simulate_pure]
      exact allH_bind.2 ((challenge_found h ..).mono fun o e => by cases o <;> first | rfl | cases e)
  | _ => exact (all_of_forall (fun _ => rfl) _).allH H

theorem hashing_prf (F : Prf G) (p : Prog G.C.O α) (t) : (hashing p).simulate (realPrf F) t = p.bind fun a => .pure (a, t) :=
  Checks.simulate_lift_fwd (fun _ => rfl) p

theorem hashing_ideal (p : Prog G.C.O α) (t) : (hashing p).simulate idealPrf t = p.bind fun a => .pure (a, t) :=
  Checks.simulate_lift_fwd (fun _ => rfl) p

theorem event_never (hg : ∀ {β} (p : Prog G.C.O β) t, (hashing p).simulate g t = p.bind fun a => .pure (a, t))
    {H : Fn G.C.P.M} (h : G.C.HasCounters' H) (E : Setup G) (k pk share) (A : QProg (Api G) G.C.P.M d α) (t) :
    ((((QProg.ofProg (hashing (G.C.label pk))).bind fun lbl => A.failsAt failed (oracles E k pk lbl share) {}).against g t).bind
      (.pure ·.1)).AllH H (· = false) := by
  rw [QProg.against, QProg.simulate_bind, QProg.bind_assoc, QProg.allH_bind]
  refine QProg.allH_of_forall (fun r => ?_) _
  rw [failsAt_against]
  exact failsAt_never (call_found hg h E k pk r.1 share) _ _

theorem round2Fails : Round2Fails := fun _ _ _ _ _ _ _ E k pk share _ =>
  ⟨fun F => rare_of_never fun _ h => event_never (fun p => hashing_prf F p) h E k pk share _ _,
   rare_of_never fun _ h => event_never hashing_ideal h E k pk share _ _⟩
end Static

/-! ## One call -/

theorem prob_sign' (k pk msg rho) : probROM ((C.sign' k pk msg rho).bind fun σ => .pure σ.isNone) = C.epsNone := by
  rw [probROM_eq, wp_bind, epsNone_eq, ← Checks.sign_fails k pk msg rho]
  simp only [wp_pure, Option.isNone_iff_eq_none]

theorem prob_challenge (pk msg ch2 a) :
    probROM ((C.digest pk msg).bind fun mu => (C.challenge ch2 a mu).bind fun o => .pure o.isNone) = C.epsNone := by
  rw [probROM_eq, epsNone_eq, miss_eq]
  refine Checks.skip (atMost_hash ..) (fun _ _ => rfl) fun mu c hc => ?_
  rw [wp_bind, challenge, grind'_eq, full_eq, ← risk_fresh (c := c) (P := toBits ch2 ++ bitsK a.toList ++ toBits mu) fun _ => hc _ rfl, risk]
  simp only [wp_pure, Option.isNone_iff_eq_none]

theorem probROM_congr {p p' : Prog (RO m) Bool} (h : ∀ H, ev H p b2r = ev H p' b2r) : probROM p = probROM p' := by
  obtain ⟨L, _, _, a, b⟩ := exists_list (.ofProg p : QProg (RO m) m 1 Bool) (.ofProg p' : QProg (RO m) m 1 Bool) 0
  rw [probROM_eq_Es (within_ofProg.1 a), probROM_eq_Es (within_ofProg.1 b)]
  exact Es_congr h

theorem oneRound2Fails : OneRound2Fails := fun G k pk share keys s msg => by
  refine ⟨fun rho => ?_, fun sid pre coins i a h1 h2 h3 => ?_⟩ <;> dsimp only
  · rw [prob_failsAt_ofProg, ← prob_sign' k pk msg rho]
    simp [Prog.noticing, Group.oracles, Group.failed]
  · rw [prob_failsAt_ofProg, ← prob_challenge pk msg pre.pub.ch2 a]
    refine probROM_congr fun H => ?_
    simp [Prog.noticing, Group.oracles, Group.failed, digest, Ctx.hash, ask, Prog.lift, h1, h2, h3, ev_query, ev_bind, Group.round2]
    congr 1; funext o; rcases o with _ | ⟨_, _⟩ <;> rfl

theorem Static.oneRound2Fails : Static.OneRound2Fails := fun G E F k pk lbl share s msg => by
  refine ⟨fun rho => ?_, fun sid pre coins i a h1 h2 h3 => ?_⟩ <;> dsimp only
  · rw [Static.qWithPrf, failsAt_against, prob_failsAt_ofProg, ← prob_sign' k pk msg rho]
    simp [Prog.noticing, Static.oracles, Static.failed, comp, Static.hashing_prf]
  · rw [Static.qWithPrf, failsAt_against, prob_failsAt_ofProg, ← prob_challenge pk msg pre.pub.ch2 a]
    refine probROM_congr fun H => ?_
    simp [Prog.noticing, Static.oracles, Static.failed, comp, Static.hashing_prf, Static.realPrf, digest, Ctx.hash, ask, Prog.lift, h1, h2, h3, ev_query, ev_bind]
    congr 1; funext o; cases o <;> rfl

end Faest
