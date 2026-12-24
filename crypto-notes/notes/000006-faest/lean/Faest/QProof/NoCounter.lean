import Faest.Spec.QNoCounter
import Faest.Proof.NoCounter
import Faest.QProof.Run
/-! The theorems of `Faest/Spec/QNoCounter.lean`: few oracles have a prefix after which every counter is rejected; under the
rest no search fails. -/
namespace Faest
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {S S' : Sig} {m d : Nat} {α β σ : Type}

/-! ## Programs under a fixed oracle -/

theorem Prog.allH_bind {H : Fn m} {P : β → Prop} {p : Prog (RO m) α} {g : α → Prog (RO m) β} :
    AllH H P (p.bind g) ↔ AllH H (fun a => AllH H P (g a)) p := by
  induction p <;> simp [AllH, *]

theorem Prog.allH_after {H : Fn m} {P : β → Prop} {p : Prog (RO m) α} {g : α → Prog (RO m) β} (h : ∀ a, AllH H P (g a)) :
    AllH H P (p.bind g) := allH_bind.2 ((all_of_forall h p).allH H)

theorem Prog.allH_val {H : Fn m} {P : α → Prop} {p : Prog (RO m) α} (hp : NoCoin p) : AllH H P p ↔ P (val H p) := by
  induction p with
  | pure a => rfl
  | unif n k => exact hp.elim
  | query q k ih => exact ih _ (hp _)

/-! ## The search under a fixed oracle -/

/-- Some counter after `P` gives an admissible challenge. -/
def Ctx.Live (C : Ctx) (H : Fn C.P.M) (P : Bits) : Prop :=
  ∃ x : BitVec 32, C.admissible ((H ⟨.H23, P ++ toBits x⟩).setWidth _) = true

theorem val_search (H : Fn C.P.M) (P : Bits) (fuel ctr : Nat) : val H (C.search P fuel ctr) = none ↔
    ∀ j, ctr ≤ j → j < ctr + fuel → ¬ C.admissible ((H ⟨.H23, P ++ toBits (BitVec.ofNat 32 j)⟩).setWidth _) = true := by
  induction fuel generalizing ctr with
  | zero => exact ⟨fun _ _ _ _ => by omega, fun _ => rfl⟩
  | succ fuel ih =>
    have e : val H (C.hash .H23 (P ++ toBits (BitVec.ofNat 32 ctr)) C.P.lam) =
      (H ⟨.H23, P ++ toBits (BitVec.ofNat 32 ctr)⟩).setWidth _ := rfl
    rw [search, val_bind, e]
    split
    · next h => exact ⟨nofun, fun k => (k ctr (Nat.le_refl _) (by omega) h).elim⟩
    · next h =>
      rw [ih]
      refine ⟨fun k j h1 h2 => ?_, fun k j h1 h2 => k j (by omega) (by omega)⟩
      by_cases e : j = ctr
      · exact e ▸ h
      · exact k j (by omega) (by omega)

theorem noCoin_full (P : Bits) : NoCoin (C.full P) := by rw [← full_eq]; exact noCoin_search _ _ _

theorem val_full (H : Fn C.P.M) (P : Bits) : val H (C.full P) = none ↔ ¬ C.Live H P := by
  rw [← full_eq, val_search]
  exact ⟨fun k ⟨x, hx⟩ => k x.toNat (Nat.zero_le _) (by have := x.isLt; omega) (by simpa using hx),
    fun k j _ _ h => k ⟨_, h⟩⟩

theorem Ctx.Live.found {H : Fn C.P.M} {P : Bits} (h : C.Live H P) : AllH H (·.isNone = false) (C.full P) := by
  rw [allH_val (noCoin_full P)]
  cases e : val H (C.full P) with
  | none => exact ((val_full H P).1 e h).elim
  | some _ => rfl

theorem ev_full (H : Fn C.P.M) (P : Bits) : ev H (C.full P) (fun o => ind (o = none)) = ind (¬ C.Live H P) := by
  rw [ev_noCoin (noCoin_full P), val_full]

theorem within_full {L : List Query} {P : Bits} (h : Covers L (P.length + 32)) : (C.full P).Within L := by
  rw [← full_eq]
  generalize 2 ^ 32 = fuel
  generalize 0 = ctr
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    refine Within.bind (p := C.hash _ _ _) ⟨h _ (by simp), fun _ => trivial⟩ fun _ => ?_
    split
    · trivial
    · exact ih _

/-! ## Few oracles have a prefix without a counter -/

theorem mean_dead {L : List Query} {n : Nat} (h : Covers L (n + 32)) :
    E0 L (fun H => ind (¬ ∀ P : Bits, P.length = n → C.Live H P)) ≤ 2 ^ n * C.epsNone := by
  let Ps : List Bits := (Enum.elems : List (BitVec n)).map toBits
  have len : Ps.length = 2 ^ n := by rw [List.length_map]; exact card_bitVec n
  have each (P) (hP : P ∈ Ps) : E0 L (fun H => ind (¬ C.Live H P)) = C.miss := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hP
    rw [← risk_fresh (P := toBits x) (c := []) fun _ => rfl, risk,
      wp_eq_Es (within_full (by simpa using h)) [] (fun o => ind (o = none)) fun _ => 0]
    exact Es_congr fun H => (ev_full H _).symm
  have sum : E0 L (fun H => lsum Ps fun P => ind (¬ C.Live H P)) = 2 ^ n * C.epsNone := by
    rw [E0, Es_lsum, epsNone_eq, miss_eq, ← show ((2 ^ n : Nat) : Rat) = 2 ^ n by simp, ← len, ← lsum_const]
    exact lsum_congr each
  rw [← sum]
  refine Es_mono fun H => ind_le_of (lsum_nonneg fun _ _ => ind_nonneg _) fun k => ?_
  obtain ⟨P, hP⟩ := Classical.not_forall.1 k
  obtain ⟨h1, h2⟩ := Classical.not_imp.1 hP
  exact ind_true h2 ▸ le_lsum_of_mem (f := fun P => ind (¬ C.Live H P)) (fun _ _ => ind_nonneg _)
    (List.mem_map.2 ⟨ofBits n P, Enum.complete _, toBits_ofBits h1⟩)

/-- An event that needs a prefix of length `n` without a counter is rare. -/
theorem rare {p : QProg C.O C.P.M d Bool} (n : Nat)
    (h : ∀ H, (∀ P : Bits, P.length = n → C.Live H P) → p.run H (qinit d) b2r = 0) : probQROM p ≤ 2 ^ n * C.epsNone := by
  obtain ⟨L, _, c, a, _⟩ := exists_list p p (n + 32)
  rw [probQROM_eq a]
  refine Rat.le_trans (Es_mono fun H => ?_) (mean_dead c)
  by_cases e : ∀ P : Bits, P.length = n → C.Live H P
  · rw [h H e]; exact ind_nonneg _
  · rw [ind_true e]; exact Rat.le_trans ((run_QF H p b2r_range).le _) (qnorm_init_le d)

theorem run_zero {H : Fn m} {p : QProg (RO m) m d Bool} (h : p.AllH H (· = false)) (ψ) : p.run H ψ b2r = 0 := by
  rw [QProg.run, runK_congr_on h (K' := fun _ _ => 0) (fun a ψ e => by simp [e, b2r]) ψ, runK_zero]

/-- If no call fails, no forger sees a failure. -/
theorem failsAt_never {H : Fn m} {failed : (q : S.Q) → S.R q → Bool} {h : Handler S (RO m) σ}
    (hh : ∀ q s, AllH H (fun r => failed q r.1 = false) (h q s)) (A : QProg S m d α) (s) :
    (A.failsAt failed h s).AllH H (· = false) := by
  rw [QProg.failsAt, QProg.allH_bind]
  induction A generalizing s with
  | pure a => rfl
  | unif n k ih => exact fun i => ih i s
  | query q k ih =>
    refine QProg.allH_bind.2 (QProg.allH_ofProg.2 ((hh q s).mono fun r e => ?_))
    simp only [e]; exact ih _ _
  | gate U _ k ih => exact ih s
  | measure b k ih => exact fun r => ih r s
  | qquery x put _ k ih => exact ih s

/-! ## The signer of v3 -/

theorem grind_found {H : Fn C.P.M} {ch2 : C.Ch2} {a : List C.K} (h : C.Live H (toBits ch2 ++ bitsK a)) :
    AllH H (·.isNone = false) (C.grind ch2 a (2 ^ 32) 0) := by
  rw [grind_eq, full_eq]; exact h.found

theorem sign_found {H : Fn C.P.M} (h : ∀ (ch2 : C.Ch2) (a : Vector C.K 7), C.Live H (toBits ch2 ++ bitsK a.toList)) (k pk msg rho) :
    AllH H (·.isNone = false) (C.sign k pk msg rho) := by
  have key (ch2 a) := grind_found (h ch2 a)
  unfold sign
  generalize 2 ^ 32 = fuel at key
  simp only [bind_eq, pure_eq]
  iterate 8 refine allH_after fun _ => ?_
  refine allH_bind.2 ((key _ _).mono fun g e => ?_)
  rcases g with _ | ⟨_, _⟩
  · cases e
  · rfl

theorem live_v3 {H : Fn C.P.M} (h : ∀ P : Bits, P.length = 10 * C.P.lam + 64 → C.Live H P) (ch2 : C.Ch2) (a : Vector C.K 7) :
    C.Live H (toBits ch2 ++ bitsK a.toList) := h _ (by simp; omega)

theorem qFails_zero {H : Fn C.P.M} (h : ∀ (ch2 : C.Ch2) (a : Vector C.K 7), C.Live H (toBits ch2 ++ bitsK a.toList)) (rho k pk)
    (A : QProg C.WSig C.P.M d α) :
    (A.failsAt C.noSignature (C.qOracles rho k pk) []).run H (qinit d) b2r = 0 ∧
    (A.failsAt C.noSignature (C.qSufOracles rho k pk) []).run H (qinit d) b2r = 0 := by
  constructor <;> refine run_zero (failsAt_never (fun q s => ?_) _ _) _ <;> cases q
  all_goals first
    | exact allH_after fun _ => allH_bind.2 ((sign_found h ..).mono fun σ e => by cases σ <;> first | rfl | cases e)
    | exact allH_after fun _ => rfl

theorem qSomeSignFails : QSomeSignFails := fun s T b _ rho k pk A =>
  ⟨Rat.le_trans (rare _ fun _ h => (qFails_zero (live_v3 h) rho k pk (A.run pk)).1) (stems_epsNone_le s T b),
   Rat.le_trans (rare _ fun _ h => (qFails_zero (live_v3 h) rho k pk (A.run pk)).2) (stems_epsNone_le s T b)⟩

/-! ## The event -/

theorem ev_noticing_true (H : Fn m) (h : Handler S (RO m) σ) (p : Prog S Bool) (s) :
    ev H ((p.bind fun later => .pure (true || later)).simulate h s) (fun r => b2r r.1) = 1 := by
  rw [simulate_bind, ev_bind]
  exact ev_const ..

/-- On a classical program, under each oracle. -/
theorem run_failsAt_ofProg (H : Fn m) (failed : (q : S.Q) → S.R q → Bool) (h : Handler S (RO m) σ) (p : Prog S α) (s) (ψ : QState d) :
    ((QProg.ofProg p).failsAt failed h s).run H ψ b2r =
      ev H (((p.noticing failed).simulate h s).bind fun r => .pure r.1) b2r * qnorm ψ := by
  rw [QProg.failsAt, run_bind, ev_bind]
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih =>
    simp only [QProg.ofProg, QProg.untilFailure, runK_sim_unif, ih, Prog.noticing, simulate_unif, ev_unif, avg_mul_right]
  | query q k ih =>
    simp only [QProg.ofProg, QProg.untilFailure, runK_sim_query, Prog.noticing, simulate_query, ev_bind]
    rw [← ev_mul_right]
    congr 1; funext r
    cases failed q r.1
    · simp only [Bool.false_eq_true, ite_false, ih, Bool.false_or, bind_pure']
    · exact congrArg (· * qnorm ψ) (ev_noticing_true H h _ _).symm

theorem prob_failsAt_ofProg (failed : (q : S.Q) → S.R q → Bool) (h : Handler S (RO m) σ) (p : Prog S α) (s) :
    probQROM (d := 1) ((QProg.ofProg p).failsAt failed h s) = probROM (((p.noticing failed).simulate h s).bind fun r => .pure r.1) := by
  obtain ⟨L, _, _, a, b⟩ := exists_list ((QProg.ofProg p : QProg S m 1 α).failsAt failed h s)
    (.ofProg (d := 1) (((p.noticing failed).simulate h s).bind fun r => .pure r.1)) 0
  have one : qnorm (qinit 1) = 1 := by decide +kernel
  rw [probQROM_eq a, probROM_eq_Es (within_ofProg.1 b)]
  exact Es_congr fun H => by rw [run_failsAt_ofProg, one, Rat.mul_one]

/-- A run that ends with a failure on record has met one. -/
theorem recorded_le {failed : (q : S.Q) → S.R q → Bool} {h : Handler S (RO m) σ} {bad : σ → Bool}
    (hh : ∀ q s, All (fun r => bad r.2 = true → (failed q r.1 || bad s) = true) (h q s)) (A : QProg S m d α) {s} (hs : bad s = false) :
    probQROM ((A.simulate h (fun _ _ => none) s).bind fun r => .pure (bad r.2)) ≤ probQROM (A.failsAt failed h s) := by
  refine probQROM_mono fun H => ?_
  rw [QProg.failsAt, run_bind, run_bind]
  generalize qinit d = ψ
  induction A generalizing s ψ with
  | pure a => simp only [QProg.untilFailure, runK_sim_pure, hs]; exact Rat.le_refl
  | unif n k ih => exact avg_mono fun i => ih i hs ψ
  | query q k ih =>
    simp only [QProg.untilFailure, runK_sim_query]
    refine ev_mono_on (hh q s) fun r e => ?_
    cases f : failed q r.1
    · exact ih _ (by simpa [f, hs] using e) ψ
    · exact runK_le_mul H _ (c := 1) (by decide) (fun a χ => Rat.mul_le_mul_of_nonneg_right (b2r_range _).2 (qnorm_nonneg _)) ψ
  | gate U _ k ih => exact ih hs _
  | measure b k ih => exact Rat.le_trans (Rat.add_le_add_right.2 (ih true hs _)) (Rat.add_le_add_left.2 (ih false hs _))
  | qquery x put _ k ih => exact ih hs _

/-- What a program sees does not depend on what the signer records. -/
theorem qOracles_wire (det k pk) (p : Prog C.WSig α) (s t) :
    (p.simulate (C.qOracles (C.pickRho det) k pk) s).bind (fun r => .pure r.1) =
      (p.simulate (C.wireOracles det k pk) t).bind fun r => .pure r.1 := by
  induction p generalizing s t with
  | pure a => rfl
  | unif n g ih => exact congrArg (Prog.unif n) (funext fun i => ih i s t)
  | query q g ih =>
    cases q <;> simp only [simulate_query, qOracles, wireOracles, signBits, bind_eq, pure_eq, bind_assoc', pure_bind']
    · congr 1; funext a; exact ih ..
    · congr 1; funext a; congr 1; funext a; exact ih ..

theorem qSufOracles_wire (det k pk) : C.qSufOracles (C.pickRho det) k pk = C.wireOracles det k pk := by
  funext q s
  cases q <;> simp only [qSufOracles, wireOracles, signBits, bind_eq, pure_eq, bind_assoc', pure_bind']

theorem qFailuresAreSeen : QFailuresAreSeen := fun C k pk =>
  ⟨fun det A => by
    have e := (failuresAreSeen C k pk).1 det A
    simp only [bind_eq, pure_eq] at e
    simp only [prob_failsAt_ofProg, qSufOracles_wire, qOracles_wire det k pk _ [] [], e]
    exact ⟨rfl, rfl⟩,
   fun rho A => recorded_le (bad := fun s : List (Bits × Option Bits) => s.any (·.2.isNone)) (fun q _ => by
      cases q
      · exact all_bind.2 (all_of_forall (fun _ => id) _)
      · exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => id) _)) _)) _ rfl⟩

end Faest
