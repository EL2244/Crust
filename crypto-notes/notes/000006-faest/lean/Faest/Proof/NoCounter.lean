import Faest.Spec.NoCounter
import Faest.Proof.Jam
import Faest.Proof.Padm
import Faest.Proof.Wire
/-! The theorems of `Faest/Spec/NoCounter.lean`. -/
namespace Faest
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

theorem fail_le' {p : Rat} (h0 : 1 / 2 ^ 20 ≤ p) (h1 : p ≤ 1) : (1 - p) ^ 2 ^ 32 ≤ 1 / 2 ^ 5800 := by
  have hp : 0 ≤ p := by grind
  have hc : ((2 ^ 14 : Nat) : Rat) = 16384 := by decide +kernel
  have h4 : 0 ≤ 16384 * p - 1 / 64 := by grind
  have hx : 0 ≤ (1 - p) ^ 2 ^ 14 := Rat.pow_nonneg (by grind)
  have h2 := one_sub_pow_le hp h1 (2 ^ 14)
  rw [show 2 ^ 32 = 2 ^ 14 * 4096 * 64 by decide, rat_pow_mul, rat_pow_mul]
  rw [hc] at h2
  generalize (1 - p) ^ 2 ^ 14 = x at *
  have h5 : x ≤ 64 / 65 := by have := Rat.mul_nonneg hx h4; grind
  have h6 : x ^ 4096 ≤ 1 / 2 ^ 91 := Rat.le_trans (pow_le_pow_of_le hx h5 _) (by decide +kernel)
  exact Rat.le_trans (pow_le_pow_of_le (Rat.pow_nonneg hx) h6 _) (by decide +kernel)

theorem Ctx.epsNone_eq (C : Ctx) : C.epsNone = (1 - C.padm) ^ 2 ^ 32 := by
  unfold Ctx.epsNone Ctx.pAdm Ctx.padm
  rw [prob_eq, expect_bind, expect_bits]; rfl

theorem epsNone_le (s : ParamSet) (T b) : (faest s T b).epsNone ≤ 1 / 2 ^ 5800 := by
  rw [epsNone_eq]; exact fail_le' (padm_ge s T b) (avg_le fun _ => ind_le_one _)

theorem pow_epsNone_le (s : ParamSet) (T b) {n : Nat} {ε : Rat} (h : 2 ^ n * (1 / 2 ^ 5800) ≤ ε) :
    2 ^ n * (faest s T b).epsNone ≤ ε :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (epsNone_le s T b) (Rat.pow_nonneg (by decide))) h

theorem stems_epsNone_le (s : ParamSet) (T b) : 2 ^ (10 * s.params.lam + 64) * (faest s T b).epsNone ≤ 1 / 2 ^ 3000 :=
  pow_epsNone_le s T b (by clear T; cases s <;> decide +kernel)

/-- Both bounds, for a program whose failures leave a dead prefix of length `n`. -/
theorem fails_le {α : Type} {p : Prog C.O α} {bad : α → Bool} {n : Nat}
    (h : All (fun r => bad r.1 = true → C.Jammed n r.2) (run p [])) :
    probROM (p.bind fun a => .pure (bad a)) ≤ 2 ^ n * C.epsNone ∧
      ∀ N : Nat, All (fun r => (stems r.2).length ≤ N) (run p []) → probROM (p.bind fun a => .pure (bad a)) ≤ N * C.epsNone := by
  have e : probROM (p.bind fun a => .pure (bad a)) ≤ wp p [] fun r => ind (C.Jammed n r.2) := by
    rw [probROM_eq, wp_bind]; exact wp_mono_on h fun r hr => ind_mono hr
  rw [epsNone_eq]
  exact ⟨Rat.le_trans e (wp_jammed p n), fun N hN => Rat.le_trans e (wp_touched hN n)⟩

theorem rho_jams (k pk) {α} (A : Prog C.AdvSig α) :
    All (fun r => r.1.2.any (·.2.isNone) = true → C.Jammed (10 * C.P.lam + 64) r.2) (run (A.simulate (C.realOracles k pk) []) []) := by
  refine jammed_simulate (bad := fun s : List (Bits × Option (Signature C.P)) => s.any (·.2.isNone) = true)
    (fun q s c => ?_) A (by simp)
  cases q with
  | ro q => exact all_run_bind.2 (all_of_forall (fun _ => .inl) _)
  | sign msg rho =>
    refine all_run_bind.2 ((sign_jams k pk msg rho c).mono fun r hr h => ?_)
    simp only [List.any_cons, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    exact h.elim (fun e => .inr (hr e)) .inl

theorem rho_touch (k pk) {α} {A : Prog C.AdvSig α} {q qs} (h1 : A.AtMost (C.isRO .H23) q) (h2 : A.AtMost C.isSign qs) :
    Touch (A.simulate (C.realOracles k pk) []) (q + qs) := by
  refine touch_simulate (fun q s => ?_) h1 h2 _
  cases q with
  | ro q => exact ((touch_ask q).bind (n' := 0) fun _ => touch_pure _ _).mono (by simp [isRO, isSign])
  | sign msg rho => exact (touch_sign k pk msg rho).bind (n' := 0) fun _ => touch_pure _ _

theorem failsRho_le (k pk) (A : C.Forger) : probROM (C.failsRho k pk A) ≤ 2 ^ (10 * C.P.lam + 64) * C.epsNone ∧
    ∀ q qs, C.Bounded A q qs → probROM (C.failsRho k pk A) ≤ (q .H23 + qs : Nat) * C.epsNone := by
  have h := fails_le (bad := fun r : _ × List (Bits × Option (Signature C.P)) => r.2.any (·.2.isNone)) (rho_jams k pk (A pk))
  simp only [failsRho, bind_eq, pure_eq]
  exact ⟨h.1, fun _ _ hA => h.2 _ (rho_touch k pk ((hA pk).1 _) (hA pk).2).start⟩

theorem failsWire_eq (det k pk) (A : C.WForger) : C.failsWire det k pk A = C.failsRho k pk (C.adapt det A) := by
  have e := wire_simulate det k pk (A pk) []
  simp only [show encSigned (C := C) [] = [] from rfl] at e
  simp only [failsWire, failsRho, adapt, bind_eq, pure_eq, e, simulate_bind, simulate_pure, bind_assoc', pure_bind']
  congr 1; funext r
  simp [encSigned, Function.comp_def]

theorem someSignFails : SomeSignFails := fun s T b =>
  ⟨epsNone_le s T b, fun k pk q qs =>
    ⟨fun det A hA => failsWire_eq det k pk A ▸ (failsRho_le k pk _).2 q qs (adapt_bounded det hA),
     fun A hA => (failsRho_le k pk A).2 q qs hA⟩⟩

theorem someSignFailsUnbounded : SomeSignFailsUnbounded := fun s T b =>
  ⟨stems_epsNone_le s T b, fun k pk =>
    ⟨fun det A => failsWire_eq det k pk A ▸ (failsRho_le k pk _).1, fun A => (failsRho_le k pk A).1⟩⟩

theorem bind_congr_all {S : Sig} {α β : Type} {p : Prog S α} {f g : α → Prog S β} (h : All (fun a => f a = g a) p) :
    p.bind f = p.bind g := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i (h i))
  | query q k ih => exact congrArg (Prog.query q) (funext fun r => ih r (h r))

theorem noticing_simulate {S S' : Sig} {α σ : Type} {h : Handler S S' σ} {failed : (q : S.Q) → S.R q → Bool} {bad : σ → Bool}
    (hh : ∀ q s, All (fun r => bad r.2 = (failed q r.1 || bad s)) (h q s)) (p : Prog S α) (s : σ) :
    (p.simulate h s).bind (fun r => .pure (bad r.2)) = ((p.noticing failed).simulate h s).bind fun r => .pure (r.1 || bad s) := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [Prog.noticing, simulate_unif, unif_bind, ih]
  | query q k ih =>
    simp only [Prog.noticing, simulate_query, bind_assoc', simulate_bind, simulate_pure, pure_bind', ih]
    refine bind_congr_all ((hh q s).mono fun r e => ?_)
    rw [e]
    congr 1; funext x
    cases x.1 <;> cases failed q r.1 <;> rfl

theorem noticing_start {S S' : Sig} {α σ : Type} {h : Handler S S' σ} {failed : (q : S.Q) → S.R q → Bool} {bad : σ → Bool}
    (hh : ∀ q s, All (fun r => bad r.2 = (failed q r.1 || bad s)) (h q s)) (p : Prog S α) {s : σ} (hs : bad s = false) :
    (p.simulate h s).bind (fun r => .pure (bad r.2)) = ((p.noticing failed).simulate h s).bind fun r => .pure r.1 := by
  simp only [noticing_simulate hh, hs, Bool.or_false]

theorem failuresAreSeen : FailuresAreSeen := fun C k pk =>
  ⟨fun det A => noticing_start (bad := fun s : List (Bits × Option Bits) => s.any (·.2.isNone))
      (fun q _ => by cases q <;> exact all_bind.2 (all_of_forall (fun _ => rfl) _)) _ rfl,
   fun A => noticing_start (bad := fun s : List (Bits × Option (Signature C.P)) => s.any (·.2.isNone))
      (fun q _ => by cases q <;> exact all_bind.2 (all_of_forall (fun _ => rfl) _)) _ rfl⟩

end Faest
