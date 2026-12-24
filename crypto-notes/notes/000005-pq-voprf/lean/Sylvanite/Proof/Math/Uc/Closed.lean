import Sylvanite.Proof.Math.Uc.Main
import Sylvanite.Proof.Math.Uc.BindMain
import Sylvanite.Spec.Uc.Claims
import Sylvanite.Proof.Math.Uc.ClientSuites
import Sylvanite.Proof.Math.Uc.MapLeak
import Sylvanite.Proof.Math.Final.SecureLeak
import Sylvanite.Proof.Math.Final.Closed
/-! The simulation theorem in closed form. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge
variable {F Leak : Type} [Field F] [DecidableEq F] {S : Scheme Bytes (RB Bytes Block) Leak}
  {C : S.ClientSim} {P : Shape S C Digest F} {U : Aux P} {free : Bytes → Prop}
  {Z : Suite} [Nonempty (Fin Z.P.m)] {D : Z.Setup} {k : Numbers}
  {red : ℕ → Final.Rom.Adv Srv (Srv.Ans Leak) Scheme.Forgery → Z.OmuAdv}

theorem bound_of {α} {E : Env Final.Rom free Leak α} {n g} (w : Within E Call.srvCalls Call.cliCalls n)
    (h : Calls E Call.wHash g) : Bound E (n.hash + g) n.key n.upkeep n.eval (n.value + n.check) n.load
      n.start n.finish := by
  refine ⟨(Comp.Cost.add w.hash h).mono_weight ?_, w.key.mono_weight ?_, w.upkeep.mono_weight ?_,
    w.eval.mono_weight ?_, (w.value.add w.check).mono_weight ?_, w.load.mono_weight ?_,
    w.start.mono_weight ?_, w.finish.mono_weight ?_⟩
  · rintro ((e | q) | q); exacts [e.elim, le_rfl, by cases q <;> exact le_rfl]
  all_goals rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact le_rfl

variable (U free D k red) in
/-- The cores in closed form. -/
structure Cores : Prop where
  setting : Setting U encD free (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132 (2 ^ 29)
  nOut : S.nOut ≤ 32
  sim : SimFull S C (simFullErr k.b)
  bind : BindCore U Bind.bindBound
  zero : S.ZeroCore Final.Rom P.toLast zeroBound
  entropy : EntropyCore S C (2 ^ num(digestBits - 5))⁻¹ (2 ^ 126)⁻¹
  omu : ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 → n.work ≤ T →
    S.omuAdv A ≤ k.server (Final.against D (red n.key A)) n.key T ∧ Uses D (red n.key A) T n.eval n.check

theorem sim_tau {b qH qL qS qF q T : ℕ} (h : tClient qH qL qS qF + 7 ≤ T) (hq : qS ≤ q) :
    simFullErr b qH qL qS qF ≤ q / 2 ^ b + 2 * (T / 2 ^ num(level)) + 36 * tau T := by
  have a := tau_shift T 5 (by omega)
  norm_num only at a
  have t : tClient qH qL qS qF ≤ T := by omega
  calc _ ≤ q * (2 ^ b)⁻¹ + (2 * T / 2 ^ num(level) + (T : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 5)) + 2 * (2 * T ^ 2 / 2 ^ num(digestBits)) := by
        unfold simFullErr; gcongr
    _ = _ := by rw [a, mul_div_assoc, mul_div_assoc, ← tau, div_eq_mul_inv (q : ℝ≥0∞)]; ring

theorem bind_tau {qH u qU qE qL qP T : ℕ} (h : qH + 2 ^ 41 * (u + qU) + 2 ^ 9 * (qE + qL + qP) ≤ 2 * T) :
    Bind.bindBound qH u qU qE qL qP ≤ 4 * (T / 2 ^ num(level)) + 256 * tau T := by
  replace h := h.trans (show 2 * T ≤ 4 * T by omega)
  have a := tau_shift T 4 (by omega)
  norm_num only at a
  calc _ ≤ (4 * T : ℕ) / 2 ^ num(level) + ((4 * T : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 4) := by
        unfold Bind.bindBound; dsimp only; gcongr
    _ = _ := by
      push_cast
      rw [mul_pow, mul_div_assoc, mul_div_assoc, a]; ring

theorem client_tau (k : Numbers) (q T : ℕ) :
    k.client q T = q / 2 ^ k.b + 4 * (T / 2 ^ num(level)) + 256 * tau T := by
  have a := tau_shift T 8 (by omega)
  norm_num only at a
  rw [Numbers.client, a, mul_div_assoc]

/-- The counts of the proof are within the work charged. -/
theorem counts {n H u qU qE qV qL qS qF m T : ℕ} (hn : n ≤ 32)
    (hT : 2 ^ 9 * (m + 1) * H + 2 ^ 44 * (u + qU) + 2 ^ 31 * (qE + qL) + 2 ^ 9 * qV + 2 ^ 40 * qS +
      2 ^ 24 * qF + 2 ^ 10 ≤ T) :
    tForge n (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132 H u qE qV qL qS qF m + 2 ^ 43 * (u + qU) +
      2 ^ 12 * (qE + qF) + 2 ^ 5 * nTest n H qF m + 2 ^ 10 ≤ T ∧
    tClient (tSrv (2 ^ 41) (2 ^ 23) 132 H u qU qE qV) qL qS qF + 7 ≤ T ∧
    tClient (tRed n (2 ^ 41) (2 ^ 30) (2 ^ 23) 132 H u qU qE qV qS qF m) (qL + u) qS qF + 7 ≤ T ∧
    tHyb n (2 ^ 38) 32 132 H qV qS qF + 2 ^ 41 * (u + qU) + 2 ^ 9 * (qE + qL + H) ≤ 2 * T ∧
    tAll n (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132 H u qU qE qV qL qS qF + 6 * (n + 1) + 3 ≤ T ∧
    tIn n (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132 H u qU qE qV qL qS qF m + 6 * (qS * n) + 3 ≤ T ∧
    qS * n + H ≤ T ∧ tLast n H qV qF m ≤ T ∧ 32 * qS ≤ T ∧ qS + qE ≤ T := by
  have n₁ := Nat.mul_le_mul_left qF hn
  have n₂ := Nat.mul_le_mul_left qS hn
  have n₃ := Nat.zero_le (H * m)
  have n₄ := Nat.zero_le (qF * n)
  have n₅ := Nat.zero_le (qS * n)
  unfold tForge tClient tCli tSrv tRed tAll tHyb tIn tLast nTest
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem prefix_tau {qS qE T : ℕ} (a : 32 * qS ≤ T) (b : qS + qE ≤ T) :
    qS * ((qS + qE : ℕ) * (2 ^ num(digestBits - 5) : ℝ≥0∞)⁻¹ + (2 ^ 126)⁻¹) ≤ tau T + qS / 2 ^ 126 := by
  have e : ((2 : ℝ≥0∞) ^ num(digestBits - 5))⁻¹ = (32 : ℕ) / 2 ^ num(digestBits) := by
    rw [show (2 : ℝ≥0∞) ^ num(digestBits) = (32 : ℕ) * 2 ^ num(digestBits - 5) by
        rw [show num(digestBits) = 5 + num(digestBits - 5) from rfl, pow_add]; norm_num, ← mul_one ((32 : ℕ) : ℝ≥0∞), mul_assoc,
      one_mul, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), one_div]
  rw [mul_add, e, ← mul_div_assoc, ← mul_div_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
  refine add_le_add (le_tau' ?_) (div_eq_mul_inv _ _).ge
  rw [sq, mul_comm _ 32, ← mul_assoc, mul_comm qS]; exact Nat.mul_le_mul a b

theorem atServers {α} {B : Final.Rom.Adv Srv (Srv.Ans Leak) α} {a u qU qE qV} (f₁ : Model.Hashes B a)
    (f₂ : Calls B Srv.wKey u) (f₃ : Calls B Srv.wUpkeep qU) (f₄ : Calls B Srv.wEval qE)
    (f₅ : Calls B Srv.wCheck qV) (f₆ : Calls B (fun q => q.wValue + q.wSession + q.wFinish) 0) :
    AtServers B ⟨a, u, qU, qE, 0, qV, 0, 0, 0, 0, 0⟩ :=
  ⟨f₁, f₂.mono_weight (by simp), f₃.mono_weight (by simp), f₄.mono_weight (by simp),
    f₆.mono_weight (by simp; omega), f₅.mono_weight (by simp), f₆.mono_weight (by simp; omega),
    f₆.mono_weight (by simp), (Calls.zero _).mono_weight (by simp), (Calls.zero _).mono_weight (by simp),
    (Calls.zero _).mono_weight (by simp)⟩

namespace Cores
variable (h : Cores U free D k red)
include h

/-- The step before the bound on the forger, for any type of output. -/
theorem before_mauls {v : Bool} {lim : ℕ∞} {εD} (hd : v = true → DevFull S C lim εD)
    {α} {E : Env Final.Rom free Leak α} {n g T m} (hv : m = 0 ∨ S.nOut = 1)
    (w : Within E Call.srvCalls Call.cliCalls n) (hg : Calls E Call.wHash g)
    (hm : Mauls U encD v lim E m) (hT : ucWork n g m ≤ T) {d : ℝ≥0∞}
    (dv : (if v then εD (tSrv (2 ^ 41) (2 ^ 23) 132 (n.hash + g) n.key n.upkeep n.eval (n.value + n.check))
      n.load n.start n.finish else 0) ≤ d + 2 * tau T) :
    Close (S.omuAdv (forger P encD U.tools lim (n.hash + g) m E) +
      (2 * k.client n.start T + n.start / 2 ^ 126 + d))
      (real S lim E) (ideal S (P.simulator encD) v lim E) := by
  have c := real_close_mauls h.setting h.sim h.bind h.zero h.entropy hd hv (bound_of w hg) hm
  obtain ⟨-, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := counts h.nOut hT
  refine c.mono ?_
  have card : (Fintype.card Digest : ℝ≥0∞) = 2 ^ num(digestBits) := Nizk.KeyCfg.card_digest
  have s₆ : ((n.start * S.nOut * (n.start * S.nOut + (n.hash + g)) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) ≤ tau T :=
    le_tau' (by rw [sq]; exact Nat.mul_le_mul (by omega) c₆)
  have s₇ : (tLast S.nOut (n.hash + g) (n.value + n.check) n.finish m : ℝ≥0∞) ^ 2 / (2 * 2 ^ num(digestBits)) ≤
      tau T := by
    unfold tau; gcongr; exact le_mul_of_one_le_left' one_le_two
  rw [card, client_tau]
  refine (add_le_add (sim_tau c₁ le_rfl) (add_le_add (add_le_add (add_le_add (add_le_add (bind_tau c₃)
    (prefix_tau c₈ c₉)) (zero_tau c₄)) dv) (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (sim_tau c₂ le_rfl)) (zero_tau c₅)) s₆) s₇))).trans ?_
  generalize S.omuAdv _ = x, (n.start : ℝ≥0∞) / 2 ^ k.b = y, (T : ℝ≥0∞) / 2 ^ num(level) = z,
    (n.start : ℝ≥0∞) / 2 ^ 126 = w
  calc _ = x + 2 * y + 8 * z + w + d + 345 * tau T := by ring
    _ ≤ x + 2 * y + 8 * z + w + d + 512 * tau T := by gcongr; norm_num
    _ = _ := by ring

theorem before_omu {v : Bool} {lim : ℕ∞} {εD} (hd : v = true → DevFull S C lim εD)
    (hv : v = true ∨ S.nOut = 1) {α} {E : Env Final.Rom free Leak α} {n g T m}
    (w : Within E Call.srvCalls Call.cliCalls n) (hg : Calls E Call.wHash g)
    (hm : m = if v then 0 else n.finish) (hT : ucWork n g m ≤ T) {d : ℝ≥0∞}
    (dv : (if v then εD (tSrv (2 ^ 41) (2 ^ 23) 132 (n.hash + g) n.key n.upkeep n.eval (n.value + n.check))
      n.load n.start n.finish else 0) ≤ d + 2 * tau T) :
    Close (S.omuAdv (forger P encD U.tools lim (n.hash + g) m E) +
      (2 * k.client n.start T + n.start / 2 ^ 126 + d))
      (real S lim E) (ideal S (P.simulator encD) v lim E) :=
  h.before_mauls hd (hv.imp_left fun e => by simp [hm, e]) w hg (hm ▸ mauls_of h.setting (bound_of w hg)) hT dv

omit h in
theorem dev_tau {R : ℕ} {n : Count} {g T} (hT : ucWork n g 0 + R ≤ T) :
    devFullErr k.e R (tSrv (2 ^ 41) (2 ^ 23) 132 (n.hash + g) n.key n.upkeep n.eval (n.value + n.check))
      n.load n.start n.finish ≤ R / 2 ^ k.e + 2 * tau T := by
  have a : (min (R : ℕ∞) n.finish).toNat ≤ R := ENat.toNat_le_of_le_natCast (min_le_left ..)
  rw [devFullErr, div_eq_mul_inv (R : ℝ≥0∞), tau, mul_div_assoc]
  have : tClient (tSrv (2 ^ 41) (2 ^ 23) 132 (n.hash + g) n.key n.upkeep n.eval (n.value + n.check))
      n.load n.start n.finish + (min (R : ℕ∞) n.finish).toNat ≤ T := by
    simp only [tClient, tCli, tSrv, ucWork] at *; omega
  gcongr

theorem close {v : Bool} {lim : ℕ∞} {εD} (hd : v = true → DevFull S C lim εD) (hv : v = true ∨ S.nOut = 1)
    {E : Env Final.Rom free Leak Bool} {n g T m} (w : Within E Call.srvCalls Call.cliCalls n)
    (hg : Calls E Call.wHash g) (hu : 0 < n.key) (hm : m = if v then 0 else n.finish)
    (hT : ucWork n g m ≤ T) {d : ℝ≥0∞}
    (dv : (if v then εD (tSrv (2 ^ 41) (2 ^ 23) 132 (n.hash + g) n.key n.upkeep n.eval (n.value + n.check))
      n.load n.start n.finish else 0) ≤ d + 2 * tau T) :
    gap (real S lim E true) (ideal S (P.simulator encD) v lim E true) ≤
      bound D k (red n.key (forger P encD U.tools lim (n.hash + g) m E)) n T + d ∧
      Uses D (red n.key (forger P encD U.tools lim (n.hash + g) m E)) T (n.eval + n.finish)
        (nTest S.nOut (n.hash + g) n.finish m) := by
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := forger_bound (lim := lim) (m := m) h.setting (bound_of w hg)
  have c₀ := (counts h.nOut hT).1
  have o := h.omu _ _ T (atServers f₁ f₂ f₃ f₄ f₅ f₆) hu rfl rfl rfl
    (by simp only [Count.work]; omega)
  refine ⟨(adv_le_of_close (h.before_omu hd hv w hg hm hT dv)).trans
    ((add_le_add o.1 le_rfl).trans (le_of_eq ?_)), o.2⟩
  simp only [bound, add_assoc]

theorem simulates (h₁ : S.nOut = 1) : Simulates (free := free) (fun lim E => real S lim E true) S
    (P.simulator encD) D (fun lim u qH m E => red u (forger P encD U.tools lim qH m E)) k := by
  intro lim E n g T w hg hu hT
  have := h.close (v := false) (lim := lim) (εD := 0) nofun (.inr h₁) w hg hu rfl hT (d := 0) zero_le
  simpa [nTest, h₁] using this

theorem simulatesVerifiable (hd : ∀ lim, DevFull S C lim (devFullErr k.e lim)) :
    SimulatesVerifiable (free := free) (fun lim E => real S lim E true) S
    (P.simulator encD) D (fun lim u qH m E => red u (forger P encD U.tools lim qH m E)) k := by
  intro R E n g T w hg hu hT
  have := h.close (v := true) (lim := R) (fun _ => hd R) (.inl rfl) w hg hu (m := 0) rfl (T := T) (by omega)
    (d := R / 2 ^ k.e) (dev_tau hT)
  simpa [nTest] using this

end Cores

theorem ideal_congr {Q O Leak α} {R : Q → Type} {M : Model Q R} {W : World Q R O} {free}
    {S S' : Scheme Q R Leak} (a : S.reqId = S'.reqId) (b : S.nOut = S'.nOut) (X : Simulator M W Leak)
    (v lim) (E : Env M free Leak α) : ideal S X v lim E = ideal S' X v lim E := by
  have : functionality (free := free) S X v lim = functionality S' X v lim := by
    funext q ⟨t, g⟩
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [functionality, a, b]
  simp only [ideal, this]

section
variable {Leak' : Type} {real : ℕ∞ → Env Final.Rom free Leak Bool → ℝ≥0∞}
  {real' : ℕ∞ → Env Final.Rom free Leak' Bool → ℝ≥0∞} {S' : Scheme Bytes (RB Bytes Block) Leak}
  {X : Simulator Final.Rom World.strings Leak} {r : ℕ∞ → ℕ → ℕ → ℕ → Env Final.Rom free Leak Bool → Z.OmuAdv}
  (f : Leak → Leak') (a : S.reqId = S'.reqId) (b : S.nOut = S'.nOut)
  (e : ∀ lim E, real' lim E = real lim (seeing (Call.relabel f) E))
include a b e

/-- Another scheme with the same constants, whose leakage is shown through `f`. -/
theorem Simulates.mapLeak (h : Simulates real S X D r k) : Simulates real' (S'.mapLeak f) (X.mapLeak f) D
    (fun lim u qH m E => r lim u qH m (seeing (Call.relabel f) E)) k := fun lim E n g T w hg hu hT => by
  rw [e, ideal_mapLeak, ← ideal_congr a b]
  exact h lim _ n g T (w.seeing _) (hg.seeing _) hu hT

theorem SimulatesVerifiable.mapLeak (h : SimulatesVerifiable real S X D r k) :
    SimulatesVerifiable real' (S'.mapLeak f) (X.mapLeak f) D
      (fun lim u qH m E => r lim u qH m (seeing (Call.relabel f) E)) k := fun R E n g T w hg hu hT => by
  rw [e, ideal_mapLeak, ← ideal_congr a b]
  exact (show S.nOut = (S'.mapLeak f).nOut from b) ▸ h R _ n g T (w.seeing _) (hg.seeing _) hu hT

end

end Sylvanite.Final.Uc
