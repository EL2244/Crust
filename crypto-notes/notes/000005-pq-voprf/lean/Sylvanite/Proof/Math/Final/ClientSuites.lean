import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.ClientSetting
import Sylvanite.Proof.Math.Final.ClientUnlink
import Sylvanite.Proof.Math.Final.SimSuites
import Sylvanite.Proof.Math.Final.SimDev
import Sylvanite.Proof.Math.Final.KeyRom
import Sylvanite.Spec.Final.Claims
/-! The client claims of Spec/Final/Claims.lean for the suites. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The cores of a suite, with `b` bits per session. -/
structure Setting.ClientCores (T : Setting C N) (b : ℕ) : Prop where
  lens : T.Lens
  costs : ∃ cF ≤ 32, T.sch.Costs T.sim (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 3
  main : 0 < P.nMain ∧ P.nMain ≤ 31
  sim : T.sch.SimCore T.sim T.model (simErr b)
  bind : T.sch.KeyCore T.model (fun _ _ => pure true)
    fun qH qL => 2 * (qH + 2 ^ 10 * qL + 7 : ℕ) ^ 2 / 2 ^ num(digestBits)
  key : T.sch.KeyCore T.model (goodKey T.W T.Good) fun qH qL => epsKey (qH + 2 ^ 10 * qL + 2 ^ 9)

/-- The deviation core, with `e` bits per error. -/
def Setting.DevBits (T : Setting C N) (e : ℕ) : Prop :=
  T.sch.DevCore T.sim T.model fun lim qH _ _ qF => lim / 2 ^ e + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits)

noncomputable def simRest (T : ℕ) : ℝ≥0∞ := 2 * T / 2 ^ num(level) + (T : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 5)
noncomputable def collRest (T : ℕ) : ℝ≥0∞ := 2 * (T : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits)

theorem client_ge (k : Numbers) (q T : ℕ) :
    q * (2 ^ k.b)⁻¹ + simRest T + 3 * collRest T ≤ k.client q T := by
  simp only [Numbers.client, simRest, collRest, div_eq_mul_inv, inv_two_pow num(level) num(digestBits - level) rfl,
    inv_two_pow num(digestBits - 5) 5 rfl, inv_two_pow num(digestBits - 8) 8 rfl]
  calc _ = q * (2 ^ k.b)⁻¹ + 2 * T * (2 ^ num(digestBits - level) * kap) + T ^ 2 * (38 * kap) := by ring
    _ ≤ _ := by gcongr <;> norm_num

theorem key_le_client (k : Numbers) (T : ℕ) : epsKey T ≤ k.client 0 T := by
  simp only [Numbers.client, epsKey, div_eq_mul_inv, inv_two_pow num(level) num(digestBits - level) rfl, inv_two_pow num(digestBits - 8) 8 rfl]
  calc _ = 0 + 1 * T * (2 ^ num(digestBits - level) * kap) + T ^ 2 * (5 * kap) := by ring
    _ ≤ _ := by gcongr <;> norm_num

theorem AtClients.calls {I RG α} {A : Rom.Adv (Cli I) RG α} {n} (h : AtClients A n) :
    Calls A Cli.wLoad n.load ∧ Calls A Cli.wStart n.start ∧ Calls A Cli.wFinish n.finish :=
  ⟨h.load.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wLoad],
    h.start.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wStart],
    h.finish.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wFinish]⟩

theorem AtClients.env {Leak α} {A : Env Rom Leak α} {n} (h : AtClients A n) :
    EnvBound A n.hash n.load n.start n.finish := ⟨h.hash, h.calls.1, h.calls.2.1, h.calls.2.2⟩

theorem Count.split {n : Count} {x T : ℕ} (h : n.work + x ≤ T) : ∃ U, T = U + 2 ^ 10 ∧
    n.hash + 2 * 2 ^ 10 * n.load + 2 ^ 39 * n.start + 2 ^ 7 * n.finish + x ≤ U :=
  ⟨T - 2 ^ 10, by unfold Count.work at h; omega, by unfold Count.work at h; omega⟩

namespace Setting.ClientCores
variable {T : Setting C N} {k : Numbers} (h : T.ClientCores k.b)
include h

theorem closed_of {good εk fk} (c : T.sch.KeyCore T.model good εk)
    (bk : ∀ qH qL U, qH + 2 ^ 10 * qL ≤ U → εk qH qL ≤ fk U) :
    Closed Rom T.β.lower T.sch T.sim good (2 ^ 10) (2 ^ 38) (2 ^ 7) (2 ^ 14) (2 ^ k.b)⁻¹
      (fun U => simRest (U + 2 ^ 10)) fk := by
  obtain ⟨cF, hF, hC⟩ := h.costs
  have := h.main.2
  refine T.closed h.lens hC h.sim c (by omega) (fun qH qL qS qF U hU => ?_) bk
  have : simT qH qL qS qF ≤ U + 2 ^ 10 := by unfold simT; omega
  rw [simErr, simRest, add_assoc, div_eq_mul_inv]; gcongr

theorem closed : Closed Rom T.β.lower T.sch T.sim (fun _ _ => pure true) (2 ^ 10) (2 ^ 38) (2 ^ 7)
    (2 ^ 14) (2 ^ k.b)⁻¹ (fun U => simRest (U + 2 ^ 10)) fun U => collRest (U + 2 ^ 10) :=
  h.closed_of h.bind fun qH qL U hU => by
    have : qH + 2 ^ 10 * qL + 7 ≤ U + 2 ^ 10 := by omega
    rw [collRest]; gcongr

omit h in
theorem closedDev (d : T.DevBits k.e) : ClosedDev Rom T.β.lower T.sch T.sim (2 ^ 10) (2 ^ 38) (2 ^ 7)
    (2 ^ k.e)⁻¹ fun U => collRest (U + 2 ^ 10) :=
  ⟨_, d, fun n qH qL qS qF U hU => by
    have : n + qH + qF ≤ U + 2 ^ 10 := by omega
    simp only [collRest]; rw [div_eq_mul_inv]; gcongr⟩

/-- Simulation at the level of typed queries. -/
theorem simAll {α} {A : Env T.model ℕ α} {qH qL qS qF U} (b : EnvBound A qH qL qS qF)
    (hU : qH + 2 ^ 12 * qL + 2 ^ 39 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ U) (lim) :
    Close (k.client qS U) (T.sch.withClients lim A) ((T.sch.simulated T.sim false).withClients lim A) := by
  obtain ⟨U, rfl⟩ : ∃ V, U = V + 2 ^ 10 := ⟨U - 2 ^ 10, by omega⟩
  obtain ⟨-, -, -, ok, cL, cB, cF, cV, εs, εk, H, -, -, c⟩ := h.closed.unpack
  obtain ⟨k1, k2⟩ := c qH qL qS qF U (by omega)
  refine (H.sim_close b lim).mono (le_trans ?_ (client_ge ..))
  gcongr; norm_num

variable (good)

theorem priv (A n U) (a : AtClients A n) (w : n.work ≤ U) :
    gap (((T.sch.lower T.β.lower).play good Rom).clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (((T.sch.lower T.β.lower).play good Rom).clients ⊤ (Prod.fst <$> wrap (leftRight true) A []))
      ≤ 2 * k.client n.start U := by
  obtain ⟨U, rfl, w⟩ := Count.split (x := 0) w
  refine (h.closed.priv a.hash a.calls.1 a.calls.2.1 a.calls.2.2 (T := U) (by omega)).trans
    (le_trans ?_ (mul_le_mul_right (client_ge ..) 2))
  rw [← mul_add]; gcongr; exact le_mul_of_one_le_left' (by norm_num)

theorem simClaim (lim A n U) (a : AtClients A n) (w : n.work ≤ U) :
    gap (((T.sch.lower T.β.lower).play good Rom).clients lim A)
      (((T.sch.lower T.β.lower).simulated (T.sim.lower T.β.lower) false).withClients lim A true)
      ≤ k.client n.start U := by
  obtain ⟨U, rfl, w⟩ := Count.split (x := 0) w
  refine (h.closed.sim a.env (T := U) (by omega) lim).trans (le_trans ?_ (client_ge ..))
  gcongr; norm_num

omit good in
theorem keyClaim (A n U) (a : AtClients A n) (w : n.work ≤ U) :
    ((T.sch.lower T.β.lower).play (fun pk r => (goodKey T.W T.Good pk r).subst T.β.lower) Rom).key A
      ≤ k.client 0 U := by
  obtain ⟨U, rfl, w⟩ := Count.split (x := 0) w
  refine ((h.closed_of (fk := fun U => epsKey (U + 2 ^ 10)) h.key fun qH qL V hV => ?_).key a.env
    (T := U) (by omega)).trans (key_le_client ..)
  have : qH + 2 ^ 10 * qL + 2 ^ 9 ≤ V + 2 ^ 10 := by omega
  unfold epsKey; gcongr

omit h good in
theorem one_le (R q U : ℕ) {a : ℝ≥0∞} (ha : a ≤ 2) : R * (2 ^ k.e)⁻¹ + collRest U +
    (q * (2 ^ k.b)⁻¹ + simRest U) + a * collRest U ≤ R / 2 ^ k.e + k.client q U :=
  calc _ ≤ R * (2 ^ k.e)⁻¹ + collRest U + (q * (2 ^ k.b)⁻¹ + simRest U) + 2 * collRest U := by gcongr
    _ = R * (2 ^ k.e)⁻¹ + (q * (2 ^ k.b)⁻¹ + simRest U + 3 * collRest U) := by ring
    _ ≤ _ := add_le_add (div_eq_mul_inv ..).ge (client_ge ..)

omit h good in
theorem two_le (R q U : ℕ) : R * (2 ^ k.e)⁻¹ + collRest U +
    2 * (q * (2 ^ k.b)⁻¹ + simRest U) + 2 * collRest U ≤ R / 2 ^ k.e + 2 * k.client q U :=
  calc _ ≤ R * (2 ^ k.e)⁻¹ + collRest U + 2 * (q * (2 ^ k.b)⁻¹ + simRest U) + 5 * collRest U := by
        gcongr; norm_num
    _ = R * (2 ^ k.e)⁻¹ + 2 * (q * (2 ^ k.b)⁻¹ + simRest U + 3 * collRest U) := by ring
    _ ≤ _ := add_le_add (div_eq_mul_inv ..).ge (mul_le_mul_right (client_ge ..) 2)

theorem verifiable (d : T.DevBits k.e) : Verifiable ((T.sch.lower T.β.lower).play good Rom)
    (T.sch.lower T.β.lower) (T.sim.lower T.β.lower) k where
  verif R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.split (x := 2 ^ 14 * n.finish + R) (n := n) (T := U) (by omega)
    exact (h.closed.verif (closedDev d) (min_le_left ..) a.env (T := U) (by omega)).2.trans
      (le_trans (le_of_eq (by rw [one_mul])) (one_le R n.start _ one_le_two))
  uniq R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.split (x := 2 ^ 14 * n.finish + R) (n := n) (T := U) (by omega)
    exact (h.closed.verif (closedDev d) (min_le_left ..) a.env (T := U) (by omega)).1.trans
      (le_trans (le_of_eq (by rw [one_mul])) (one_le R n.start _ one_le_two))
  exact R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.split w
    exact (h.closed.exact (closedDev d) (min_le_left ..) a.env (T := U) (by omega)).trans
      (one_le R n.start _ le_rfl)
  popriv2 R A n U a w := by
    obtain ⟨U, rfl, w⟩ := Count.split w
    have c := h.closed
    obtain ⟨j, e, q, ok, cL, cB, cF, cV, εs, εk, H, -, hl, z⟩ := c.unpack
    obtain ⟨εd, d, hd⟩ := closedDev d
    obtain ⟨k1, k2⟩ := z n.hash n.load n.start n.finish U (by omega)
    have k3 := Closed.dev_le (qH := n.hash) (qL := n.load) (qS := n.start) (qF := n.finish) (T := U)
      hd hl (le_refl R) (by omega)
    have b : ∀ x, EnvBound (Prod.fst <$> wrap (pairs x) (upA T.β.lower j A) ([], fun _ => none))
        n.hash n.load n.start n.finish := fun x =>
      have p := envBound_pairs (a.hash.upA q)
        (a.load.mono_weight fun q => by cases q <;> simp [Pop2.calls, Pop2.wLoad, Cli.wLoad]).upA
        ((a.start.mono_weight (v := Pop2.wReq) fun q => by
          cases q <;> simp [Pop2.calls, Pop2.wReq, Cli.wStart]).upA)
        (a.finish.mono_weight fun q => by cases q <;> simp [Pop2.calls, Pop2.wFin, Cli.wFinish]).upA
        x ([], fun _ => none)
      EnvBound.map ⟨p.hash, p.load, Calls.wrap (calls_pairs x (fun _ => le_rfl)
        (fun _ _ _ _ _ _ _ _ _ => le_rfl) fun _ _ _ _ => le_rfl) a.start.upA _, p.finish⟩ _
    refine (popriv2Adv_up T.sch e R A).trans_le ((adv_le_of_close (H.close_of_exact (b false) (b true)
      d R (pop2_canonSt H.avg (fun O o => (H.sim O o).1.marked) _))).trans
      (le_trans ?_ (two_le R n.start _)))
    gcongr
  batch R m b b' A n U hb hb' a w := by
    obtain ⟨U, rfl, w⟩ := Count.split w
    exact (adv_le_of_close (h.closed.batch_close (closedDev d) (min_le_left ..) a.hash
      (a.load.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wLoad, Cli.wLoad])
      (a.start.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wStart, Cli.wStart])
      (a.finish.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wFinish, Cli.wFinish])
      (T := U) (by omega) hb hb')).trans (two_le R n.start _)
  unlink R m D lens A n U hD a w := by
    obtain ⟨U, rfl, w⟩ := Count.split w
    refine (h.closed.unlink hD (closedDev d) h.main.1 (min_le_left ..) a.hash
      (a.load.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wLoad, Cli.wLoad])
      (a.start.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wStart, Cli.wStart])
      (a.finish.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wFinish, Cli.wFinish])
      (T := U) (by omega)).trans (add_le_add le_rfl (le_trans (le_of_eq ?_)
        (one_le R n.start _ one_le_two)))
    ring

end Setting.ClientCores
end Sylvanite.Final

namespace Sylvanite.Suites
open Final

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.clientCores (s : SuiteId) : s.setting.ClientCores s.simBits :=
  ⟨s.lens, ⟨_, by cases s <;> decide, s.costs⟩, by cases s <;> decide +kernel, s.simCore, s.bindCore, s.keyCore⟩
set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.devBits (s : SuiteId) (hv : s.verifiable) : s.setting.DevBits s.e := (s.devCore hv)

end Sylvanite.Suites
