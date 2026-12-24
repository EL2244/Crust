import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.ClientGeo
import Sylvanite.Proof.Math.Leak.ClientSim
import Sylvanite.Proof.Math.Leak.ClientClaimRom
import Sylvanite.Proof.Math.Leak.HopRom
import Sylvanite.Proof.Math.Leak.PlusSuites
import Sylvanite.Proof.Math.Final.SimSuites
/-! `SimCore` with the leakage of the code, in closed form for the suites. -/
open ENNReal
namespace Sylvanite
namespace Leak
open Suite Seeding Final Privacy Model Nizk Consts
open Sylvanite.Comp hiding pure bind

section idle
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Λ α : Type}

theorem serve_unused {G σ} {RG : G → Type} {h h' : ∀ q, σ → Comp Q R (RG q × σ)} {w : G → ℕ}
    (e : ∀ q, w q = 0 → h q = h' q) {A : M.Adv G RG α} (hA : Calls A w 0) (s) :
    Model.serve h A s = Model.serve h' A s := by
  induction A generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b (Cost.of_sample hA b) s)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := Cost.of_query hA
    have ih' : ∀ r s, Model.serve h (k r) s = Model.serve h' (k r) s := fun r s =>
      ih r (Cost.mono (h2 r) (by simp)) s
    unfold Model.serve at ih' ⊢
    rw [sim_query, sim_query]
    simp only [ih']
    rcases q with q | q
    · rfl
    · dsimp only; rw [e q (by simpa using h1)]

/-- Without a start, sessions do not matter. -/
theorem no_start {p} (hM : M.Pointwise p) (S : Scheme Q R Λ) (l : Λ) {St St' b b' f f'}
    {A : Scheme.Env M Λ α} (hA : Calls A Cli.wStart 0) :
    M.run (Prod.fst <$> Model.serve (S.sessions (St := St) b f).fullOnly A {}) =
      M.run (Prod.fst <$> Model.serve (S.sessions (St := St') b' f').fullOnly A {}) := by
  have e : ∀ {T} (c g), Model.serve (S.sessions (St := T) c g).fullOnly A {} =
      Model.serve (S.sessions (St := T) (fun _ _ _ => pure (l, none)) g).fullOnly A {} := fun c g =>
    serve_unused (by
      rintro ((_ | _) | _ | ⟨j, r⟩) h
      · rfl
      · rfl
      · cases h
      · funext s
        simp only [Scheme.fullOnly, Scheme.clients]
        rcases s.sessions[j]? with _ | _ | ⟨a, st⟩ <;> rfl) hA _
  rw [e b, e b']
  refine fst_eq hM fun H τ x t => ?_
  refine serve_fst_eq x t (h := (S.sessions (St := St) (fun _ _ _ => pure (l, none)) f).fullOnly)
    (h' := (S.sessions (St := St') (fun _ _ _ => pure (l, none)) f').fullOnly)
    (S.Alike fun (_ : St) (_ : St') => False) (fun q s s' h => ?_) A ⟨rfl, .nil⟩
  exact S.alike_step (b := fun _ _ _ => pure (l, none)) (b' := fun _ _ _ => pure (l, none))
    (f := f) (f' := f') _ (fun _ _ _ c => c.elim) q h fun _ _ _ _ _ _ => .pure ⟨rfl, .none⟩
end idle

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem session_tries_le {S : Suite} {zk u₁ u₂ b n qS T' T : ℕ} (hu : S.Tries (u₁ + u₂ + 1 + u₂ + 1) b)
    (hz : 116 ≤ zk) (hb : b ≤ 116) (hb1 : 1 ≤ b) (hn : n * 2 ^ zk ≤ 2 ^ 256) (hT' : T' ≤ T)
    (t4 : qS * S.P.blindTries ≤ T) (t5 : 2 ^ 38 * qS ≤ T) :
    qS * (geo (S.failMax T' + n * (2 ^ 256)⁻¹) S.P.blindTries *
      (2 * (epsZkCl zk T' + u₂ / 2 ^ 116) + u₁ / 2 ^ 116 + 2 * (n * (2 ^ 256)⁻¹ + u₂ / 2 ^ 116)))
      ≤ qS / 2 ^ (b - 1) + 14 * T ^ 2 / 2 ^ num(digestBits) := by
  have a : (n : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ zk)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast hn
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ (2 ^ 116)⁻¹ := ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have g : geo (S.failMax T' + n * (2 ^ 256)⁻¹) S.P.blindTries
      ≤ S.tries (epsZkCl zk) (u₂ / 2 ^ 116) T' :=
    geo_mono (add_le_add le_rfl (a.trans (le_add_right (le_add_right le_rfl)))) _
  have t := hu.le hz hb (u₂ := u₂) (by omega) hT' t4 t5
  have e : epsZkCl zk T' ≤ (2 ^ 116)⁻¹ + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) := by rw [epsZkCl]; gcongr
  have h2 : (2 : ℝ≥0∞) * (2 ^ b)⁻¹ = (2 ^ (b - 1))⁻¹ := by
    obtain ⟨b, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ', ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  generalize S.tries (epsZkCl zk) (u₂ / 2 ^ 116) T' = κ at g t
  calc _ ≤ qS * (κ * (2 * ((2 ^ 116)⁻¹ + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) + u₂ / 2 ^ 116)
        + (u₁ / 2 ^ 116 + u₁ / 2 ^ 116) + 2 * ((2 ^ 116)⁻¹ + u₂ / 2 ^ 116))) := by
        gcongr
        exacts [le_self_add, a.trans z]
    _ = 2 * (qS * (κ * ((u₁ + u₂ + 1 + u₂ + 1 : ℕ) / 2 ^ 116 + (4 * T + 3 : ℕ) / 2 ^ num(digestBits)))) := by
        generalize ((4 * T + 3 : ℕ) : ℝ≥0∞) = y
        simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
        ring
    _ ≤ 2 * (qS * (2 ^ b)⁻¹ + 7 * T ^ 2 / 2 ^ num(digestBits)) := by gcongr
    _ = _ := by rw [div_eq_mul_inv (qS : ℝ≥0∞), ← h2]; simp only [div_eq_mul_inv]; ring

theorem simCore_closed (T : Setting C (proofs C.hashes c k)) {hc : c.Ok} {Good zk u₁ u₂ b w w' n}
    (h : (C.full c k).ClientHyp (hc.sim (H := C.hashes)) Good c.cp k.cv (epsZkCl zk) epsExt
      ((u₁ : ℕ) / 2 ^ 116) ((u₂ : ℕ) / 2 ^ 116) w w')
    (hz : (C.simPlus k hc).ZK (fun _ _ _ => True) c.cp (epsZkCl zk))
    (hL : C.Long (c.nCoins * 256) n) (hcl : ClaimIn T.model Good epsClaim)
    (hu : (C.full c k).Tries (u₁ + u₂ + 1 + u₂ + 1) b) (hW : ∀ x, T.W.input x = x.1)
    (hv : T.cvk = k.cv) (hb : P.blindTries = 32)
    (hn : 116 ≤ zk ∧ b ≤ 116 ∧ 1 ≤ b ∧ c.nCoins * 2 ^ zk ≤ 2 ^ 256 ∧ k.cv + 4 ≤ 2 ^ 9 ∧
      1 + P.nMain ≤ 64 ∧ 32 * c.cp ≤ 2 ^ 37 + 2 ^ 28) :
    (typed T.W (parties (shows _ c k) T.W) Good).SimCore (clientSim _ T.W Good) T.model
      (simErr (b - 1)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hn
  intro α A qH qL qS qF hA h0
  rcases Nat.eq_zero_or_pos qS with rfl | hq
  · refine Close.of_eq ?_
    rw [Scheme.withClients, Scheme.withClients, Scheme.serve_fullOnly _ h0,
      Scheme.serve_fullOnly _ h0]
    exact no_start T.pointwise (typed T.W (parties (shows _ c k) T.W) Good) (0, [])
      (b := (typed T.W (parties (shows _ c k) T.W) Good).blind)
      (f := (typed T.W (parties (shows _ c k) T.W) Good).finalize)
      (b' := (late (shows _ c k) T.W Good).blind) (f' := (late (shows _ c k) T.W Good).finalize)
      hA.start
  refine (simCore T.W Good T.pointwise (Focus.rom T.β) T.W_ok hW (shows_ok ..) (cp := c.cp)
    (fun st _ _ _ r => qbound_prove _ st _ r) T.costPk (blindHop_romT _ Good T.β)
    (sessionNear_rom hc hL (attemptNear_rom (clientHypPlus h hz)) h.short) hcl
    A qH qL qS qF hA h0).mono ?_
  dsimp only
  have hs : Final.simT qH qL qS qF = qH + 2 ^ 9 * qL + 2 ^ 38 * qS + 64 * qF := rfl
  rw [simErr]
  generalize Final.simT qH qL qS qF = t at hs
  have hc' : callsT P c.cp T.cvk qH qL qS qF + (2 ^ 38 - (2 + 2 * P.nMain + 32 * c.cp)) * qS ≤ t := by
    have : (2 + 2 * P.nMain + 32 * c.cp) * qS + (2 ^ 38 - (2 + 2 * P.nMain + 32 * c.cp)) * qS
        = 2 ^ 38 * qS := by rw [← add_mul, Nat.add_sub_cancel' (by omega)]
    have a := Nat.mul_le_mul_right qL n5
    have b := Nat.mul_le_mul_right qF n6
    rw [callsT, hv, hb]; omega
  have hm := Nat.le_mul_of_pos_right (2 ^ 38 - (2 + 2 * P.nMain + 32 * c.cp)) hq
  generalize callsT P c.cp T.cvk qH qL qS qF = m at hc'
  have s1 := tapeErr_le (C := C) (N := proofs C.hashes c k) hb.le (qH := qH) (qS := qS) (t := t)
    (by omega)
  have s2 := session_tries_le (S := C.full c k) (qS := qS) (T' := m + 1 + P.nMain + P.blindTries * c.cp)
    (T := t + 2 ^ 30) hu n1 n2 n3 n4 (by rw [hb]; omega)
    (by change qS * P.blindTries ≤ _; rw [hb]; omega) (by omega)
  have s3 : epsClaim m ≤ t / 2 ^ num(level) + 11 * t ^ 2 / 2 ^ num(digestBits) := by
    have : m + 2 ^ 9 ≤ t := by omega
    rw [epsClaim]; gcongr
  have a1 : (68 : ℝ≥0∞) * qS * t ≤ t ^ 2 := by
    exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul_right t (by omega) : 68 * qS * t ≤ t ^ 2)
  have a2 : (14 : ℝ≥0∞) * (t + 2 ^ 30 : ℕ) ^ 2 ≤ 15 * t ^ 2 := by
    have : 2 ^ 38 ≤ t := by omega
    exact_mod_cast (by nlinarith : 14 * (t + 2 ^ 30) ^ 2 ≤ 15 * t ^ 2)
  refine (add_le_add (add_le_add (s1.trans (ENNReal.div_le_div_right a1 _))
    (s2.trans (add_le_add le_rfl (ENNReal.div_le_div_right a2 _)))) s3).trans ?_
  simp only [div_eq_mul_inv, inv_two_pow num(digestBits - 5) 5 rfl]
  calc _ = qS * (2 ^ (b - 1))⁻¹ + 1 * t * (2 ^ num(level))⁻¹ + t ^ 2 * (27 * kap) := by
        simp only [kap]; ring
    _ ≤ _ := by gcongr <;> norm_num

end Leak

namespace Suites
open Final Leak Nizk

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.leak_simCore (s : SuiteId) : (typed s.setting.W (parties (shows _ s.cl s.key) s.setting.W)
    s.priv.Good).SimCore (Leak.clientSim _ s.setting.W s.priv.Good) s.setting.model
    (simErr (s.simBits - 1)) :=
  Leak.simCore_closed s.setting s.client s.zkPlus s.long s.claimIn s.simTries
    (fun _ => rfl) rfl (by cases s <;> rfl) (by cases s <;> decide +kernel)

end Suites
end Sylvanite
