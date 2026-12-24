import Graupel.Flat.Proof.Rejects.Gate
import Graupel.Flat.Proof.Rejects.Corollaries
import Graupel.Proof.Lem.Rejection
import Common.Tools.Mean
/-! # Flat Graupel: the rejection test and the key test leave the early game -/
noncomputable section
namespace Graupel.Flat.Signer.Rejecting
open Classical Function Common Common.Hop Graupel.Proof Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Cover lift_bound top_of avg_le_one keyed_le val_le_one)
open Graupel.Rejection Graupel.Lem.Rejection
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open scoped ENNReal
variable {Q β κ α : Type} {R : Q → Type} (C : Caps)

theorem serve_hosting (code : κ → Code R Inner.Ans β (Fin 8) (Fin 8 → Seed) Try Cover) (key : κ → PK) (k : κ)
    (p : Prog (Call Inner (Fin 8)) InReply α) (s) :
    p.serve (hosting C code key) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve ((code k).serve C (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (bind_map_left (m := Prog Q R) ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog Q R) ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A game of early attempts is a mean over its data. -/
theorem chance_mean (law : PMF κ) (a : κ → Answer) (G : κ → Given) (B) :
    (Game.on Inner.dist ((fun k => (G k, k, Tries.start, fun _ => none)) <$> sample law)
      (hosting C (fun k => shooting C (a k) (G k)) fun k => (G k).pk)
      fun o s => (shooting C (a s.1) (G s.1)).forges (G s.1).pk o s.2).chance B =
    (avg law fun k => fired C (a k) (G k) (B (G k))).toReal := by
  rw [chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => congrArg (lazy _ · _ true) ?_)))
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..)
theorem fired_le (a G p) : fired C a G p ≤ 1 := PMF.coe_le_one _ _

/-! ## One key -/
theorem hidden_fired (s G p) : (hiddenAttempts C.blocks C.tries (roundedGamma (gammaCentre s)) (Rejection.real s)).chance
    (fun _ => environment C G p) = (avg (roundedGamma (gammaCentre s)) fun Γ => fired C (Rejection.real s Γ) G p).toReal :=
  (hidden_chance ..).trans (congrArg _ (congrArg _ (funext fun _ => (fired_eq ..).symm)))
theorem flags_fired (law G p) : (flags valueDistribution acceptRate law C.tries).chance
    (simulator C.blocks C.tries fun _ => environment C G p) =
    (avg law fun r => fired C (simulated valueDistribution acceptRate r) G p).toReal := by
  rw [← value_eq, ← rate_eq, flags_eq]
  refine (Sign.flags_eq C certified _ _).trans (congrArg _ (congrArg _ (funext fun r => ?_)))
  have top {σ : Type} (h : (x : Rejection.Call) → σ → PMF (x.Reply × σ)) (s) :
      val h (fun b _ => indB b) (environment C G p) s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one (fun b _ => ind_le b) _ _)
  have e := (attempts_chance C.blocks C.tries (simulated certified.P0 certified.g r) fun _ => environment C G p).symm.trans
    ((congrArg (Game.chance · _) (attempts_eq C.blocks C.tries C.bits _)).trans (Sign.completes_eq C certified (certified.mock r) _))
  rw [ENNReal.toReal_eq_toReal_iff' (top _ _) (top _ _)] at e
  rw [fired_eq]
  refine Eq.trans ?_ e.symm
  rw [Sign.flagged, simulator, serveFlags_eq C.blocks C.tries C.bits, Sign.val_map]
  rfl
theorem one_key (z : Sized C) {s} (hs : s ∈ testedKey.support) (G p) :
    avg (roundedGamma (gammaCentre s)) (fun Γ => fired C (Rejection.real s Γ) G p) ≤
      .ofReal (2 ^ (0.115 : ℝ) * (2 ^ (0.0001 : ℝ)) ^ (449 / 450 : ℝ)) *
        avg (gridGaussian C.bits) (fun r => fired C (simulated valueDistribution acceptRate r) G p) ^ (449 / 450 : ℝ) +
      .ofReal (2 ^ (-136.7 : ℝ)) := by
  obtain ⟨-, -, count, -, -, free⟩ := claim
  have h := free C.blocks C.tries C.bits z.tries (by rw [z.bits]; norm_num) s hs fun _ => environment C G p
  rw [hidden_fired, flags_fired, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← mul_assoc] at h
  refine (lift_bound (top_of fun _ => fired_le ..) (top_of fun _ => fired_le ..) (by positivity) (by positivity)
    (by norm_num)).1 (h.trans (add_le_add ?_ (count _ _ z.tries).2))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (count _ _ z.tries).1 (by positivity)) (by positivity)

/-! ## All keys -/
/-- The public data with its key, for keys from p. -/
def keys (p : PMF Pair) : PMF (Given × Pair) := (unif (Key × Mat × WMatrix × ZMatrix)).bind fun x =>
  p.map fun s => (⟨x.1, x.2.1, Common.image x.2.1 s, x.2.2.1, x.2.2.2⟩, s)
theorem keys_mem {p k} (h : k ∈ (keys p).support) : k.2 ∈ p.support := by
  simp only [keys, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨_, -, s, hs, rfl⟩ := h
  exact hs
theorem keys_le (f) : avg (keys testedKey) f ≤ .ofReal keyTestRate⁻¹ * avg (keys Stock.key) f := by
  simp only [keys, avg_bind', Hops.Core.avg_map, ← avg_mul]
  exact avg_le_avg fun x _ => (avg_le_of_le keyed_le _).trans_eq (avg_mul ..).symm
theorem avg_plains (F) : avg (plains C) F = avg (keys Stock.key) fun k => avg (gridGaussian C.bits) fun r => F (k.1, r) := by
  simp only [plains, keys, avg_bind', Hops.Core.avg_map]
theorem avg_holders (F) : avg holders F = avg (keys testedKey) fun k =>
    avg (roundedGamma (gammaCentre k.2)) fun Γ => avg Lock.secrets fun g => F ⟨k.1, k.2, Γ, g⟩ := by
  let e : ZMatrix × Key × Mat × WMatrix ≃ Key × Mat × WMatrix × ZMatrix :=
    ⟨fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1), fun x => (x.2.2.2, x.1, x.2.1, x.2.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [keys, ← unif_map_equiv e, unif_prod]
  simp only [holders, holder, avg_bind', Hops.Core.avg_map]
  rfl
end Rejecting
open Common Common.Hop Rejecting Graupel.Rejection Graupel.Proof
open Graupel.Proof.Sign (lift_bound top_of avg_le_one)
open Graupel.Proof.Hops.Core (avg_mul avg_add)

theorem rejects : Rejects := fun C B z => by
  have rate : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  rw [early, tried, chance_mean C holders (fun k => Rejection.real k.s k.Γ) (·.toGiven), plain,
    chance_mean C (plains C) (fun k => simulated valueDistribution acceptRate k.2) (·.1), avg_holders, avg_plains,
    div_eq_mul_inv, mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, ← ENNReal.toReal_ofReal rate,
    ← ENNReal.toReal_mul, lift_bound (top_of fun _ => avg_le_one fun _ => avg_le_one fun _ => fired_le ..)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (top_of fun _ => avg_le_one fun _ => fired_le ..)) (by positivity)
      (by positivity) (by norm_num)]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right ((Moment.jensen _ _ (by norm_num) (by norm_num)).trans
    (ENNReal.rpow_le_rpow (keys_le _) (by norm_num))) _) _)
  rw [← avg_mul, ← avg_const (keys testedKey) (.ofReal (2 ^ (-136.7 : ℝ))), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  simp only [avg_const]
  exact one_key C z (keys_mem hk) ..
end Graupel.Flat.Signer
