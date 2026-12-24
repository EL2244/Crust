import Sylvanite.Proof.Math.Final.Closed
import Sylvanite.Proof.Math.Cost.Quiet
/-! The statistical part of the server claims: each is bounded by the success of one forger. -/
open ENNReal
namespace Sylvanite.Final.ServerHyp
open Model Scheme Bridge
variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Leak Q : Type} {R : Q → Type}
  [DecidableEq (Bytes ⊕ Q)] [∀ q, Fintype (SumR (RB Bytes Block) R q)]
  [∀ q, Nonempty (SumR (RB Bytes Block) R q)]
  {ι : ∀ q : Bytes ⊕ Q, Comp Bytes (RB Bytes Block) (SumR (RB Bytes Block) R q)}
  {S : Scheme (Bytes ⊕ Q) (SumR (RB Bytes Block) R) Leak} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {nrm C base k ok twin εS} (h : ServerHyp (Z := Z) ι S L X E nrm C base k ok twin εS)
include h

theorem prf_stat {A : (Rom.via ι).Adv Srv (Srv.Ans Leak) Bool} {qH u qU qE qF qV qS qN T}
    (a : Avoids A twin) (b : SrvBound A qH u qU qE qF qV qS qN)
    (hT : qH + 3 * 2 ^ 41 * (u + qU) + 3 * 2 ^ 10 * qE + 10 * (qF + qV) + 2 ^ 40 * qS + 2 ^ 9 * qN
      + 2 ^ 11 ≤ T) :
    S.poprfAdv (S.simulator L X) A ≤
      S.fresh.omuAdv (S.forger L X E u A) + 10 * tau T + k.client qS T := by
  have n1 := Nat.mul_le_mul_right qS h.nOut
  have n2 := Nat.mul_le_mul_right qN h.nOut
  have s := h.sim (qH + ((1 + 2 ^ 41) * u + 2 ^ 41 * qU + 2 ^ 10 * (qE + qS) + 4 * (qF + qV))) qS qS
    (qS + qN) T (by omega)
  have z := zero_tau (a := qH + (2 ^ 41 * (u + qU) + 2 ^ 10 * qE + 4 * (qF + qV) +
      (2 ^ 9 + 2 ^ 38 + 2 ^ 10 + 32 + S.nOut * 4) * qS + (32 + S.nOut * 4) * qN)) (u := u)
    (n := qF + qV + S.nOut * qS) (T := T) (by simp only [add_mul, mul_right_comm S.nOut 4]; omega)
  have e1 := kdf_tau (a := qH) (u := u) (T := T) (by omega)
  have e2 := clash_tau (u := u) (T := T) (by omega)
  have e3 := lin_tau (a := qH) (T := T) (by omega)
  refine (poprf_le h.step h.cores a b).trans ?_
  rw [statErr]
  refine (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add e1 s) z)
    (mul_le_mul_right e2 2)) e3)).trans_eq ?_
  ring

variable {n : Count} {T : ℕ}

theorem omu_stat {A : Rom.Adv Srv (Srv.Ans Leak) Forgery} (a : AtServers A n) (hT : n.work ≤ T) :
    (S.lower ι).omuAdv A ≤ (S.fresh.lower ι).omuAdv A + tau T := by
  have b := bound_typed ι a.bound
  rw [Count.work] at hT
  have := (h.cores.kdf (S.omu (typedAdv ι A)) _ _ (S.omu_hashes b.hash)
    (S.omu_calls (fun _ _ _ _ => rfl) b.key) (· = true)).1
  rw [pr_true_eq, pr_true_eq] at this
  rw [omuAdv_up S h.up, omuAdv_up S.fresh h.up]
  exact this.trans (add_le_add le_rfl (kdf_tau (by omega)))

theorem poprf_stat {A} (a : AtServers A n) (hu : 0 < n.key) (hT : n.work ≤ T) :
    (S.lower ι).poprfAdv ((S.lower ι).simulator (L.left ι) (X.lower ι) (M := Rom)) A ≤
      S.fresh.omuAdv (S.forger L X E n.key (typedAdv ι A)) + 10 * tau T + k.client n.session T := by
  rw [Count.work] at hT
  exact h.poprf_eq A ▸ h.prf_stat (h.avoids A) (bound_typed ι a.bound) (by omega)

theorem omuAll_stat {A} (a : AtServers A n) (hu : 0 < n.key) (hT : n.work ≤ T) : (S.lower ι).omuAdv A ≤
    S.fresh.omuAdv (S.forger L X E n.key (typedAdv ι ((S.lower ι).omu A))) + 11 * tau T +
      k.client n.session T := by
  rw [Count.work] at hT
  have b := a.bound
  have c : ∀ {w m}, (∀ i t x y, w (.check i t x y) = 0) → Calls A w m →
    Calls ((S.lower ι).omu A) w m := fun x y => (S.lower ι).omu_calls x y
  have b' : SrvBound ((S.lower ι).omu A) n.hash n.key n.upkeep n.eval n.value
      (n.check + (n.eval * S.nOut + 1)) n.session n.close :=
    ⟨(S.lower ι).omu_hashes b.hash, c (fun _ _ _ _ => rfl) b.key, c (fun _ _ _ _ => rfl) b.upkeep,
      c (fun _ _ _ _ => rfl) b.eval, c (fun _ _ _ _ => rfl) b.value,
      (S.lower ι).omu_checks b.check b.eval, c (fun _ _ _ _ => rfl) b.session,
      c (fun _ _ _ _ => rfl) b.finish⟩
  have n1 := Nat.mul_le_mul_left n.eval h.nOut
  have d := h.prf_stat (T := T) (h.avoids _) (bound_typed ι b') (by omega)
  have e := lin_tau (a := n.check + 1) (T := T) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at e
  rw [← h.poprf_eq] at d
  exact ((S.lower ι).omu_le_poprf _ h.out b.check).trans ((add_le_add d e).trans_eq (by ring))

theorem password_stat (g p) {A : Rom.Adv Pw (Pw.Ans Leak) Bytes} (a : Within A Pw.srvCalls Pw.cliCalls n) (hu : 0 < n.key)
    (hT : n.work ≤ T) :
    (S.lower ι).pwAdv g p A ≤ p + (S.fresh.omuAdv
      (S.forger L X E n.key (rewrite nrm (pwPrf X g p (typedAdv ι A)))) + 10 * tau T) +
      k.client n.session T + k.client n.start T := by
  have b : PwBound (typedAdv ι A) n.hash n.key n.upkeep n.eval n.value n.check n.session n.close
      n.load n.start n.finish := by
    refine ⟨hashes_typed ι a.hash, .upA (a.key.mono_weight ?_), .upA (a.upkeep.mono_weight ?_),
      .upA (a.eval.mono_weight ?_), .upA (a.value.mono_weight ?_), .upA (a.check.mono_weight ?_),
      .upA (a.session.mono_weight ?_), .upA (a.close.mono_weight ?_), .upA (a.load.mono_weight ?_),
      .upA (a.start.mono_weight ?_), .upA (a.finish.mono_weight ?_)⟩ <;>
    intro q <;> cases q <;> exact le_rfl
  rw [Count.work] at hT
  have c := h.prf_stat (T := T) (rewrite_avoids nrm h.nrm_avoids _)
    ((pwPrf_bound h.cores.costs b g p).rewrite h.nrm_cost) (by omega)
  rw [← poprfAdv_after h.step.avg _ h.nrm_gives] at c
  rw [pwAdv_up S h.up, add_assoc p]
  exact (pw_le X _ h.step.avg g p _).trans (add_le_add (add_le_add le_rfl c)
    (h.simAll _ _ _ _ _ T (pwEnv_bound h.cores.costs b g p) (by omega)))

end Sylvanite.Final.ServerHyp
