import Sylvanite.Spec.Lemmas.Math.Leak.Results
import Sylvanite.Spec.Leak.Simulator
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Protocol.Bytes.Seeds
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! Query costs of the steps of the parties with leakage, most carried over from the parties of Spec/WireGames. -/
namespace Sylvanite
open Sylvanite.Comp hiding pure bind

theorem Comp.Cost.of_mapped {Q R} {α β : Type} {w : Q → ℕ} {f : α → β} {c : Comp Q R α} {n : ℕ}
    (h : (f <$> c).Cost w n) : c.Cost w n := by
  induction c generalizing n with
  | pure a => exact .pure _ _
  | query q k ih =>
    obtain ⟨h1, h2⟩ := Cost.of_query (k := fun r => f <$> k r) h
    exact Cost.query' (fun r => ih r (h2 r)) (by omega)
  | sample p k ih => exact .sample _ _ _ fun b => ih b (Cost.of_sample (k := fun r => f <$> k r) h b)

theorem Comp.Det.of_mapped {Q R} {α β : Type} {f : α → β} {c : Comp Q R α}
    (h : (f <$> c).Det) : c.Det := by
  induction c with
  | pure a => exact .pure _
  | query q k ih =>
    have h : (Comp.query q fun r => f <$> k r).Det := h
    cases h with | query _ _ h => exact .query _ _ fun r => ih r (h r)
  | sample p k ih =>
    have h : (Comp.sample p fun r => f <$> k r).Det := h
    cases h

namespace Leak
open Suite Seeding Final
open Function (partialInv)

section first
variable {Q : Type} {R : Q → Type} {T α : Type} (c : T → Comp Q R (Words × Option α))

theorem cost_firstL {w : Q → ℕ} {n : ℕ} (h : ∀ t, (c t).Cost w n) (ts : List T) :
    (firstL c ts).Cost w (ts.length * n) := by
  induction ts with
  | nil => exact .pure _ _
  | cons t ts ih =>
    refine (h t).bind' (m := ts.length * n) (fun ⟨l, o⟩ => ?_) (by simp [add_mul, add_comm])
    cases o
    · exact ih.map _
    · exact .pure _ _

end first

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} (hL : L.Ok)
  (W : (C.suite N).Codec)

/-! ### Queries -/

theorem keyGenOn_seed (ts) : (keyGenOn L ts).Cost (C.seeding N).wSeed 0 := cost_lift_seed _

section costs
variable {n : ℕ}
include hL
theorem cost_keyAttempt {w t} (h : ((C.seeding N).keyAttempt t).Cost w n) :
    (keyAttempt L t).Cost w n := Cost.of_mapped (snd_keyAttempt hL t ▸ h)
theorem cost_keyGen {w s} (h : ((C.seeding N).keyGen s).Cost w n) : (keyGen L s).Cost w n :=
  Cost.of_mapped (snd_keyGen hL s ▸ h)
theorem cost_blind {w ck t xs r} (h : ((C.seeding N).wBlind W ck t xs r).Cost w n) :
    (blind L W ck t xs r).Cost w n := Cost.of_mapped (count_blind hL W ck t xs r ▸ h)
theorem cost_attempt {w ck tag h xs t} (hp : ∀ st K wit y r, (N.proveCl st K wit y r).Cost w n) :
    (attempt L ck tag h xs t).Cost w n := by
  unfold attempt
  split
  · dsimp only; split
    · refine (Cost.of_mapped (hL.cl .. ▸ hp ..)).bind (m := 0) fun o => ?_
      split <;> exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _
theorem cost_dummyBlind {w : (C.suite N).Q → ℕ} {a ck tag} (ha : w (.inl (.ht ck.kid tag)) ≤ a)
    (hp : ∀ st K wit y r, (N.proveCl st K wit y r).Cost (fun q => w (.inr (.inl q))) n) :
    (dummyBlind L ck tag).Cost w (a + P.blindTries * n) := by
  refine ((Cost.ask _).mono ha).bind fun raw => ?_
  split
  · refine Cost.sample _ _ _ fun ts => ?_
    refine Cost.bind (c := liftCl (S := C.suite N) _) (n := P.blindTries * n) (m := 0) ?_
      fun _ => .pure _ _
    refine Cost.subst (w := fun q => w (.inr (.inl q))) (fun q => Cost.ask _) ?_
    exact (cost_firstL _ (fun t => (cost_attempt hL hp).map _) _).mono (by simp)
  · exact .pure _ _

section
variable {w : (C.seeding N).Q → ℕ} {a : ℕ}
theorem cost_keyGenLoad {s} (ha : ∀ ρ, w (.inl (.inl (.expA ρ))) ≤ a)
    (h : ((C.seeding N).keyGen s).Cost w n) : (keyGenLoad L s).Cost w (n + a) := by
  refine (cost_keyGen hL h).bind fun g => ?_
  split
  · exact Cost.map (Cost.map ((Cost.ask _).mono (ha _)) _) _
  · exact .pure _ _

theorem cost_upkeep {k sk} (ha : ∀ ρ, w (.inl (.inl (.expA ρ))) ≤ a)
    (h : ∀ s, ((C.seeding N).keyGen s).Cost w n) : (upkeep L k sk).Cost w (a + n) := by
  refine Cost.bind (Cost.map ((Cost.ask _).mono (ha _)) _) fun l => ?_
  split
  · exact (cost_keyGen hL (h _)).bind (m := 0) fun _ => .pure _ _
  · exact .pure _ _

omit hL
theorem cost_evaluate {k t x} (ha : ∀ q, w (.inl (.inl q)) ≤ a) :
    (evaluate W k t x).Cost w (3 * a) := by
  unfold evaluate
  split
  · simp only [Seeding.lift, subst_bind]
    refine Cost.bind' (n := a) (m := 2 * a) ((Cost.ask _).mono (ha _)) (fun raw => ?_) (by omega)
    split
    · split
      · simp only [subst_bind]
        refine Cost.bind' (n := a) (m := a) ((Cost.ask _).mono (ha _)) (fun r => ?_) (by omega)
        split_ifs
        exacts [.pure _ _, .pure _ _, Cost.map ((Cost.ask _).mono (ha _)) _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem cost_verify {k t x y} (ha : ∀ kid tag, w (.inl (.inl (.ht kid tag))) ≤ a)
    (h : ((C.seeding N).wPrf W k.kid k.coins.k t x).Cost w n) :
    (verify W k t x y).Cost w (a + n) := by
  unfold verify
  split
  · refine Cost.bind ((Cost.ask _).mono (ha _ _)) fun raw => ?_
    split
    · exact h.bind (m := 0) fun _ => .pure _ _
    · exact .pure _ _
  · exact .pure _ _
end
end costs

end Leak
end Sylvanite
