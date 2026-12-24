import Graupel.Proof.Top.LiveStep
/-! # Graupel: an honest party sends its shares in the last two rounds -/
noncomputable section
namespace Graupel.Pins
open Common Graupel.Control Graupel.Live
variable {E : Evaluator} (F : Primitives E) (g : (z : Oracle) → z.Ans) (s : State E) (r : ℕ) (t : Task) (rid view : Digest)

/-- On openers that fit the commitments, the party sends its share of `v` for each kept attempt that has a challenge. -/
theorem values_sent (μ x kept) (o : Attempt → ByParty Opener) (run : s.run r = .opened t rid view μ x kept) (alive : s.Alive rid)
    (ok : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a s.secrets.id = some v.opener)
    (fit : ∀ a, (kept a).isSome → ∀ j ∈ t.signers, (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1) :
    Sure (answers F g s.secrets.keys) (step s r (.openers o)) fun y => ∃ v, y.1 = .valueShares v ∧ ∀ a k c, kept a = some k →
      chosen g s.secrets.table.A μ t.signers rid x o a = some c → v a = some (valueOf F s.secrets t.signers (F.hash (.openers view o)) a (k, c)) :=
  (step_values run alive ok fit).mono fun _ e => ⟨_, congrArg Prod.fst e, fun a k c hk hc => by simp [hk, hc]⟩
/-- On reported values for the live attempts, the party sends its lock and its masked share of `z` for each of them. -/
theorem responses_sent (live) (v : ByAttempt (Fin P4)) (run : s.run r = .told t rid view live) (alive : s.Alive rid)
    (ok : On (fun a => (live a).isSome) v) :
    Sure (answers F g s.secrets.keys) (step s r (.values v)) fun y => ∃ z, y.1 = .responseShares z ∧ ∀ a k w, live a = some k → v a = some w →
      z a = some (responseOf F g s.secrets t.signers rid (F.hash (.values view v)) a (k, w)) :=
  (step_responses run alive ok).mono fun _ e => ⟨_, e, fun a k w hk hw => by simp [hk, hw]⟩
end Graupel.Pins
