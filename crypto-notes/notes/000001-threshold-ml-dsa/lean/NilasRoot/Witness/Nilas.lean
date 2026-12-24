import NilasRoot.Proof.Nilas
import NilasRoot.Witness.Main
/-! # The approver's tests can pass at Nilas's own forms, and the key in an approval has force -/
noncomputable section
namespace NilasRoot.Toy
open Classical Function Common

/-- An identity scheme that accepts every vouch. -/
abbrev lax : SigScheme Bytes fun _ => Out := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
/-- A root with two keys that lists what it signed. If it is `mixed`, a signature under one key is valid under both. -/
abbrev twoKeys (mixed : Prop) : Root (sharedH.sum noOracles) where
  I := Unit
  Q := Bool × Bytes
  σ := List (Bool × Bytes)
  R _ := Unit
  first := pure ((), [])
  host x s := pure ((), x :: s)
  Key := Bool
  names := some
  took _ _ := true
  Witness := Unit
  valid k m _ s := pure ((k, m) ∈ s ∨ mixed ∧ (!k, m) ∈ s)
  enough _ _ l := l ≠ []
variable (P : Nilas.Params) (mixed : Prop)
abbrev under := nilasUnder P lax 0 noOracles (twoKeys mixed) fun _ _ _ => True
def cert : Vouched lax := ⟨⟨2, 2, 0, [(), ()]⟩, [1, 2], 0, 0, ⟨0, 0, []⟩, [(), ()]⟩
def string (d : Dig) : Bytes := formatted certContext (Fields.bytes ⟨d, 0, 0, ⟨0, 0, []⟩, by decide⟩)
/-- Hashes the list, has the string approved under the key `true`, and shows it under the key `k`. -/
def asks (k : Bool) : (under P mixed).game.Adversary (Output (under P mixed) × Vouched lax) := fun _ =>
  .ask (.inl (.inr (.inr ⟨.list cert.L, nofun⟩))) fun d => .ask (.inr (.approve (true, string d) cert)) fun _ =>
    .ret (⟨k, string d, (), ⟨0, 0, [], [], []⟩⟩, cert)
/-- A certificate at threshold 2 passes the approver and the verifier, and is no win. Shown under the root's other key, it
is a win. -/
def AtNilas : Prop := ∀ P : Nilas.Params, P.T = 2 →
  (under P False).game.adv (fun o => accepted Certified o.1) (asks P False true) = 1 ∧
  (under P False).broken (asks P False true) = 0 ∧ (under P True).broken (asks P True false) = 1

theorem atNilas : AtNilas := by
  intro P h
  have r (mixed d) : (under P mixed).read (string d) = some ⟨d, 0, 0, ⟨0, 0, []⟩, by decide⟩ :=
    (plainFormat _ _ _ _ (nilasLeaf P lax 0) _ _ _ bytes_injective (noDraw_check P lax fun _ _ _ => trivial)).parses (true, []) _ _ rfl
  have ok : (⟨2, 2, 0, [(), ()]⟩ : Nilas.Committee Unit).Ok := by unfold Nilas.Committee.Ok; decide
  have e (d) : formatted certContext (Fields.bytes ⟨d, 0, 0, ⟨0, 0, []⟩, by decide⟩) = string d := rfl
  replace r := r True
  dsimp only at r
  refine ⟨?_, ?_, ?_⟩
  all_goals simp [-PMF.bind_apply, Join.broken, Challenger.adv, pr_of, asks, Challenger.answer, desk, approves, both, onRoot, onLeaf, accepted,
    Certified, Root.asked, Forged, Pass.For, Ladder.bind_def, Ladder.map_def, Ladder.pure_def, call, sample, Prog.bind, Prog.serve, Prog.via, lazy, start,
    each, testVouches, testSigned, h, ok, r, place, ownCall, Nilas.G, Nilas.onH, cert, e, Nilas.Committee.key, List.mapM_cons]
end NilasRoot.Toy
