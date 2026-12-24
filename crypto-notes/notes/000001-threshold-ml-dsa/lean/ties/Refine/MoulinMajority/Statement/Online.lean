import Refine.MoulinMajority.Statement.Agree
import Rust.MoulinMajority.Funs.Sign
open Common MoulinMajority
/-! # The claims on the online phase -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {σ β τ : Type} (X : Tables)

/-- The attempts that a request names leave the batch. -/
def spent (p : ReadyBatch) (request : Bytes) : ReadyBatch := let ts := (((decodeParts request).getD []).getD 1 []).tail.map (·.val)
  { p with image := fun τ => if τ ∈ ts then none else p.image τ }
/-- The online phase on a ready batch, which Ready reads as the state, points and attempts that its session left. -/
structure Online (Ready : sign.Batch → Here G → OutputShares → ReadyBatch → Prop)
    (At : Here G → OutputShares → ReadyBatch → sign.Signing → Stage G (Last Bool) → Prop) : Prop where
  left : letI := X.ext; ∀ b H keep p, Ready b H keep p →
    sign.Batch.left b ⦃ r => nats r.val = (List.range H.l.task.attempts).filter (p.image · ≠ none) ⦄
  request : letI := X.ext; ∀ b H keep p (ts m : Slice U8), Ready b H keep p → ts.val.length < 256 → m.val.length < 2 ^ 60 →
    sign.Batch.request b ts m (.from [] (by simp)) ⦃ r => bytes r.val = encode [H.l.sid, counted (nats ts.val), bytes m.val] ⦄
  /-- The caller names the message that it agrees to sign, which does not start with 255. A refused request changes nothing. -/
  sign : letI := X.ext; ∀ b H keep p (request m : Slice U8) l, Ready b H keep p → Given none 3 [] l → request.val.length < 2 ^ 60 → m.val.length < 2 ^ 60 →
    sign.Batch.sign b request m ⦃ r =>
      if ((decodeParts (bytes request.val)).getD []).getD 2 [] = bytes m.val ∧ (bytes m.val).take 1 ≠ [255] then
        Starts (At H keep p) (next X ((onlineRun X.K keep p (bytes request.val)).run H).run l) r.1 ∧
        (if r.1 matches .Ok _ then Ready r.2 H keep (spent p (bytes request.val)) else r.2 = b)
      else r = (.Err .Task, b) ⦄
  /-- The rounds read the batch, from which later requests may have taken attempts. -/
  rounds : letI := X.ext; ∀ b H keep p p', Ready b H keep p' → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey →
    Rounds X none (At H keep p) (fun _ _ => False) (fun _ m e _ => e = .last m ∨ e = .done false ∧ m = [])
      fun s y _ => moulin_majority.sign.Signing.round s b y
  /-- A batch of another session, or of another place in it, is refused. -/
  other : letI := X.ext; ∀ b H keep p b' H' keep' p' s k y, Ready b H keep p → Ready b' H' keep' p' → At H keep p s k →
    H'.l.sid ≠ H.l.sid ∨ H'.l.task.partyList.idxOf H'.l.party ≠ H.l.task.partyList.idxOf H.l.party → moulin_majority.sign.Signing.round s b' y ⦃ r => r = (.Err .Task, s) ⦄

end Refine.Moulin
