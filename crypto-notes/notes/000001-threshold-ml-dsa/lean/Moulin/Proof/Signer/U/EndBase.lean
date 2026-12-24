import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.U.Spec
open Common.Hop
noncomputable section
namespace Moulin.Proof.Firm.End
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss.Core (muOf highOf)
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {H : Bytes → Prog Z V Out}

theorem eval_recompute (k m y) : Hop.eval g (recompute H k m y) =
    (muOf (fun x => Hop.eval g (H x)) k m, highOf (fun x => Hop.eval g (H x)) k y, sampleInBall (Hop.eval g (H y.ct))) := by
  simp only [recompute, digest, eval_bind, eval_pure]; rfl
theorem eval_verify (k m y) : Hop.eval g (verify H k m y) = (size (centred y.z) < 524288 - 196 ∧ y.ct = take 48 (Hop.eval g (H
    (muOf (fun x => Hop.eval g (H x)) k m ++ w1Encode (highOf (fun x => Hop.eval g (H x)) k y))))) := by
  simp only [verify, eval_bind, eval_pure, eval_recompute]
theorem point_some {k m y p} (e : Hop.eval g (point H k m y) = some p) : size (centred y.z) < 524288 - 196 ∧
    y.ct = take 48 (Hop.eval g (H p)) ∧ p = muOf (fun x => Hop.eval g (H x)) k m ++ w1Encode (highOf (fun x => Hop.eval g (H x)) k y) := by
  simp only [point, eval_bind, eval_pure, eval_verify, eval_recompute] at e
  split_ifs at e with ok
  cases e; exact ⟨ok.1, ok.2, rfl⟩
theorem spots_some {k f y} (e : Hop.eval g (spots H k f) = some y) : Hop.eval g (point H k f.1 f.2.1) = some y.1 ∧
    (y.2 → f.2.1 ≠ f.2.2 ∧ Hop.eval g (point H k f.1 f.2.2) = some y.1) := by
  simp only [spots, eval_bind, eval_pure, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨p, a, p', b, rfl⟩ := e
  exact ⟨a, fun h => ⟨(of_decide_eq_true h).1, (of_decide_eq_true h).2 ▸ b⟩⟩
theorem noDraw_digest (h : ∀ x, NoDraw (H x)) (k m) : NoDraw (digest H k m) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_recompute (h : ∀ x, NoDraw (H x)) (k m y) : NoDraw (recompute H k m y) :=
  noDraw_bind (noDraw_digest h k m) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_point (h : ∀ x, NoDraw (H x)) (k m y) : NoDraw (point H k m y) :=
  noDraw_bind (noDraw_bind (noDraw_recompute h k m y) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_recompute h k m y) fun _ => trivial
theorem noDraw_spots (h : ∀ x, NoDraw (H x)) (k) (o : Option Two') : NoDraw (o.elim (pure none) (spots H k)) := by
  cases o
  · trivial
  · exact noDraw_bind (noDraw_point h ..) fun _ => noDraw_bind (noDraw_point h ..) fun _ => trivial
theorem w1_inj {w w' : Vec 6 (ZMod 16)} (h : w1Encode w = w1Encode w') : w = w' :=
  funext fun i => ZMod.val_injective 16 (congrFun
    (bitPack_inj (b := 4) (by norm_num) (fun _ => ZMod.val_lt _) (fun _ => ZMod.val_lt _) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))) i)
theorem reply_keeps (code) (x : Ask) (s : State) : Leaves (fun y => y.2.A = s.A ∧ y.2.T = s.T) (reply code x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | opens cls rho =>
    change (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s)).2.A = s.A ∧
      (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s)).2.T = s.T
    split_ifs <;> exact ⟨rfl, rfl⟩
  | use u =>
    simp only [reply]
    split
    · exact leaves_map _ fun a => by cases a <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
end Moulin.Proof.Firm.End
