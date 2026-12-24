import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPath
import Refine.MoulinMajorityFull.Proof.ValuesSig
open Moulin.Engine MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {X : Tables}

theorem wpR_holding (r : Report) {d : Hosts G} {P : Option Bytes → Hosts G → Prop} :
    WpR X (holding r) d P ↔ P (some (X.holding r.write)) (d.saw [encode (label "holds" :: [r.write])]) := by
  unfold holding; rw [wpR_map, wpR_hashed]; rfl

theorem wpR_certified (f : File) {d : Hosts G} {P : Option Bool → Hosts G → Prop} :
    WpR X (certified f) d P ↔ P (some (decide (Certifies X f.1 f.2))) (d.saw [encode (label "holds" :: [f.1.write])]) := by
  simp only [certified, verify, recompute, digest, wpR_bind, wpR_holding, wpR_pure]
  repeat (rw [wpR_ora]; simp only [wpR_pure])
  refine iff_of_eq (congrArg (fun b => P (some b) _) (decide_eq_decide.2 ?_))
  exact and_congr_right fun _ => (verifies_iff X _ _ _).symm

def keyLog (X : Tables) (r : Report) : List Bytes :=
  let img := pack [(true, 1536)] (ofQ (nth (Mat.app (X.ora (.a r.rho)) fun n => (ofQ (nth r.t) n).2)))
  [encode [label "key", List.ofFn r.rho, pack [(true, 1536)] (ofQ (nth r.t)),
    List.ofFn (X.call (.hash (encode [label "image", img])))], encode [label "image", img]]

theorem wpR_keyHash (r : Report) {d : Hosts G} {P : Option Bytes → Hosts G → Prop} :
    WpR X r.keyHash d P ↔ P (some (X.keyHash r.rho r.t)) (d.saw (keyLog X r)) := by
  simp only [Report.keyHash, wpR_bind]
  rw [wpR_ora]; simp only [wpR_bind]
  rw [wpR_hashed]; simp only []
  rw [wpR_hashed]
  rfl

theorem wpR_ownKeyShare (k : Kit G) (h : Party G) (r : Report) {d : Hosts G}
    {P : Option (Party G × Report) → Hosts G → Prop} :
    WpR X (ownRecord k h r) d P ↔ match Hosts.read k d h r.committee with
      | none => P none d
      | some e => let d₁ := (d.saw (keyLog X e.2)).saw (keyLog X r)
        ((r.Reads ∧ e.2.name = r.name ∧ e.2.origin = r.origin ∧ X.keyHash e.2.rho e.2.t = X.keyHash r.rho r.t) → P (some e) d₁) ∧
        (¬ (r.Reads ∧ e.2.name = r.name ∧ e.2.origin = r.origin ∧ X.keyHash e.2.rho e.2.t = X.keyHash r.rho r.t) → P none d₁) := by
  unfold ownRecord
  rw [wpR_bind, wpR_get]
  cases he : Hosts.read k d h r.committee with
  | none => simp only [he]; rw [wpR_failure]
  | some e =>
    simp only [he]
    rw [wpR_bind, wpR_keyHash]; simp only []
    rw [wpR_bind, wpR_keyHash]; simp only []
    rw [wpR_bind, wpR_need]
    simp only [wpR_pure]
end Refine.MoulinMajorityFull
