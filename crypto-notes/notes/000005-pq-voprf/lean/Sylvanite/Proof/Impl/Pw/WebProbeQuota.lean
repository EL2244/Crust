import Sylvanite.Spec.Code.Pw.WebProbeQuota
import Sylvanite.Proof.Math.Passwords.LimitKit
/-! An entry that has refilled counts as none, so the layer is the same in both worlds and part of the adversary. -/
namespace Sylvanite.Pw.Probe
open Final Harden Web

theorem spendEntry_refilled (r : Rate × Rate) (g : Gate) (t : ℕ × ℕ) {e} (h : live e g.now = false) :
    spendEntry r g (max t.1 e.1, max t.2 e.2) = spendEntry r g t := by
  have h : max e.1 e.2 ≤ g.now := by simpa [live] using h
  have a : max (max t.1 e.1) g.now = max t.1 g.now := by omega
  have b : max (max t.2 e.2) g.now = max t.2 g.now := by omega
  have c : live (max t.1 e.1, max t.2 e.2) g.now = live t g.now := by
    simp only [live, decide_eq_decide]; omega
  have d : charge r (max t.1 e.1, max t.2 e.2) g.units g.now = charge r t g.units g.now := by
    unfold charge Rate.charge; rw [a, b]
  rw [spendEntry, d, c, spendEntry]

theorem quota_same {X} (r) : quota (X := X) r true true = quota r true false := by
  unfold quota
  congr 1
  funext ⟨g, q⟩ m
  rcases q with ⟨c, d, _ | _ | ⟨j, y⟩ | _ | _⟩ | _ <;> try rfl
  dsimp only
  congr 1
  funext ⟨a, k⟩
  dsimp only
  cases h : live (a.elim (0, 0) m.left) g.now
  · simp only [Bool.false_eq_true, if_false, if_true, spendEntry_refilled r g _ h]
  · rfl

theorem quota_cost {X} (r w b) (n q) (m : Meter) : ((quota (X := X) r w b).step q m).Cost (fun _ => n) n := by
  obtain ⟨g, ⟨c, d, _ | _ | ⟨j, y⟩ | _ | _⟩ | _⟩ := q <;> simp only [quota] <;> try exact (Comp.Cost.ask _).map _
  cases m.sent[j]? with
  | none => exact .pure ..
  | some x =>
    rw [Option.elim_some]
    split_ifs
    · exact .pure ..
    all_goals split <;> exact (Comp.Cost.ask _).map _

theorem quota_light (r w b) : (quota r w b).Light Op.weights Gated.weights :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun q m => ⟨quota_cost r w b 0 q m, quota_cost r w b 0 q m, quota_cost r w b 1 q m, quota_cost r w b 1 q m⟩⟩

end Sylvanite.Pw.Probe

namespace Sylvanite.Impl.Pw.ProbePlay
open Sylvanite.Pw Sylvanite.Pw.Probe Final

theorem OnCode.refilled {X : Setting} {M : Model Final.Bytes Pw.H} {N : M.Slices} {work δ} (c : OnCode X N work δ) :
    Refilled X N work δ := fun r past A b O h s => by
  simp only [quota_same]
  exact c past _ b O (Front.bounds (quota_light r true false) h).1 s

end Sylvanite.Impl.Pw.ProbePlay
