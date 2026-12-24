import Refine.Graupel.Refused.Statement
import Refine.Graupel.Main
import Common.Threshold.Refused.Proof.Swapped
/-! # The machines on the crate's calls do not read the old committee of a command to reshare -/
noncomputable section
namespace Refine.Graupel.Refused.Proof
open Common Common.Threshold Common.Threshold.Refused Common.Threshold.Refused.Proof _root_.Graupel
variable (D : Deployment)
def blank : Command types → Command types | .reshare h new aux => .reshare ⟨h.key, 1, ∅, h.com.label⟩ new aux | t => t
theorem capped_blank (l : List (Command types)) : Deployment.Capped (l.map blank) ↔ Deployment.Capped l := by
  have e (r) : .sign r ∈ l.map blank ↔ .sign r ∈ l := by
    refine List.mem_map.trans ⟨fun ⟨t, m, h⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
    cases t <;> cases h
    exact m
  unfold Deployment.Capped
  simp only [e, List.map_map]
  refine and_congr_left fun _ => Eq.to_iff (congrArg (fun f => (l.map f).sum ≤ 2 ^ 64) (funext fun t => ?_))
  cases t <;> rfl
theorem deaf (X) : (D.modelWith (D.step X)).Deaf := by
  refine ⟨fun i run x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _
    case inl.reshare =>
      funext seed m
      refine congrArg pure ?_
      simp only [Deployment.step, voided]
      cases m.run run <;> rfl
    all_goals rfl
  · refine Iff.trans (Eq.to_iff (congrArg Deployment.Capped ?_)) (capped_blank _)
    rw [List.map_append, List.map_filterMap, Log.voided, List.filterMap_map]
    refine congrArg₂ _ ?_ (List.filterMap_congr fun e _ => ?_)
    · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
    · rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem pass_swap (f : D.Steps) {α : Type} (p : Prog D.Moves Move.Reply α) :
    Prod.fst <$> (p.via (D.pass f)).serve swapHost () = (Prod.fst <$> p.serve swapHost ()).via (D.pass f) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
    case ideal => exact x.elim
    case step => rcases x with (_ | _ | _ | _ | _) | _ <;> exact congrArg (Prog.ask _) (funext ih)
    all_goals exact congrArg (Prog.ask _) (funext ih)
theorem strict_eq (moment C A O) : strictAt D moment C A O = D.forgeAt moment C (swapped D A) O :=
  (swap_exact _ _ _ _ _ _ (deaf D _) ..).trans (congrArg _ (funext fun v => pass_swap D _ (A v)))
theorem fin (f : D.Steps) (w : Log (D.schemeWith f)) (y) : D.Finished f w.voided y = D.Finished f w y := by
  funext c r
  simp only [Deployment.Finished, sign_voided, noted_voided]
  refine propext (and_congr_right fun _ => exists_congr fun run => exists_congr fun m => exists_congr fun m' => and_congr_right fun _ => and_congr_right fun _ => ⟨fun s => ?_, fun s => List.sublist_map_iff.2 ⟨_, s, rfl⟩⟩)
  obtain ⟨l, s, e⟩ := List.sublist_map_iff.1 s
  obtain ⟨a, l, rfl, ha, e⟩ := List.map_eq_cons_iff.1 e.symm
  obtain ⟨b, l, rfl, hb, e⟩ := List.map_eq_cons_iff.1 e
  obtain rfl := List.map_eq_nil_iff.1 e
  rcases a with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> cases ha
  rcases b with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> cases hb
  exact s
theorem stricter : Stricter := fun D moment C A O => by
  cases moment
  · exact forged_le_voided 4 (fun w f u y => by rw [released_voided]; exact new_voided (u y)) _ _ _
  · exact forged_le_voided 4 (fun w f u y => by rw [fin]; exact new_voided (u y)) _ _ _
theorem refuses : Refuses := fun D X r h new aux seed m => by
  simp only [Deployment.step]; cases m.run r <;> rfl
theorem unforgeable : Unforgeable := fun D => ⟨fun _ => deaf D _, fun moment C ε A qH M a b c u => by
  simp only [strict_eq]
  exact Main.unforgeable D moment C ε _ qH M a b c fun v =>
    ⟨swap_prog (fun _ _ _ => rfl) (u v).1, swap_prog (fun _ _ _ => rfl) (u v).2⟩⟩
end Refine.Graupel.Refused.Proof
