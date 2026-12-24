import Block.ReadsOn.Quantum.Statement
import Block.Plain.Quantum.Proof
import Fips204.ReadsOn.Parts.Proof
noncomputable section
namespace MoulinBlock.ReadsOn.Quantum
open Classical Common Common.Hop Common.Threshold Moulin Block Block.Joined Block.Plain Block.Plain.Quantum _root_.ReadsOn _root_.ReadsOn.Parts
open MoulinUnaided.Joined (via_calls Cnt)
attribute [local irreducible] layout handed redrawn names MoulinBlock.Engine.crs MoulinBlock.Engine.trapdoor

theorem around_calls [Params] {Q Z C R} (x w) : Law.Calls (fun _ => true) ((after Q Z C R).around x w) (39 * (moves x).toNat) := by
  rcases x with (x | ⟨_ | v, _ | ⟨a, u, out⟩⟩) | _ | ⟨v, e⟩
  · exact Block.Plain.Quantum.around_calls (.base (.inl x)) w
  · exact Block.Plain.Quantum.around_calls (.base (.inr (none, .toss ..))) w
  · trivial
  · trivial
  · show Law.Calls _ ((rest Q Z C R).functionality layout (.inr (some v, .final a u out)) w) _
    simp only [MoulinBlock.Engine.Rest.functionality]
    split
    exacts [fun _ _ => Block.Plain.Quantum.around_calls (.enter v _) w, trivial]
  · exact fun _ _ => trivial
  · exact Block.Plain.Quantum.around_calls (.enter v e) w
theorem step : Step := fun Q Z C R n A v M b s => by
  have e : (parts Q Z C R n).chance A = joined Q n A := (chance_decide ..).trans (game_run A).symm
  refine ⟨e, e ▸ within_kept IdealSigner.ReadsOn.hash (fun _ => True) game_pointwise (spends_of (calls_any ?_) (Hop.leaves_true _))
    (fun x t _ _ => spends_of (calls_any ?_) (Hop.leaves_true _)) (fun f t _ => Law.calls_map.2 (calls_any ?_)) b s⟩
  · refine Law.calls_map.2 (zero_bind (via_calls (c := fun _ => false) (fun
      | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law) fun _ => trivial)
  · refine Law.calls_map.2 (calls_of_spends (weigh (w := 39) (B := fun _ => True) (fun y t _ => Law.spends_map.2 ?_) (admit_leads x t.1) _ trivial le_rfl))
    exact weigh (w := 39) (B := fun _ => True) (fun z u _ => spends_of (around_calls z u) (Hop.leaves_true _))
      (cnt_mode (e := moves) (n := (leads y).toNat) (fun _ _ => rfl) (fun _ _ => moves_box _ _) (rules n) t.1 y
        (fun i v _ w a => Law.calls_mono ((spare_real _).pass w i a v) (Nat.zero_le _)) (fun z e _ => by subst e; cases z <;> exact le_rfl) t.2.1) _ trivial le_rfl
  · refine Law.calls_mono (Prog.Calls.law ?_) (by omega : 5 ≤ 39)
    exact ⟨(by decide : 1 ≤ 5), fun _ => Prog.Calls.bind (a := 4) (b := 0) (.accepts (k := 1) (fun _ => .call_one _) _ _ _ _) fun _ => trivial⟩
theorem secure_of [Params] {N l} (u : Block.Plain.Quantum.Secure N l) : Secure N l := fun Q Z C R n 𝒜 α q d h M a₁ a₂ a₃ a₄ a₅ a₆ c a₇ =>
  have s := (step Q Z C R n 𝒜.shadow _ M ((meets _ _ _ _ _).2 𝒜 q d h c.1) c.2).2
  have y := u Q Z C R n 𝒜 α q d h M a₁ a₂ a₃ a₄ a₅ a₆ c a₇
  ⟨quantum_of s y.1, quantum_of s y.2.1, fun pre S probes L l l' => quantum_of s (y.2.2 pre S probes L l l')⟩
theorem lines_of (u : Block.Plain.Quantum.Lines) : Lines :=
  ⟨⟨@secure_of .small _ _ u.1.1, @secure_of .small _ _ u.1.2⟩, @secure_of .large _ _ u.2.1, @secure_of .large _ _ u.2.2⟩
end MoulinBlock.ReadsOn.Quantum
