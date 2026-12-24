import MoulinMajority.Sealed.Keys.RealKem.OneKey.Statement
import MoulinMajority.Sealed.Keys.RealKem.Algorithm.Proof
import MoulinMajority.Sealed.Keys.RealKem.Main
import MoulinMajority.Proof.RealXSafe
import Moulin.TwoPhase.Proof.Below
/-! # The solvers for one key -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem.Shape
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Shape (source Single single_source pay_serve circuit_of nma_tables sign_tables)
open MoulinMajority.Sealed.Keys.Shape (cost more_kind extra_kind flat_extra recover_tables)
variable {G : Setup} {α : Type} {K : MoulinMajority.Kem} {W : Wire G}

theorem one_key_grows (ok : G.Ok) (named) (win : Goal (layered W) α) (m c j) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) :
    ∃ ans, Growing ((solver K named W win).comp (toKem (kit K G m) c j)) Threshold.Move.isOracle (fun _ => false)
      (fun A => (toKem (kit K G m) c j).run ((solver K named W win).run A)) (fun _ => ((), ())) (fun _ _ => True) ans kinds 1 (solverCalls G) 1 := by
  have r : (solver K named W win).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (toKem (kit K G m) c j).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (toKem (kit K G m) c j).host x ((0, []), []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own : Hop.Paced (solver K named W win) Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) (fun _ => Fit) 0 (14 * G.n + 4096) fun _ => 5 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 1) (d := 0) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => Pay.calls (P := fun _ => True) (.map _
        (((Pay.ofCalls (k := 1) (w := fun _ => 1) (few a _) fun _ => le_rfl).up (Nat.mul_one _).le).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)),
      fun _ _ v => v⟩
  have sent : Hop.Paced (solver K named W win) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) (fun _ => Fit) 0 (8 * G.n + 4096) fun _ => 0 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls, fun _ _ v => v⟩
  have st := ByteMove.kem_steps (kit K G m) c j
  have low : Hop.Paced (toKem (kit K G m) c j) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have all := Hop.Paced.comp (ByteMove.kem_profile _ c j) own sent low
  rw [show (fun A => (toKem (kit K G m) c j).run ((solver K named W win).run A)) = ((solver K named W win).comp (toKem (kit K G m) c j)).run from funext fun A => (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 1 (Made.reads_comp r r')
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (solverCalls G) fun N => ?_).1 _ _ _ all fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small ⟨0, fun _ h => nomatch h⟩ (.inr (.inr ⟨fun x s h => ?_, le_rfl⟩))⟩
  · simp only [solverCalls, max_self, Nat.mul_one, Nat.mul_zero, Nat.add_zero]; omega
  · rcases z with (((z | z) | z) | z) | z
    exacts [KeyOnly.flat_ora.1 z, Sealed.Shape.flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with (z | z) | z
    exacts [reply_kind (K := K) (W := W) (.oracle z) rfl, own_kind z, z.elim]
  · cases x with
    | oracle z => exact .inr ⟨.inr (.inl (.inl z)), rfl, rfl, rfl⟩
    | _ => cases h
theorem standard_same {D D'} (e : ∀ i, Quantum.Same (D i) (D' i)) : StandardKem.standard K D = StandardKem.standard K D' :=
  congrArg abs (congrArg₂ (· - ·) (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ => Prog.Same.via (e _) _) _)
    (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ => Prog.Same.via (e _) _) _))
theorem singleIn : SingleInBound := fun G K W α named win m c j A q d h N b ok few s caps => by
  obtain ⟨ans, g⟩ := one_key_grows (K := K) ok named win m c j few
  obtain ⟨D, u, v⟩ := (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g A q d h N caps s).2 _ _ _ _ StandardKem.toStandard rfl (inferInstanceAs (IsEmpty Empty)) b
  exact ⟨D, u, v, standard_same v⟩
theorem joined : Joined := fun G K W α win M S A ε ok p => by
  intro m h
  rw [Main.parts]
  have a (named) := Main.to_standard G K W α named win m A _ ε fun c l j => ⟨Main.one_key_calls G K W α named win M S A _ c j ok p, h named c l j⟩
  linarith [a false, a true]
end MoulinMajority.Sealed.Keys.RealKem.Shape
