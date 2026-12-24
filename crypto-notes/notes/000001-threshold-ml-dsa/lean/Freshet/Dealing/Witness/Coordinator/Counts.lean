import Freshet.Dealing.Witness.Coordinator
import Common.Tools.Calls
/-! # The moves of the coordinator and of the forger under a known key

The count goes over any mark `o` of moves with at most `a` for a call of an oracle and `b` for a request or a signature. -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function
open ShortLived.Witness (zeroSig)

variable {G : Setting}
/-- A mark of moves: at most `a` for a call that the bounds count as a hash, and `b` for a request or a signature. -/
structure Mark (o : Move G → Bool) (a b : ℕ) : Prop where
  call : ∀ z, Move.isHash (.call z) = true → (o (.call z)).toNat ≤ a
  ask : ∀ κ l x, (o (.ask κ l x)).toNat ≤ b
  sign : ∀ l m, (o (.sign l m)).toNat ≤ b
theorem markHash : Mark (G := G) Move.isHash 1 0 := ⟨fun _ _ => Bool.toNat_le _, fun _ _ _ => le_rfl, fun _ _ => le_rfl⟩
theorem markOther : Mark (G := G) (fun x => !Move.isHash x) 0 1 :=
  ⟨fun _ h => by simp [h], fun _ _ _ => Bool.toNat_le _, fun _ _ => Bool.toNat_le _⟩

section
variable {o : Move G → Bool} {a b : ℕ} (hm : Mark o a b)
include hm
theorem askAll_le (κ : Fin G.U) (x : Ask G) : (askAll κ x).Calls o (G.N * b) :=
  Prog.Calls.each fun l => (Prog.Calls.call (Move.ask κ l x)).mono (hm.ask κ l x)
theorem tellAll_le (κ : Fin G.U) (x : Ask G) : (tellAll κ x).Calls o (G.N * b) := Prog.Calls.map (askAll_le hm κ x)
theorem oracle_le (z : Point G) (d : z.Ans) (hz : Move.isHash (.call z) = true) : (oracle z d).Calls o a :=
  Prog.Calls.map ((Prog.Calls.call (Move.call z)).mono (hm.call z hz))
theorem hashH_le (x : Bytes) : (hashH x : Code G Out).Calls o a := oracle_le hm _ _ rfl
theorem prepare_le (κ : Fin G.U) (π₀ : Plan G) (entries : Entries G) :
    (prepare κ π₀ entries).Calls o ((G.K * G.D + 2) * a + G.N * (G.N + G.K + 5) * b) := by
  unfold prepare
  refine Prog.Calls.mono (a := G.N * b + (G.N * (G.N * b) + (G.N * b + (G.N * b + (G.N * b + (G.K * (G.N * b) +
    (G.N * b + (G.K * (G.D * a) + (a + (a + 0)))))))))) ?_ (le_of_eq (by ring))
  refine (askAll_le hm _ _).bind fun _ => (Prog.Calls.each fun _ => tellAll_le hm _ _).bind fun _ => ?_
  refine (tellAll_le hm _ _).bind fun _ => (tellAll_le hm _ _).bind fun _ => (askAll_le hm _ _).bind fun _ => ?_
  refine (Prog.Calls.each fun _ => tellAll_le hm _ _).bind fun _ => (tellAll_le hm _ _).bind fun _ => ?_
  refine (Prog.Calls.each fun _ => Prog.Calls.each fun _ => Prog.Calls.map (oracle_le hm _ _ rfl)).bind fun _ => ?_
  exact (oracle_le hm _ _ rfl).bind fun _ => (oracle_le hm _ _ rfl).bind fun _ => Prog.Calls.pure _ 0
theorem votes_le (κ : Fin G.U) (v : Fin G.V) (M : Bytes) : (votes κ v M).Calls o (2 * G.N * b) := by
  unfold votes
  exact Prog.Calls.mono (a := G.N * b + (G.N * b + 0))
    ((askAll_le hm _ _).bind fun _ => (askAll_le hm _ _).bind fun _ => Prog.Calls.pure _ 0) (le_of_eq (by ring))
theorem assemble_le (pk : PK) (tab : Dig) (M : Bytes) (w1 : Vec 6 (ZMod 16)) (φ : Row G)
    (w : Party G → Option (Views.Vote3 G.views)) : (assemble pk tab M w1 φ w).Calls o ((G.N + 6) * a) := by
  unfold assemble
  refine Prog.Calls.mono (a := a + (a + (2 * a + (2 * a + (G.N * a + 0))))) ?_ (le_of_eq (by ring))
  refine (oracle_le hm _ _ rfl).bind fun _ => (oracle_le hm _ _ rfl).bind fun _ => ?_
  refine (Prog.Calls.digest (hashH_le hm) _ _).bind fun _ => (Prog.Calls.challengeOf (hashH_le hm) _ _).bind fun _ => ?_
  exact Prog.Calls.bind (Prog.Calls.each fun j => by exact oracle_le hm (.g (.pad _ j _)) _ rfl) fun _ => Prog.Calls.pure _ 0
theorem vouches_le (κ : Fin G.U) (k : Fin G.K) (m : Bytes) (bad : G.Γ.Sig) : (vouches κ k m bad).Calls o (2 * G.N * b) := by
  unfold vouches
  exact Prog.Calls.mono (a := G.N * b + (G.N * b + 0)) ((tellAll_le hm _ _).bind fun _ =>
    (Prog.Calls.each fun l => (Prog.Calls.call (Move.sign l m)).mono (hm.sign l m)).bind fun _ => Prog.Calls.pure _ 0)
    (le_of_eq (by ring))
theorem zeroSig_le (x : Rho × Mat) (m : Bytes) : (zeroSig (hashH (G := G)) x m).Calls o (3 * a) := by
  unfold zeroSig
  exact Prog.Calls.mono (a := 2 * a + (a + 0))
    ((Prog.Calls.digest (hashH_le hm) _ _).bind fun _ => (hashH_le hm _).bind fun _ => Prog.Calls.pure _ 0)
    (le_of_eq (by ring))
theorem coordinator_le (κ : Fin G.U) (π : Plan G) (entries : Entries G) (v : Fin G.V) (M : Bytes) (who : Fin G.D ↪ Party G)
    (bad : G.Γ.Sig) (i : (Rho × Mat) × Keys G) : (coordinator κ π entries v M who bad i).Calls o
      ((G.K * G.D + G.N + 8) * a + G.N * (G.N + G.K + 9) * b) := by
  unfold coordinator
  exact Prog.Calls.mono ((prepare_le hm _ _ _).bind fun _ => (votes_le hm _ _ _).bind fun _ =>
    (assemble_le hm _ _ _ _ _ _).bind fun _ => (vouches_le hm _ _ _ _).bind fun _ => Prog.Calls.pure _ 0) (le_of_eq (by ring))
theorem knownForger_le (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (M : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig)
    (i : (Rho × Mat) × Keys G) :
    (knownForger κ π k M who bad i).Calls o ((G.K * G.D + 5) * a + G.N * (G.N + G.K + 7) * b) := by
  unfold knownForger
  exact Prog.Calls.mono ((prepare_le hm _ _ _).bind fun _ => (zeroSig_le hm _ _).bind fun _ =>
    (vouches_le hm _ _ _ _).bind fun _ => Prog.Calls.pure _ 0) (le_of_eq (by ring))
end

section
variable (κ : Fin G.U) (π : Plan G) (entries : Entries G) (v : Fin G.V) (k : Fin G.K) (M : Bytes) (who : Fin G.D ↪ Party G)
  (bad : G.Γ.Sig)
theorem coordinator_hash :
    ∀ i, (coordinator κ π entries v M who bad i).Calls Move.isHash (G.K * G.D + G.N + 8) :=
  fun i => (coordinator_le markHash κ π entries v M who bad i).mono (by omega)
theorem coordinator_other :
    ∀ i, (coordinator κ π entries v M who bad i).Calls (fun x => !Move.isHash x) (G.N * (G.N + G.K + 9)) :=
  fun i => (coordinator_le markOther κ π entries v M who bad i).mono (by omega)
theorem known_hash : ∀ i, (knownForger κ π k M who bad i).Calls Move.isHash (G.K * G.D + 5) :=
  fun i => (knownForger_le markHash κ π k M who bad i).mono (by omega)
theorem known_other : ∀ i, (knownForger κ π k M who bad i).Calls (fun x => !Move.isHash x) (G.N * (G.N + G.K + 7)) :=
  fun i => (knownForger_le markOther κ π k M who bad i).mono (by omega)
end
end Freshet.Dealing.Witness.Coordinator
