import Cost.Statement.StockQuantum
import Cost.Witness.Ladder
/-! # A quantum forger that meets the premises of the counted bound -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder
open Data (code)

theorem blank_fits : (code (([], ⟨[], 0, fun _ => false⟩) : Bytes × Sig)).size ≤ 2 ^ 20 := by
  have z := Witness.size_sig ⟨[], 0, fun _ => false⟩
  have e : ∀ (m : Bytes) (s : Sig), (code (m, s)).size = (code m).size + (code s).size + 1 := fun _ _ => rfl
  rw [bytes_size] at z
  rw [e, bytes_size]; simp only [List.length_nil] at z ⊢; omega
theorem quantumMet : QuantumMet := fun O => by
  have quiet {o : O.Call → Bool} (ho : ∀ y, o (.inl y) = false) (k r) : Law.Calls o (Prog.bind (Quantum.every (S := twoPoints) fun x =>
      (.ask (.inl (.inl [Fin.castLE k x])) .ret : Prog O.Call O.Reply Out)) fun _ => .ret r : Prog O.Call O.Reply (Bytes × Sig)) 0 :=
    Quantum.calls_bind_add (a := 0) (b := 0) (Law.calls_mono (Quantum.calls_every (j := 0) fun _ => ⟨by simp [ho], fun _ => trivial⟩) (by simp))
      fun _ => trivial
  refine ⟨⟨?_, fun _ => ⟨Nat.zero_le _, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, Nat.one_le_two_pow, Nat.one_le_two_pow, trivial⟩⟩⟩,
    fun _ => ⟨Nat.one_le_two_pow, fun _ => Law.calls_mono (quiet (fun _ => rfl) _ _) (Nat.zero_le _)⟩,
    fun k => ⟨⟨?_, fun _ => Law.calls_mono (quiet (fun _ => decide_eq_false fun h => nomatch h.1) _ _) (Nat.zero_le _)⟩, le_rfl,
      fun _ => Witness.spends_all (fun _ => ?_) _⟩,
    fun h => Nat.not_succ_le_zero 0 ((h.2 ((0, 0), 0)).2 Option.none).2.1⟩
  · show ∑ z : twoPoints.Basis, ‖if z = (0, 0, ()) then (1 : ℂ) else 0‖ ^ 2 = 1
    rw [Finset.sum_eq_single (0, 0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
  · have : (code (.inr [7] : O.Call)).size = 13 := by
      change Nat.size 1 + 1 + (code ([7] : Bytes)).size + 1 = _; rw [bytes_size]; rfl
    simp [this]
  · exact blank_fits
end Cost.Ladder
