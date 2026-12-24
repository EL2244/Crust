import Refine.AllLive.Witness.Calls
import Refine.AllLive.Proof.Bodies
/-! # The crate's own hashes in the game, and a quantum adversary within the counts -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Common

theorem own_point (Y : Setup) (hr : Y.r ∈ AllLive.rows) (X : all_live.Ext) (O) (h : Computes (X := X) Y.φ O) :
    ∃ K : Calls Y, K.X (oracle standard) (seedFor standard Y.r) = bodies X := by
  obtain ⟨K⟩ := playable Y hr
  let own (g : Y.Tables) (d : Y.Dealings) : Prop := g = oracle standard ∧ d = seedFor standard Y.r
  refine ⟨⟨fun g d => if own g d then standard else K.O g d, fun g d => if own g d then bodies X else K.X g d,
    fun g d => ?_, fun g d z hz => ?_, fun g d => ?_⟩, if_pos ⟨rfl, rfl⟩⟩ <;> by_cases e : own g d
  · rw [if_pos e, if_pos e]; exact bodies_compute X _ O h
  · rw [if_neg e, if_neg e]; exact K.runs g d
  · rw [if_pos e, e.1]
  · rw [if_neg e]; exact K.tables g d z hz
  · rw [if_pos e, e.2]
  · rw [if_neg e]; exact K.dealings g d
theorem ownHashes : OwnHashes := fun Y hr X O h => by
  obtain ⟨K, own⟩ := own_point Y hr X O h
  have B := bodies_compute X _ O h
  let O' (g : Y.Tables) (d : Y.Dealings) : Oracles :=
    { standard with h := fun l i => if l = "dealing" then (K.O g d).h l i else standard.h l i }
  refine ⟨⟨fun g d => if g = oracle standard then O' g d else K.O g d,
    fun g d => if g = oracle standard then { bodies X with hash_dealing := (K.X g d).hash_dealing } else K.X g d,
    fun g d => ?_, fun g d z hz => ?_, fun g d => ?_⟩, ?_, fun d => ⟨_, if_pos rfl⟩⟩
  · by_cases e : g = oracle standard
    · rw [if_pos e, if_pos e]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, -⟩ := B
      exact @Computes.mk { bodies X with hash_dealing := (K.X g d).hash_dealing } _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
        (by have := @Computes.dealing (K.X g d) _ _ (K.runs g d); exact this)
    · rw [if_neg e, if_neg e]; exact K.runs g d
  · by_cases e : g = oracle standard
    · rw [if_pos e, e]
      rcases z with y | x
      · rfl
      · cases x <;> rfl
    · rw [if_neg e]; exact K.tables g d z hz
  · by_cases e : g = oracle standard
    · rw [if_pos e]; exact K.dealings g d
    · rw [if_neg e]; exact K.dealings g d
  · show (if _ then _ else _) = _
    rw [if_pos rfl, own]
    rfl
/-- One slot with two inputs and one bit of the answer. -/
abbrev slot : Quantum.Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
theorem quantumCounts : QuantumCounts := fun Y => by
  let A : QuantumPlayer Y := ⟨slot, Pi.single 0 1, fun _ => .layer Finset.univ
    (fun x => .ask (.inl (.inl (if x then [0] else [1]))) fun o : Out => .ret ((o 0).val : ZMod 2))
    (.ask (.inl (.inl [])) fun _ => .ask (.inr (.deal fun _ => Aeneas.Std.alloc.vec.Vec.new _)) fun _ => .ret ([], [], []))⟩
  have one : Quantum.mass A.start = 1 := by simp [A, Quantum.mass, Pi.single_apply, apply_ite]
  refine ⟨A, ⟨one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨one, fun _ => ⟨fun _ => trivial, by simp, le_rfl, Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun h => ?_, fun h => ?_⟩
  · simpa using (h.2 fun _ => none).2.1
  · exact absurd ((h.2 fun _ => none).2.2.2.2 0).1 (by simp)
end AllLive.Tie.Witness
