import Rep3.Protocol.Games
import Faest.Proof.AvgReg
/-! A counting lemma: an event is rare if it is rare along the shifts that belong to its key, whose type may depend on the key. -/
namespace Faest.Shamir.Miss
open Rep3.Three.Games

theorem shift_le' {B : Nat} {κ : Type} (m : κ → Nat) (key : BitVec B → κ → Prop) (δ : (k : κ) → BitVec (m k) → BitVec B)
    (bad : BitVec B → Prop) {ε : Rat} (h0 : 0 ≤ ε)
    (unique : ∀ σ k k', key σ k → key σ k' → k = k')
    (invariant : ∀ σ k v, key σ k → key (σ ^^^ δ k v) k)
    (covers : ∀ σ, bad σ → ∃ k, key σ k)
    (rare : ∀ σ k, key σ k → avg (fun v => ind (bad (σ ^^^ δ k v))) ≤ ε) :
    avg (fun σ => ind (bad σ)) ≤ ε := by
  classical
  let keyOf (σ : BitVec B) : Option κ := if h : ∃ k, key σ k then some h.choose else none
  have some_iff (σ k) : keyOf σ = some k ↔ key σ k := by
    simp only [keyOf]
    split
    · rename_i h
      exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun x => congrArg some (unique σ _ _ h.choose_spec x)⟩
    · rename_i h
      exact ⟨nofun, fun x => absurd ⟨k, x⟩ h⟩
  have shift (σ k v) : keyOf (σ ^^^ δ k v) = some k ↔ keyOf σ = some k := by
    rw [some_iff, some_iff]
    refine ⟨fun x => ?_, invariant σ k v⟩
    have := invariant _ k v x
    rwa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
  have := le_of_fibres keyOf keyOf (fun _ σ => ind (bad σ)) (fun _ _ => ε) fun o => ?_
  · rwa [avg_const] at this
  cases o with
  | none =>
    refine avg_mono fun σ => ?_
    by_cases e : keyOf σ = none
    · rw [ind_true e, ind_false (p := bad σ) fun b => ?_]
      · grind
      · obtain ⟨k, x⟩ := covers σ b
        rw [(some_iff σ k).2 x] at e; cases e
    · rw [ind_false e]; grind
  | some k =>
    have (v : BitVec (m k)) : avg (fun σ => ind (keyOf σ = some k) * ind (bad σ)) =
        avg fun σ => ind (keyOf σ = some k) * ind (bad (σ ^^^ δ k v)) := by
      rw [← Reg.xor_right (δ k v)]
      exact avg_congr fun σ => by rw [ind_congr (shift σ k v)]
    rw [← avg_const (α := BitVec (m k)) (avg _), avg_congr this, avg_comm]
    refine avg_mono fun σ => ?_
    rw [avg_mul_left]
    by_cases e : keyOf σ = some k
    · have := rare σ k ((some_iff σ k).1 e)
      rw [ind_true e]; grind
    · rw [ind_false e]; grind

end Faest.Shamir.Miss
