import LedgerRules.OpcodeSound
import LedgerRules.GateRelation
import ListChild.ChildVerifierPureArithmetic
/-! The cut form of the child's verifier: rows => the events' check and the arithmetic, which holds no hash. -/
namespace CompiledCircuits.HiddenChildVerifier
open TowerField Leaf
variable (S : Sh)
/-- the arithmetic passes on the words σ of the text -/
def Ar (σ : Nat → K) : Prop := ∀ c, ∀ x ∈ zs S (inp S), ∀ z ∈ x.l, z.v ⟨σ, c, fun _ _ => []⟩ = 0
/-- the port words: hr, then ka, lo, be, 0, 0 a run -/
def shown (σ : Nat → K) : List K := SignatureRow.R 4 (fun i => σ (193 + i)) ++ (SignatureRow.R S.MR fun j => SignatureRow.R 6 (fun i => σ (199 + 6 * j + i)) ++ [0, 0]).flatten
variable {S}
attribute [local irreducible] run fd zs inp IndexedVerifierText.check CompiledCircuits.check
theorem checkAsk_sound {T cap find pc m p L} (h : checkAsk S T cap find pc m p L = true) : IndexedVerifierText.check (text S) T cap find m = true ∧ (text S).mi < 8 ∧
    ∀ w, w 168 = 1#64 → (∀ r ∈ T, r.Holds w) → Ar S (w ∘ m.c) ∧ pc.map w = shown S (w ∘ m.c) := by
  unfold checkAsk at h; rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1, Nat.mod_lt _ (by omega), fun w one rows => ?_⟩
  have k := fun c => check_sat (Lg := fun _ _ _ _ _ _ _ => False) (c := c) nofun (fun _ _ => []) one (fun _ x => absurd x (Nat.not_lt_zero _)) h.2 rows
  simp only [Lay.env, ev_vr, h.1.2] at k
  refine ⟨fun c x a z b => (k c).1 z (List.mem_flatMap.2 ⟨x, a, b⟩), (k realC).2.2.symm.trans ?_⟩
  simp only [pureS, view, shown, ws, SignatureRow.R, List.map_append, List.map_flatten, List.map_map, Function.comp_def, Nat.mul_zero, Nat.zero_add]; rfl
#print axioms checkAsk_sound
end CompiledCircuits.HiddenChildVerifier
