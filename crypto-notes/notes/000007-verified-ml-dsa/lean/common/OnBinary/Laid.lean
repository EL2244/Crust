import Small.Top
import Small.TopVoid
import Small.WalkFn
import Lanes.Wide
import OnBinary.Kit
/-! A binary as it is written down carries out its program, for the lowering with lanes and wide accesses. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- The leakage of the machine from the leakage of the program. -/
def Data.leaks {ε : Type} (D : Data) (S : Source) (code : ε → Proc) (e : ε) (P : Place) : Tr :=
  D.tr (D.laid S) S (code e) P
theorem carried_laid {ε : Type} {D : Data} {S : Source} {entries : List (String × Nat × Nat)} {code : ε → Proc} (hS : S.Ok) (hD : D.Ok (D.laid S) S)
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.gate x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (small : (D.parts.map (·.1)).sum < 2 ^ 32 ∧ D.stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32) (he : ∀ e, code e ∈ S.E.map (·.2))
    {T : Target} (hT : D.T = T) :
    let B := written T D.parts D.stack D.hooks entries code
    Implements B code (D.leaks S code) ∧ Real B code ∧ Wipes B code ∧ ∃ H : Shell ε, H.Ok B code := by
  subst hT
  have m : ∀ e, (key (code e).head.name, code e) ∈ S.E := fun e => by
    obtain ⟨x, hx, k⟩ := List.mem_map.1 (he e)
    rw [← k, ← hS.keys x (by simp [hx])]; exact hx
  have b : Built D (D.laid S) S code := ⟨wide_lowers (D.cfg fun _ => none) _, walks, hS, hD, m⟩
  have e : written D.T D.parts D.stack D.hooks entries code = D.binary code := by
    unfold written Data.binary
    congr 1; funext e
    rw [beq_iff_eq.1 (List.all_eq_true.1 places _ (m e))]
  refine ⟨e ▸ b.implements, e ▸ b.real, e ▸ b.wipes, shell_exists _ code hD.two (unpack_lt _) ⟨?_, small.2.1, fun e => ?_⟩ fun e => ?_⟩
  · exact length_unpack _ ▸ small.1
  · show ((entries.lookup _).getD (0, 0)).2 < _
    cases h : entries.lookup (code e).head.name with
    | none => decide
    | some x =>
      obtain ⟨l, r, k, -⟩ := List.lookup_eq_some_iff.1 h
      exact small.2.2 ((code e).head.name, x) (by simp [k])
  · exact (hS.entry _ (m e)).2.2.2

end Small
