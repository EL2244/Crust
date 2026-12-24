import Rep3.Spec.Schedules
import Rep3.Protocol.Lengths
/-! The bits and rounds of a netlist are those of the protocol's messages. -/
namespace Faest.Rep3
open Three
namespace Messages

def size (p : Product) : Nat := if p.masked then 2 * p.field.size else p.field.size

theorem packed (ps : List Product) : packedSize ps + packedSize (maskedOf ps) = (ps.map size).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [packedSize, maskedOf, size, List.map_cons, List.filter_cons, List.sum_cons] at ih ⊢
    by_cases m : p.masked = true <;> simp [m] at ih ⊢ <;> omega

theorem layer (ps sh i) : ((Op.layer ps sh).sizeToPrev i).getD 0 + ((Op.layer ps sh).sizeToNext i).getD 0 = (ps.map size).sum := by
  simp only [← packed, Op.sizeToPrev, Op.sizeToNext, Option.getD_some]
  split
  next e => simp [List.isEmpty_iff.1 e, packedSize]
  next => rfl

theorem sent (S : Settings) (i) (body : List Instr) (h : ∀ x ∈ body, (∃ n F, x = .mask n F) ∨ ∃ ps, x = .layer ps) (before) :
    ((S.opsFrom before body).map fun op => (op.sizeToPrev i).getD 0 + (op.sizeToNext i).getD 0).sum = ((products body).map size).sum ∧
    (S.opsFrom before body).countP (fun op => (op.sizeToPrev i).isSome || (op.sizeToNext i).isSome) = body.countP (· matches .layer _) := by
  induction body generalizing before with
  | nil => exact ⟨rfl, rfl⟩
  | cons x body ih =>
    have ⟨hx, hb⟩ := List.forall_mem_cons.1 h
    have ⟨a, b⟩ := ih hb (before ++ [x])
    rcases hx with ⟨n, F, rfl⟩ | ⟨ps, rfl⟩
    · exact ⟨(Nat.zero_add _).trans a, b⟩
    · refine ⟨?_, (List.countP_cons_of_pos rfl).trans ((congrArg (· + 1) b).trans (List.countP_cons_of_pos rfl).symm)⟩
      exact (congr (congrArg _ (layer ps _ i)) a).trans (by simp [products, Instr.products])

theorem noVerify (S : Settings) (body : List Instr) (h : ∀ x ∈ body, (∃ n F, x = .mask n F) ∨ ∃ ps, x = .layer ps) (before p) :
    .verify p ∉ S.opsFrom before body := by
  induction body generalizing before with
  | nil => exact List.not_mem_nil
  | cons x body ih =>
    have ⟨hx, hb⟩ := List.forall_mem_cons.1 h
    rcases hx with ⟨n, F, rfl⟩ | ⟨ps, rfl⟩ <;> exact fun m => (List.mem_cons.1 m).elim nofun (ih hb _)

end Messages
open Messages

theorem costsCountMessages : CostsCountMessages := fun N S before i h => by
  have shape : ∀ x ∈ byRound N, (∃ n F, x = .mask n F) ∨ ∃ ps, x = .layer ps := List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun _ _ => .inl ⟨_, _, rfl⟩, List.forall_mem_map.2 fun _ _ => .inr ⟨_, rfl⟩⟩
  have ⟨a, b⟩ := sent S i (byRound N) shape before
  obtain ⟨M, perm, e, -⟩ := h.same
  refine ⟨a.trans ?_, b.trans (by simp [byRound, List.countP_append, List.countP_map, Function.comp_def]), fun op hop input own nxt l => ?_⟩
  · rw [e, List.map_map]
    exact (perm.map _).sum_nat
  · have s : ((Member.mk S i input own nxt).me op l).Sized op :=
      ⟨rfl, fun _ => Len.draw .., fun _ => Len.draw .., fun p e => absurd (e ▸ hop) (noVerify S _ shape before p)⟩
    have fix {o : Option Nat} {x : Bits} (e : x.length = o.getD 0) : (o.map fun _ => x).map (·.length) = o := by cases o <;> simp [e]
    exact Prod.ext (fix s.toPrev) (fix s.toNext)

end Faest.Rep3
