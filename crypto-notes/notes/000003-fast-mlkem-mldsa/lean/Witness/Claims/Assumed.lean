import Witness.Claims.Consistent
/-! # What is assumed of an external function, and what is not -/
namespace PQ.Choice
open NistP.Edge

def holding (c : Cell) : Mem := #[⟨#[c], false, 1, none, 0⟩]
def first : List Val := [.ptr ⟨0, 0, 1, 0⟩]

/-- Nothing is assumed of a call whose input misses the precondition, or may miss it because it is not initialised. -/
theorem unassumed (f) : ∃ X, Obeys X f (onValue 0) ∧ X f first (holding (.byte 1)) = none ∧ X f first (holding .unset) = none := by
  refine ⟨fun _ args m => if (onValue 0).sig.inCells m args = [cells [0]] then some (.unset, m) else none, fun m args fits ⟨i, fl⟩ pre => ?_,
    ite_eq_right (by decide), ite_eq_right (by decide)⟩
  obtain ⟨len, l, ar, -⟩ := fits
  match args, len, ar with
  | [.int _], _, ar | [.fn _], _, ar | [.unset], _, ar => cases ar
  | [.ptr p], _, _ =>
    have e : (onValue 0).sig.inCells m [.ptr p] = [[m.cell p.blk p.off]] := rfl
    have one (b : Spec.Byte) : Fills [[m.cell p.blk p.off]] [[b]] ↔ m.cell p.blk p.off = .byte ⟨b⟩ ∨ m.cell p.blk p.off = .unset := by
      simp [Fills, Fill]
    rw [e] at fl pre ⊢
    cases pre i fl
    have z : m.cell p.blk p.off = .byte ⟨0⟩ := ((one 0).1 fl).resolve_right fun u => nomatch pre _ ((one 1).2 (.inr u))
    exact ⟨_, [], _, m, fl, ite_eq_left (e.trans (by rw [z]; rfl)), trivial, rfl, rfl, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩

theorem fits (c) : showing.sig.Fits (holding c) first true :=
  ⟨rfl, [[⟨⟨0, 0, 1, 0⟩, 1, 1, false⟩]], rfl, by simp [holding, Mem.ok, widen, Block.aligned], by simp⟩

/-- The trace of a call has what the contract shows and the memory that it names. -/
theorem passed_on {Λ f} (h : Shows Λ f showing) (b : Spec.Byte) :
    .word b.toNat ∈ Λ f first (holding (.byte ⟨b⟩)) ∧ .touch 0 0 1 ∈ Λ f first (holding (.byte ⟨b⟩)) := by
  have e : showing.sig.inCells (holding (.byte ⟨b⟩)) first = [[.byte ⟨b⟩]] := rfl
  rw [h _ _ [[b]] (fits _) ⟨[[b]], by simp [e, Fills, Fill]⟩ fun i fl => ?_]
  · exact ⟨by simp [spelled], List.mem_append_right _ (.head _)⟩
  · rw [e] at fl
    match i, fl with
    | [[_]], fl => simp [Fills, Fill] at fl; subst fl; rfl
    | [[]], fl | [_ :: _ :: _], fl => exact nomatch (fl.2 0 (Nat.zero_lt_succ _)).1
    | [], fl | _ :: _ :: _, fl => exact nomatch fl.1

end PQ.Choice
