import NistP.GoSmall.Seam.Bind
import NistP.GoSmall.Check.SsaRun
import NistP.GoSmall.Words.Amd64
import NistP.GoSmall.Words.Arm64
import NistP.GoSmall.Words.A64Tree
import NistP.GoSmall.Trace.Ssa.P384Words
import NistP.GoSmall.Trace.Ssa.P384Six
import NistP.GoSmall.Trace.Ssa.P384Narrow
import NistP.GoSmall.Trace.Ssa.P384Wide
import NistP.GoSmall.Trace.Ssa.P384Pairs
import NistP.GoSmall.Trace.Ssa.P384Trios
import NistP.GoSmall.Trace.Ssa.P521Words
import NistP.GoSmall.Trace.Ssa.P521Narrow
import NistP.GoSmall.Trace.Ssa.P521Wide
import NistP.GoSmall.Trace.Ssa.P521Pairs
import NistP.GoSmall.Trace.Ssa.P521Trios
/-! # Two small tables of Bind are those of the reader -/
namespace NistP.GoSmall.Seam
open Trace

/-- STATUS: the places in `shown` are those of the fields by which the reader names a structure. -/
theorem shown_same : ∀ P ∈ [P384Words.package, P384Six.package, P384Narrow.package, P384Wide.package, P384Pairs.package, P384Trios.package, P521Words.package, P521Narrow.package, P521Wide.package, P521Pairs.package, P521Trios.package], ∀ t ∈ shown, ∀ fields ∈ P.structs.lookup t.1,
    (Ssa.shown.lookup t.1).map (·.map fields.idxOf) = some t.2 := by decide +kernel

/-- STATUS: the cells of `pairs` are its first field, those of `trioSpace` its first and fifth, and `pieces` puts them there. -/
theorem pieces_same : (∀ P ∈ [P384Pairs.package, P521Pairs.package, P384Trios.package, P521Trios.package], ∀ t ∈ [("pairs", [0]), ("trioSpace", [0, 4])], ∀ fields ∈ P.structs.lookup t.1,
      (Ssa.shown.lookup t.1).map (·.map fields.idxOf) = some t.2) ∧
    Words.A64.package.funcs.all fun d => d.params.head?.all fun x => match x.2 with
      | .ptr t@(.struct _ (.cons a (.cons b (.cons c (.cons e _))))) =>
        (pieces t 0 (.cells 0 186 :: .items 9 :: (List.range 9).map fun i => .cells (186 + 680 * i) 680)).1.map (·.1) == 0 :: (List.range 9).map (size a + size b + size c + size e + 8 * 680 * ·)
      | _ => true := by decide +kernel

/-- STATUS: a function that returns a pointer returns its first parameter (Check/ReadWords.lean); that is the receiver where `prims` says "self", and for `curve`, which is a variable of the package, the next. -/
theorem returned_same : ∀ P ∈ [Words.Amd64.package, Words.Arm64.package], ∀ x ∈ dataPrims, x.2.result = "self" ∨ x.2.result = "second" →
    (P.funcs.find? (·.name == x.1)).any fun d => if x.2.result = "self" then d.results.map (·.2) == d.receiver.map (·.2)
      else d.results.map (·.2) == (d.params.take 1).map (·.2) && d.receiver.all fun r => match r.2 with | .ptr (.struct n _) => n == "curve" | _ => false := by decide +kernel

/-- STATUS: the words that `reach` counts behind a pointer lie in its slice, as the reader has checked. -/
theorem reach_rows {name vs args l} (r : Ssa.rows name vs) (e : reach name args = some l) (same : ∀ i < 5, ∀ n, args[i]? = some (.int n) → vs[i]? = some (.int n))
    (len : name ≠ "scanThree" → vs.length = args.length) : ∀ (i : Nat) u a stop n, vs[i]? = some (.cell u a stop) → l[i]? = some n → a + n ≤ stop := by
  have run {v : Ssa.V} {n : Int} {r u a stop} (h : Ssa.runs ((v, n) :: r)) (c : v = .cell u a stop) : a + 6 * n.toNat ≤ stop := by
    subst c; simp only [Ssa.runs, List.all_cons, Bool.and_eq_true] at h
    have := h.1; split at this
    · rename_i q; cases q; simpa using this
    · cases this
  have rest {x r} (h : Ssa.runs (x :: r)) : Ssa.runs r := by simp only [Ssa.runs, List.all_cons, Bool.and_eq_true] at h ⊢; exact h.2
  intro i u a stop n c d
  unfold reach at e
  split at e <;> cases e
  · have := same 2 (by decide) _ rfl
    match vs, this, i, c, d with
    | _ :: _ :: _ :: _, rfl, 0, rfl, rfl => simp only [Ssa.rows, decide_eq_true_eq] at r; omega
  · match vs, len (by decide), same 3 (by decide) _ rfl, same 4 (by decide) _ rfl, i, c, d with
    | [_, _, _, _, _], _, rfl, rfl, 0, rfl, rfl => exact run r rfl
    | [_, _, _, _, _], _, rfl, rfl, 1, rfl, rfl => exact run (rest r) rfl
    | [_, _, _, _, _], _, rfl, rfl, 2, rfl, rfl => exact run (rest (rest r)) rfl
  · match vs, len (by decide), same 2 (by decide) _ rfl, i, c, d with
    | [_, _, _], _, rfl, 0, rfl, rfl => exact run r rfl
    | [_, _, _], _, rfl, 1, rfl, rfl => exact run (rest r) rfl
  iterate 2
    match vs, len (by decide), same 3 (by decide) _ rfl, i, c, d with
    | [_, _, _, _], _, rfl, 0, rfl, rfl => exact run r rfl
    | [_, _, _, _], _, rfl, 1, rfl, rfl => exact run (rest r) rfl
    | [_, _, _, _], _, rfl, 2, rfl, rfl => exact run (rest (rest r)) rfl
  · match vs, len (by decide), i, c, d with
    | [_, _], _, 0, rfl, rfl => exact run r rfl
  · match vs, len (by decide), same 3 (by decide) _ rfl, i, c, d with
    | [_, _, _, _], _, rfl, 0, rfl, rfl => exact run r rfl
    | [_, _, _, _], _, rfl, 1, rfl, rfl => exact run (rest r) rfl
    | [_, _, _, _], _, rfl, 2, rfl, rfl => exact run (rest (rest r)) rfl

end NistP.GoSmall.Seam
