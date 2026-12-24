import Proof.Api.Row
import Gen.Text.Api
/-! # `api.c` has the form of `Row.lean` -/
namespace PQ.Api
open NistP.Edge

def code (f : String) : Nat := f.toList.foldl (fun n c => 256 * n + c.toNat) 0

theorem code_append (a b : String) : code (a ++ b) = code a * 256 ^ b.toList.length + code b := by
  have (l : List Char) (n) : l.foldl (fun n c => 256 * n + c.toNat) n = n * 256 ^ l.length + l.foldl (fun n c => 256 * n + c.toNat) 0 := by
    induction l generalizing n with
    | nil => simp
    | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (256 * 0 + _), List.length_cons, Nat.pow_succ]; grind
  rw [code, String.toList_append, List.foldl_append, this]; rfl

def avoids (l : List Nat) (taken : List String) : Bool := let t := taken.map code; l.all fun f => !t.contains f

theorem avoids_not {l taken f} (h : avoids l taken = true) (hf : code f ∈ l) : f ∉ taken := fun k => by
  have := List.all_eq_true.1 h _ hf
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
  exact this (List.mem_map.2 ⟨f, k, rfl⟩)

theorem lookup_none {l : List (String × Func)} {f} (h : f ∉ l.map (·.1)) : l.lookup f = none :=
  List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun q => h (List.mem_map.2 ⟨e, he, q.symm⟩)

def checks (text : Program) (arm : Bool) (r : Row) : Bool :=
  text.funcs.lookup r.name == some (r.func arm) &&
  decide (r.kib < 2 ^ 32) && decide (∀ i ∈ r.strings, i + 1 < r.arity ∧ r.spare < r.arity ∧ i + 1 ∉ r.strings ∧ r.spare ∉ r.strings)

def checked (text : Program) (arm : Bool) : Bool :=
  rows.all (checks text arm) && (helpers ++ if arm then armHelpers else []).all (fun e => text.funcs.lookup e.1 == some e.2) &&
    avoids ((enters ++ leaves).map code) (text.funcs.map (·.1)) &&
    avoids (rows.flatMap fun r => targets.map fun t => code (r.name ++ "_") * 256 ^ t.toList.length + code t)
      (text.funcs.map (·.1) ++ (enters ++ leaves))

theorem rows_cleared : ∀ r ∈ rows, 0 < r.kib ∧ ∃ e ∈ Text.cleared, r.name = "fastpq_" ++ e.1 ∧ r.kib = e.2 := by decide +kernel

theorem Has.of {text arm r} (h : checked text arm = true) (hr : r ∈ rows) : Has text arm r := by
  simp only [checked, checks, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨a, c⟩, d⟩ := h.1.1.1 r hr
  refine ⟨a, h.1.1.2, fun f hf => lookup_none (avoids_not h.1.2 (List.mem_map_of_mem hf)), fun t ht => ?_, c, rows_cleared r hr, d⟩
  have := avoids_not h.2 (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨t, ht, (code_append ..).symm⟩⟩)
  exact ⟨lookup_none fun k => this (List.mem_append_left _ k), fun k => this (List.mem_append_right _ k)⟩

theorem x86_checked : checked Text.apiX86 false = true := by decide +kernel
theorem a64_checked : checked Text.apiA64 true = true := by decide +kernel

end PQ.Api
