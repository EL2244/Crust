import NistP.Kernel.Word
import Isa.Reloc
/-! # Checks that run over whole programs, in the form of loops -/
namespace NistP.Kernel
open Isa.Kernel
open Isa Isa.Core Isa.X86 Isa.Sym

/-- The comparison of AArch64 instructions, a match on all pairs of their forms, stays as it is. -/
@[instance_reducible] noncomputable def _root_.Isa.A64.instDecidableEqIns.decEq.k := @A64.instDecidableEqIns.decEq
theorem _root_.Isa.A64.instDecidableEqIns.decEq.k_eq : @A64.instDecidableEqIns.decEq.k = @A64.instDecidableEqIns.decEq := rfl

/-- One element of a list, with its number. -/
def idxStep {α : Type} (p : Nat → α → Bool) : List α × Nat → Option (List α × Nat)
  | ([], _) => none
  | (x :: r, i) => bif p i x then some (r, Nat.succ i) else none

theorem iter_idx {α : Type} {p : Nat → α → Bool} : ∀ {l : List α} {i s}, iter (idxStep p) l.length (l, i) = some s →
    ∀ k x, l[k]? = some x → p (i + k) x = true
  | [], _, _, _, _, _, h => by cases h
  | y :: l, i, s, e, k, x, h => by
    simp only [List.length_cons, iter, idxStep] at e
    cases c : p i y
    · simp [c] at e
    · rw [c] at e
      cases k with
      | zero => cases h; exact c
      | succ k => have := iter_idx e k x h; rwa [Nat.succ_add] at this

/-! ## Code for public data -/

def targets (x : Instr) : List Nat :=
  x.ops.filterMap fun | .label (.code j) => some j | .mem { sym := some (.code j), .. } => some j | _ => none

def successors (i : Nat) (x : Instr) : List Nat :=
  if x.mn == .s .ret || x.mn == .s .jmp || x.mn == .s .ud || x.mn == .a .ret || x.mn == .a .b || x.mn == .a .udf then targets x
  else (i + 1) :: targets x

/-- The set `M` (a bit for each instruction) is closed at `i` and has no code for public data there. -/
def closedAt (M i : Nat) (x : Instr) : Bool :=
  !M.testBit i || (!x.exempt && (successors i x).all M.testBit)

def reached (p : Program) (entry : Nat) : Nat :=
  let code := p.code.toArray
  let seen := reachFrom code [entry] (code.map fun _ => false)
  (seen.foldr (fun b m => 2 * m + b.toNat) 1)

theorem reachFrom_sub {code : Array Instr} {M : Nat} (hM : ∀ i x, code[i]? = some x → closedAt M i x = true)
    (st : List Nat) (seen : Array Bool) (hs : ∀ i ∈ st, M.testBit i = true) (h : ∀ i, seen[i]? = some true → M.testBit i = true) :
    ∀ i, (reachFrom code st seen)[i]? = some true → M.testBit i = true := by
  fun_induction reachFrom code st seen with
  | case1 => exact h
  | case2 i r seen x hf hx to ends ih =>
    have c := hM i x hx
    have hi := hs i (List.mem_cons_self ..)
    simp only [closedAt, hi, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at c
    simp only [dite_eq_ite, ends, to, List.filterMap_subtype, List.unattach_attach] at ih ⊢
    refine ih (fun j hj => ?_) fun j hj => ?_
    · rcases List.mem_append.1 hj with hj | hj
      · exact c.2 j hj
      · exact hs j (List.mem_cons_of_mem _ hj)
    · rw [Array.getElem?_setIfInBounds] at hj
      split at hj
      · rename_i e; exact e ▸ hi
      · exact h j hj
  | case3 i r seen _ ih => exact ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) h

@[kernel_rule] theorem forSecrets_rule {p : Program} {entry M : Nat} {s} (_ : Hint (reached p entry) M)
    (he : M.testBit entry = true) (h : iter (idxStep (closedAt M)) p.code.length (p.code, 0) = some s) :
    p.forSecrets entry = true := by
  have hM : ∀ i x, p.code.toArray[i]? = some x → closedAt M i x = true := fun i x hx => by
    simpa using iter_idx h i x (by simpa using hx)
  simp only [Program.forSecrets, Array.all_eq_true', Bool.not_eq_true', Bool.and_eq_false_imp]
  intro x hx hs
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
  simp only [Array.size_zip, Nat.lt_min] at hi
  simp only [Array.getElem_zip] at hs ⊢
  have := reachFrom_sub hM [entry] (p.code.toArray.map fun _ => false) (by simpa using he)
    (by simp) i
    (by rw [Array.getElem?_eq_getElem hi.2, hs])
  have c := hM i _ (Array.getElem?_eq_getElem hi.1)
  simp only [closedAt, this, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at c
  exact c.1

/-! ## Linking -/

def noSym : E → Bool
  | .sym _ => false
  | .op _ a b c => noSym a && noSym b && noSym c
  | .sel x _ => noSym x
  | _ => true

theorem expr_noSym (L : Reloc) : ∀ {e : E}, noSym e = true → L.expr e = e
  | .src _, _ | .next, _ => rfl
  | .op _ a b c, h => by
    simp only [noSym, Bool.and_eq_true] at h
    simp only [Reloc.expr, expr_noSym L h.1.1, expr_noSym L h.1.2, expr_noSym L h.2]
  | .sel x _, h => by simp only [Reloc.expr, expr_noSym L (e := x) h]

theorem map_noSym (L : Reloc) {l : List E} (h : l.all noSym = true) : l.map L.expr = l :=
  (List.map_congr_left fun e he => expr_noSym L (List.all_eq_true.1 h e he)).trans (List.map_id' l)

def plainMicro (μ : Micro) : Bool :=
  (match μ.acc with | some a => noSym a.addr && a.store.all noSym | none => true) && μ.sets.all (noSym ·.2) &&
    μ.leaks.all noSym && μ.require.all noSym && (match μ.next with | .fall => true | _ => false)

theorem micro_plain (L : Reloc) {μ : Micro} (h : plainMicro μ = true) : L.micro μ = μ := by
  obtain ⟨acc, sets, undef, leaks, require, next⟩ := μ
  simp only [plainMicro, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  cases next <;> simp at e
  have b' : sets.map (fun p => (p.1, L.expr p.2)) = sets :=
    (List.map_congr_left fun e he => by rw [expr_noSym L (List.all_eq_true.1 b e he)]).trans (List.map_id' sets)
  have a' : acc.map L.access = acc := by
    cases acc with
    | none => rfl
    | some x =>
      simp only [Bool.and_eq_true] at a
      simp only [Option.map_some, Reloc.access, expr_noSym L a.1, map_noSym L a.2]
  simp only [Reloc.micro, a', b', map_noSym L c, map_noSym L d, Reloc.next]

/-- An instruction that names no symbol stays as it is. -/
def instrFast (L : Reloc) (T : Trie Instr) (i : Nat) (ins : Instr) : Bool :=
  (ins.ops.all (fun | .mem m => m.sym.isNone | .label _ => false | _ => true) && decide (T.get (shiftBy L.code i) = some ins) &&
    (match sem ins with
     | none => true
     | some μ => plainMicro μ) && !L.ends.contains i && shiftBy L.code (i + 1) == shiftBy L.code i + 1 &&
    L.ends.all fun e => e == i || differ T 4096 (shiftBy L.code e) (shiftBy L.code i)) || L.instrOk T i ins

theorem instrFast_ok {L T i ins} (h : instrFast L T i ins = true) : L.instrOk T i ins = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
    have u : L.uninstr ins = ins := by
      have : ins.ops.map L.unop = ins.ops := (List.map_congr_left fun o ho => by
        have := List.all_eq_true.1 a o ho
        cases o with
        | mem m =>
          obtain ⟨_, _, sym, _⟩ := m
          cases sym with
          | none => rfl
          | some => cases this
        | label => cases this
        | _ => rfl).trans (List.map_id' _)
      simp only [Reloc.uninstr, this]
    simp only [Reloc.instrOk, b, u, d, e, f, decide_true, Bool.not_false, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
    split
    · rfl
    · rename_i μ hμ
      rw [hμ] at c
      simp only [hμ, micro_plain L c, decide_true]
  · exact h

theorem codeOk_of {L : Reloc} {T} : ∀ {l : List Instr} {i}, (∀ k x, l[k]? = some x → instrFast L T (i + k) x = true) →
    L.codeOk T i l = true
  | [], _, _ => rfl
  | x :: l, i, h => by
    rw [Reloc.codeOk, instrFast_ok (i := i) (h 0 x rfl), Bool.true_and]
    exact codeOk_of fun k y hy => by rw [Nat.add_right_comm i]; exact h (k + 1) y hy

@[kernel_rule] theorem codeOk_rule {L : Reloc} {T i l s} (h : iter (idxStep (instrFast L T)) (List.length l) (l, i) = some s) :
    L.codeOk T i l = true := codeOk_of (iter_idx h)

set_option maxRecDepth 100000

kernelize idxStep
kernelize closedAt
kernelize instrFast

open Lean Elab Tactic Meta in
/-- Puts the table `P.trie` in the place of `Trie.ofList P.code` in a check of a relocation. -/
elab "use_tries" : tactic => do
  let g ← instantiateMVars (← getMainTarget)
  let some e := g.find? (·.isAppOfArity ``Reloc.ok 3) | throwError "no relocation"
  let some P := e.appArg!.constName? | throwError "no program"
  let eq := mkIdent (P ++ `trie_eq)
  evalTactic (← `(tactic| rw [Reloc.ok, ← $eq]))

end NistP.Kernel
