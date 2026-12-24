import TCB.Moves
import Proof.Bytes.Sound
/-!
# Conditional moves from memory, from text to bytes

The checker of bytes compares meanings, not mnemonics.  So the test on the text is on meanings too: `picks` holds of an instruction that accesses memory and writes
one general register and no flag, with a choice between two words.  Where the text has none, the bytes at its places are no `cmov` from memory.
-/
namespace Isa.Link
open Core X86
set_option autoImplicit true

/-- The expression holds a choice (a sum has two operands). -/
def choice : E → Bool
  | .op o a b c => decide (o = .mux) || choice a || choice b || !decide (o = .add) && choice c
  | .sel x _ => choice x
  | _ => false

def picks (μ : Micro) : Bool := μ.acc.isSome && (μ.sets.map (·.1) matches [_]) && μ.sets.all (·.1 < 16) && (exprs μ).any choice

/-- No instruction of the text has the form of a conditional move from memory. -/
def noPick (o : Observer) (code : List Instr) : Bool := code.all fun x => !x.cmovLoad && !(sem (x.seenBy o)).any picks

theorem choice_plus : choice (plus a b c) = (choice a || choice b) := by
  unfold plus; split <;> simp [choice, rel]

theorem choice_norm : ∀ {e e' : E}, norm f n e = some e' → choice e' = choice e
  | .src _, _, h | .next, _, h => by cases h; rfl
  | .sym s, _, h => by obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | .sel x l, _, h => by obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [choice, choice_norm (e := x) a]
  | .op o a b c, _, h => by
    simp only [norm, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
    split
    · simp [choice_plus, choice, choice_norm ha, choice_norm hb]
    · simp only [choice, choice_norm ha, choice_norm hb, choice_norm hc]

theorem choice_normAll : ∀ {l l' : List E}, l.mapM (norm f n) = some l' → l'.any choice = l.any choice
  | [], _, h => by cases h; rfl
  | a :: r, _, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a', ha, r', hr, rfl⟩ := h
    simp only [List.any_cons, choice_norm ha, choice_normAll hr]

theorem choice_same (a b : E) (l) (h : same a b = some l) : choice a = choice b := by
  fun_induction same a b generalizing l with
  | case1 o c o' c' e y o ih =>
    cases is_iff.1 e
    obtain ⟨l', h', -⟩ := Option.map_eq_some_iff.1 h
    simp only [choice, ih l' h']
  | case2 o a b c o' a' b' c' e _ i1 i2 i3 =>
    cases is_iff.1 e
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, -⟩ := h
    simp only [choice, i1 x hx, i2 y hy, i3 z hz]
  | case3 => cases h
  | case4 x l1 x' l' e ih => exact ih l h
  | case5 => cases h
  | case6 => exact congrArg choice ((@is_iff _ (_) _ _).1 ‹_›)
  | case7 => cases h

theorem choice_sameAll : ∀ (a b : List E) (l), sameAll a b = some l → a.any choice = b.any choice
  | [], [], _, _ => rfl
  | a :: r, b :: q, _, h => by
    simp only [sameAll, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, -⟩ := h
    simp only [List.any_cons, choice_same a b x hx, choice_sameAll r q y hy]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem choice_setReg : choice (setReg n w (.mux c a b)).2 = true := by
  unfold setReg E.trunc; repeat' split
  all_goals simp [choice, E.or, E.shl, E.ext, E.op1, E.op2, E.mux]

/-- A conditional move from memory has the form. -/
theorem picks_cmov {y : Instr} (c : y.cmovLoad = true) (h : sem (y.seenBy o) = some ν) : picks ν = true := by
  obtain ⟨mn, ops, _, _, _, _, _, _⟩ := y
  simp only [Instr.cmovLoad, Bool.and_eq_true] at c
  obtain ⟨c1, c2⟩ := c
  split at c1
  case h_2 => cases c1
  rename_i cc
  simp only [sem, effect_seenBy, Option.map_eq_some_iff] at h
  obtain ⟨μ, a, rfl⟩ := h
  obtain ⟨n, w, s, rfl⟩ : ∃ n w s, ops = [.r n w, s] := by
    match ops, a with
    | [.r n w, s], _ => exact ⟨n, w, s, rfl⟩
    | [], a | [x], a | x :: _ :: _ :: _, a => first | (cases x <;> cases (show none = some μ from a)) | cases (show none = some μ from a)
    | [.v .., _], a | [.k _, _], a | [.imm _, _], a | [.mem _, _], a | [.label _, _], a | [.rel _, _], a => cases (show none = some μ from a)
  obtain ⟨m, rfl⟩ : ∃ m, s = .mem m := by cases s <;> first | exact ⟨_, rfl⟩ | simp at c2
  change (if (decide (w < 16) || (Operand.mem m).width.isNone) = true then none else binary (.r n w) (.mem m) true fun _ a b => (E.mux cc.holds b a, [])) = some μ at a
  obtain ⟨w16, a⟩ := Option.ite_none_left_eq_some.1 a
  simp only [binary, bind, Option.bind_eq_some_iff, assign, if_true] at a
  obtain ⟨w', hw, A, _, B, _, a⟩ := a
  obtain ⟨-, a⟩ := Option.ite_none_left_eq_some.1 a
  cases a
  have : (setReg n w (E.mux cc.holds B A)).1 < 16 := by
    have := (Option.ite_none_right_eq_some.1 hw).1
    simp at this w16; unfold setReg; repeat' split
    all_goals (refine Nat.lt_of_lt_of_le (m := 16) ?_ (Nat.le_refl _); dsimp only; omega)
  simp [picks, exprs, loadOf, choice_setReg, this]

theorem picks_shape {μ ν : Micro} (sh : mapE (fun _ => .next) μ = mapE (fun _ => .next) ν) (e : (exprs μ).any choice = (exprs ν).any choice) : picks μ = picks ν := by
  have a : μ.acc.isSome = ν.acc.isSome := by simpa [mapE] using congrArg (·.acc.isSome) sh
  have s : μ.sets.map (·.1) = ν.sets.map (·.1) := by simpa [mapE, Function.comp_def] using congrArg (·.sets.map (·.1)) sh
  have t : μ.sets.all (·.1 < 16) = ν.sets.all (·.1 < 16) := by simpa [List.all_map, Function.comp_def] using congrArg (List.all · (· < 16)) s
  simp only [picks, a, s, t, e]

theorem one_moves (x86 : I.a64 = false) (r : one I o x a b ws = some l) (q : (!x.cmovLoad && !(sem (x.seenBy o)).any picks) = true) :
    ∃ y n, X86.decode ws = some (y, n) ∧ y.cmovLoad = false := by
  obtain ⟨⟨y, n⟩, d⟩ : ∃ z, X86.decode ws = some z := Option.ne_none_iff_exists'.1 fun d => by simp [one, decode, x86, d] at r
  refine ⟨y, n, d, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at q
  simp only [one, decode, x86, Bool.false_eq_true, if_false, d] at r
  split at r
  · rename_i c; simp only [Bool.and_eq_true, is_iff] at c; rw [c.2]; exact q.1
  · simp only [bind, Option.bind_eq_some_iff] at r
    obtain ⟨μ, hμ, ν, hν, l1, h1, l2, h2, l', h3, _, _, _, _, r⟩ := r
    have c := (Option.ite_none_right_eq_some.1 r).1
    simp only [Bool.and_eq_true, is_iff] at c
    refine Bool.eq_false_iff.2 fun m => ?_
    have := (picks_shape c.1.1.1.1 (by rw [← choice_normAll h1, choice_sameAll _ _ _ h3, choice_normAll h2])).trans (picks_cmov m hν)
    simp [hμ, this] at q

theorem part_moves (x86 : I.a64 = false) (h : part p I o i m = some l) (h1 : i ≤ k) (h2 : k < i + m) (hx : p.code[k]? = some x) (t : trap x = false)
    (q : noPick o p.code = true) : ∃ y n, X86.decode (I.bytes.drop (I.labels.getD k 0)) = some (y, n) ∧ y.cmovLoad = false := by
  obtain ⟨l', -, r⟩ := part_row h h1 h2 hx
  have q := List.all_eq_true.1 q x (List.mem_of_getElem? hx)
  obtain ⟨-, r⟩ := Option.ite_none_right_eq_some.1 r
  split at r
  · rename_i e; simp [trap, e] at t
  · rename_i e; simp [trap, e] at t
  · simp only [x86, Bool.false_and, Bool.false_eq_true, if_false] at r; exact one_moves x86 r q
  · exact one_moves x86 r q

end Isa.Link

/-! # From the check of an image to the claim on conditional moves -/
namespace PQ.Bytes
open Isa Isa.Core Isa.X86 Isa.Link

theorem moves_of {p : Program} {O : Object} {m n c} (q : noPick observer p.code = true) (len : p.code.length ≤ m * n)
    (w : Worst (Passes p O observer m n)) (h : ∀ j < n, passes p O m n w.1 c j = true) : Moves (p, O) := fun x86 c k i hi t => by
  simp only [passes, Bool.and_eq_true, piece.k_eq] at h
  have all := w.all fun j lt => (h j lt).1
  have lt := (List.getElem?_eq_some_iff.1 hi).1
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
  have a := Nat.div_add_mod k m
  have b := Nat.mod_lt k m0
  have j := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le lt len)
  obtain ⟨l, r⟩ := Option.isSome_iff_exists.1 (all c _ j)
  exact part_moves (I := O.link c) x86 (((all c).part _ j).trans r) (by omega) (by omega) hi t q

end PQ.Bytes
