import NistP.GoSmall.Words.Link
import NistP.Word.OutlineSound
import NistP.GoSmall.Asm.Limbs
import NistP.Arith.Link
import NistP.Arith.Poly
import NistP.Spec.Params
import Mathlib.Tactic
/-! # From the sides of arithmetic specifications to `val` -/
namespace NistP.GoSmall.Words
open Isa NistP.Arith
set_option exponentiation.threshold 600

theorem dec_zero (w : W) : dec 0 w = w.toNat := by have := w.isLt; unfold dec; omega
theorem dec_mask (b : Bool) : dec (-1) (if b then -1 else 0) = -b.toNat := by cases b <;> decide

theorem primes : params384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 ∧ params521.p = 2 ^ 521 - 1 := by decide +kernel

theorem six {l : List W} (h : l.length = 6) : ∃ a b c d e f, l = [a, b, c, d, e, f] :=
  match l, h with | [_, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, rfl⟩
theorem eight {l : List W} (h : l.length = 8) : ∃ a b c d e f g h, l = [a, b, c, d, e, f, g, h] :=
  match l, h with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
theorem nine {l : List W} (h : l.length = 9) : ∃ a b c d e f g h i, l = [a, b, c, d, e, f, g, h, i] :=
  match l, h with | [_, _, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩

theorem eleven {l : List W} (h : l.length = 11) : ∃ a b c d e f g h i j k, l = [a, b, c, d, e, f, g, h, i, j, k] :=
  match l, h with | [_, _, _, _, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem below_nine {p : Nat → Prop} : (∀ i, i < 9 → p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 :=
  ⟨fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide), fun h i hi => by interval_cases i <;> simp only [h]⟩

/-- Unfolds sides, limbs and weights on lists that are written out. -/
macro "sides" i:ident o:ident loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [$i:ident, $o:ident, Side.InRange, Side.res, Side.vals,
  List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Fe.val, Ranges.int, Ranges.get, List.lookup, vword, vext, vbase,
  Nat.reduceBEq, Nat.reduceLT, if_true, if_false, Option.getD, Rng.full, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.map,
  dec_zero, dec_mask, pow2, Int.ofNat_eq_natCast, Weight, Tight, Below, Asm.value, Asm.Below, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.sum_cons, List.sum_nil, List.take, below_nine, val, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub,
  List.cons.injEq, ↓reduceIte] $[$loc]?)

/-- With operands that are written out and hypotheses on them in the context: the goal `range ∧ equation` on the result of the stage `s`,
which has `k` words. -/
macro "by_stage " s:ident k:ident R:ident f:(ident)? : tactic => do
  let n (x : Lean.Name) := Lean.mkIdent (s.getId ++ x)
  let f := Lean.mkIdent (`code ++ (f.getD s).getId)
  `(tactic| (
    try simp only [List.cons_append, List.nil_append]
    generalize hx : (_ :: _ : List W) = x
    have h := $(n `refines) ‹Calls› x (by subst hx; sides $(n `inp) $(n `out) at *; all_goals (have := primes; omega))
    obtain ⟨-, h1, h2⟩ := h
    have e := $k (l := Fn.eval ‹Calls› $f x) (List.length_map ..)
    subst hx
    casesm* ∃ _, _
    rename_i e
    rw [e] at h1 h2 ⊢
    sides $(n `inp) $(n `out) at h1 h2
    have s := @$(n `steps) $R _
    simp only [exists_eq_left] at s
    rw [s] at h2
    refine ⟨by sides $(n `inp) $(n `out); all_goals (have := primes; omega), ?_⟩
    sides $(n `inp) $(n `out) at h2 ⊢
    all_goals push_cast at h2 ⊢
    all_goals linear_combination h2))

theorem eval_first (F : Calls) (f : Fn) (n x) : Fn.eval F { f with outs := f.outs.take n } x = (f.eval F x).take n := by rw [Fn.eval, Fn.eval, List.map_take]; rfl

/-- `put`: the `l` words are the first inputs, or what function number `f` makes of them. -/
def putFn (f : Option Nat) (l step k : Nat) : Fn :=
  ⟨l + k, f.toList.map fun f => .app f ((List.range l).map .n) l,
    (List.range k).map fun j => .n (if j % step = 0 then (if f.isSome then l + k else 0) + j / step else l + j)⟩

theorem putFn_eval (F : Calls) (f : Option Nat) {l step k : Nat} {a t : List W} (ha : a.length = l) (ht : t.length = k)
    (h : ∀ j, j < k → j / step < l) : (putFn f l step k).eval F (a ++ t) = spread step (f.elim a (F.fn · a)) t := by
  have w : wfBody (l + k) (putFn f l step k).body = true := by
    cases f <;> simp [putFn, wfBody, Stmt.atoms, Atom.lt]; omega
  have s := (putFn f l step k).nodes_sat F (a ++ t) w
  have i1 : ∀ j, j < l → (putFn f l step k).nodes F.fn (a ++ t) j = a.getD j 0 := fun j hj => by
    rw [Fn.nodes_in _ _ _ _ (by show j < l + k; omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (ha ▸ hj)]
  have i2 : ∀ j, j < k → (putFn f l step k).nodes F.fn (a ++ t) (l + j) = t.getD j 0 := fun j hj => by
    rw [Fn.nodes_in _ _ _ _ (by show l + j < l + k; omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, ← ha]
  rw [Fn.eval, spread, ht]
  generalize (putFn f l step k).nodes F.fn (a ++ t) = σ at *
  simp only [putFn, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  simp only [Function.comp, Atom.eval]
  split
  · cases f with
    | none => simpa using i1 _ (h j hj)
    | some f =>
      have e : ((List.range l).map Atom.n).map (·.eval σ) = a := by
        apply List.ext_getElem (by simp [ha]); intro i h1 h2; simp [Atom.eval, i1 i (ha ▸ h2), h2]
      have := s.1 _ (h j hj)
      rw [e] at this; exact this
  · exact i2 j hj

section
open NistP.Word Isa.Sym

/-- The statements `l` from node `i` on are those of `t`, or choices that `t` writes as `a ^^^ (k &&& (b ^^^ a))`. -/
def chosenFrom (t : Sym.Trie Stmt) : Nat → List Stmt → Bool
  | _, [] => true
  | i, s :: r => chosenFrom t (i + s.width) r && (t.get i == some s ||
    match s, t.get i with
    | .op (.tern 202) k b a, some (.op .xor a' (.n j) _) => a == a' &&
      match t.get j with
      | some (.op .and k' (.n m) _) => k == k' && t.get m == some (.op .xor b a (.c 0))
      | _ => false
    | _, _ => false)

def chosen (f g : Fn) : Bool := f.wf && g.wf && f.nIn == g.nIn && f.outs == g.outs && chosenFrom (stmtTrie f.body f.nIn .nil) g.nIn g.body

theorem chosenFrom_sat {F σ t} (h : ∀ x s, Sym.Trie.get t x = some s → Stmt.Sat F σ x s) : ∀ l i, chosenFrom t i l = true → Sat F σ i l
  | [], _, _ => trivial
  | s :: r, i, c => by
    simp only [chosenFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at c
    obtain ⟨c1, c⟩ := c
    refine ⟨c.elim (h _ _) fun c' => ?_, chosenFrom_sat h r _ c1⟩
    clear c1 c; rename' c' => c
    split at c
    · rename_i e1
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨rfl, c⟩ := c
      split at c
      · rename_i e2
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨rfl, e3⟩ := c
        have h1 := h _ _ e1; have h2 := h _ _ e2; have h3 := h _ _ e3
        simp only [Stmt.Sat, Atom.eval] at h1 h2 h3 ⊢
        rw [h1, h2, h3, ← C.choose_ok]; rfl
      · cases c
    · cases c

theorem chosen_sound {f g : Fn} (c : chosen f g = true) (F : Calls) (x : List W) : f.eval F x = g.eval F x := by
  simp only [chosen, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨⟨wf, wg⟩, n⟩, o⟩, c⟩ := c
  have s := f.nodes_sat F x (by simp only [Fn.wf, Bool.and_eq_true] at wf; exact wf.1)
  have := g.eval_of_sat wg (chosenFrom_sat (stmtTrie_sat _ _ _ s fun _ _ h => by simp at h) _ _ c)
  rw [Fn.eval, o, ← this, ← eval_idArgs F g x]
  congr 1
  simp only [idArgs, List.map_map]
  exact List.map_congr_left fun i hi => by
    simp [f.nodes_in F x i (n ▸ List.mem_range.1 hi), Arg.val, catEval_whole, Atom.eval]

theorem inlines_set {F : Calls} {t i g} (h : Inlines F t) (k : ∀ x, F.fn i x = g.eval F x) : Inlines F (t.set i g) := fun j f e => by
  rw [Sym.Trie.get_set] at e
  split at e
  · cases e; subst j; exact k
  · exact h j f e

end

end NistP.GoSmall.Words
