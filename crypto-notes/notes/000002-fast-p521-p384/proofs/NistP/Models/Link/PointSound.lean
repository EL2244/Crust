import NistP.Models.Link.Defs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Bitwise
/-! # Soundness of the operations of the checker on combinations of points and on bits -/
namespace NistP.Link
open NistP.Sched

variable {A : Type} [AddCommGroup A] {regs : List A}

theorem eval_append (l r : PLin) : Lin.eval regs (l ++ r) = Lin.eval regs l + Lin.eval regs r := by
  induction l with
  | nil => simp [Lin.eval]
  | cons e l ih => obtain ⟨c, i⟩ := e; simp only [List.cons_append, Lin.eval, ih, add_assoc]

theorem eval_ins (c : Int) (i : Nat) (l : PLin) :
    Lin.eval regs (ins c i l) = c • regs.getD i 0 + Lin.eval regs l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d, j⟩ := e
    unfold ins
    cases Nat.blt i j
    · cases h : Nat.beq i j
      · simp only [cond, Lin.eval, ih]; abel
      · obtain rfl := Nat.eq_of_beq_eq_true h
        simp only [cond, Lin.eval, add_smul]; abel
    · rfl

theorem eval_sorted (l : PLin) : Lin.eval regs (sorted l) = Lin.eval regs l := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨c, i⟩ := e; simp only [sorted, eval_ins, ih, Lin.eval]

theorem eval_norm (l : PLin) : Lin.eval regs (norm l) = Lin.eval regs l := by
  rw [← eval_sorted l, norm]
  induction sorted l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨c, i⟩ := e
    by_cases h : c = 0 <;> simp [h, Lin.eval, ih]

theorem eval_scale (c : Int) (l : PLin) : Lin.eval regs (scale c l) = c • Lin.eval regs l := by
  induction l with
  | nil => simp [scale, Lin.eval]
  | cons e l ih =>
    obtain ⟨d, i⟩ := e
    simp only [scale, List.map_cons, Lin.eval] at ih ⊢
    rw [ih, smul_add, mul_smul]

theorem getD_map_eval (pts : List PLin) (j : Nat) :
    (pts.map (Lin.eval regs)).getD j 0 = Lin.eval regs (pts.getD j []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases pts[j]? <;> rfl

theorem eval_substL (pts : List PLin) (l : PLin) :
    Lin.eval regs (substL pts l) = Lin.eval (pts.map (Lin.eval regs)) l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨c, i⟩ := e
    simp only [substL, eval_append, eval_scale, ih, Lin.eval, getD_map_eval]

theorem eval_prim (l : PLin) : Lin.eval regs l = (prim l).1 • Lin.eval regs (prim l).2 := by
  unfold prim
  simp only
  split
  · rename_i h; rw [← eval_scale, h]
  · simp

theorem prim_ne {l : PLin} (h : Lin.eval regs l ≠ 0) : Lin.eval regs (prim l).2 ≠ 0 := fun e =>
  h (by rw [eval_prim l, e, smul_zero])

theorem eval_single (c : Int) (i : Nat) : Lin.eval regs [(c, i)] = c • regs.getD i 0 := by simp [Lin.eval]

/-- The number with the given bits, the lowest first. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: l => Nat.bit b (ofBits l)

theorem testBit_ofBits (l : List Bool) (j : Nat) : (ofBits l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [ofBits]
  | cons b l ih => cases j <;> simp [ofBits, Nat.testBit_bit_succ, ih]

/-- The number from which a rule reads its bits. -/
def bitsOf (x : Nat) (abs : Bool) (env : List Sel) : Nat := bif abs then x else ofBits (env.map (Sel.eval x))

theorem eval_selNot (x : Nat) (s : Sel) : (selNot s).eval x = !s.eval x := by cases s <;> simp [selNot, Sel.eval]

theorem eval_selSubst (x : Nat) (abs : Bool) (env : List Sel) (s : Sel) :
    (selSubst abs env s).eval x = s.eval (bitsOf x abs env) := by
  have e : ∀ j, (env.getD j .zero).eval x = (env.map (Sel.eval x)).getD j false := fun j => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases env[j]? <;> rfl
  cases abs
  · cases s <;> simp only [selSubst, bitsOf, cond, eval_selNot, e] <;> simp only [Sel.eval, testBit_ofBits]
  · rfl

theorem index_selSubst (x : Nat) (abs : Bool) (env : List Sel) (s : Bool) (l : List Sel) :
    index x s (l.map (selSubst abs env)) = index (bitsOf x abs env) s l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, index, ih, eval_selSubst]

theorem entry_tblScale (c : Int) (T : Table) (i : Nat) : (tblScale c T).entry i = c * T.entry i := by
  have : ∀ (l : List Int) i, signedSum (l.map (c * ·)) i = c * signedSum l i := by
    intro l
    induction l with
    | nil => simp [signedSum]
    | cons a l ih => intro i; simp only [List.map_cons, signedSum, ih]; split <;> ring
  simp only [tblScale, Table.entry, this]; ring

variable {T : Nat → Nat → A} {x : Nat}

/-- The registers have the values of their steps, and the combinations that the steps forbid are not zero. -/
def Sem (T : Nat → Nat → A) (x : Nat) (regs : List A) : List Step → Nat → Prop
  | [], _ => True
  | st :: r, n => regs.getD (n - 1) 0 = st.eval T x regs ∧ (∀ l ∈ st.forbid, Lin.eval regs l ≠ 0) ∧
      Sem T x regs r (n - 1)

theorem findName_sound {l : PLin} : ∀ {st : List Step} {n i : Nat}, Sem T x regs st n →
    findName l st n = some i → regs.getD i 0 = Lin.eval regs l
  | [], _, _, _, h => by cases h
  | s :: r, n, i, hs, h => by
    unfold findName at h
    split at h
    · cases h
    · rename_i e; cases e
      split at h
      · rename_i e; cases h; subst e; exact hs.1
      · exact findName_sound hs.2.2 h
    · rename_i e; cases e; exact findName_sound hs.2.2 h

theorem eval_take {l : PLin} {n : Nat} (h : l.all (fun e => Nat.blt e.2 n) = true) (e : List A)
    (hn : n ≤ regs.length) : Lin.eval (regs ++ e) l = Lin.eval regs l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c, i⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [Lin.eval, ih h.2, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]

theorem run_snoc (env : List A) (ss : List Step) (s : Step) :
    run T x env (ss ++ [s]) = run T x env ss ++ [s.eval T x (run T x env ss)] := by
  induction ss generalizing env with
  | nil => rfl
  | cons a ss ih => exact ih _

theorem safe_snoc {env : List A} {ss : List Step} {s : Step} (h : Safe T x env (ss ++ [s])) :
    Safe T x env ss ∧ s.Ok T x (run T x env ss) := by
  induction ss generalizing env with
  | nil => exact ⟨trivial, h.1⟩
  | cons a ss ih => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

theorem sem_of_safe : ∀ {st : List Step} {n : Nat}, wf st n = true → Safe T x [] st.reverse →
    (run T x [] st.reverse).length = n ∧ ∀ e, Sem T x (run T x [] st.reverse ++ e) st n
  | [], n, h, _ => ⟨(Nat.eq_of_beq_eq_true h).symm, fun _ => trivial⟩
  | s :: r, n, h, hs => by
    simp only [wf, Bool.and_eq_true, Nat.blt_eq] at h
    rw [List.reverse_cons] at hs ⊢
    obtain ⟨h1, h2⟩ := safe_snoc hs
    obtain ⟨l, ih⟩ := sem_of_safe h.2 h1
    rw [run_snoc]
    refine ⟨by simp [l]; omega, fun e => ?_⟩
    rw [List.append_assoc]
    refine ⟨?_, ?_, ih _⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right l.le, l, Nat.sub_self]
      have hb := h.1.2
      cases s <;> simp only [stepBelow, Bool.false_eq_true, Bool.and_eq_true] at hb
      · rfl
      · exact (eval_take hb.1 _ l.ge).symm
    · have hb := h.1.2
      cases s <;> simp only [stepBelow, Bool.false_eq_true, Bool.and_eq_true] at hb
      · simp [Step.forbid]
      · intro q hq
        rw [eval_take (List.all_eq_true.1 hb.2 q hq) _ l.ge]
        exact h2.1 q hq

end NistP.Link
