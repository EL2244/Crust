import NistP.GoSmall.Asm.Look
import NistP.GoSmall.Check.Linear
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring
/-! # The proof of the checks of Check/Linear.lean -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym

def sumOf (x : Nat → W) : List (Nat × W) → W
  | [] => 0
  | e :: r => e.2 * x e.1 + sumOf x r

def Lin.val (x : Nat → W) (a : Lin) : W := a.1 + sumOf x a.2

theorem put_val (x : Nat → W) (i : Nat) (c : W) : ∀ l, sumOf x (put i c l) = c * x i + sumOf x l
  | [] => by unfold put; split <;> simp [sumOf, *]
  | (j, d) :: r => by
    unfold put
    split
    · rename_i e
      subst e
      split
      · rename_i z; simp only [sumOf]; rw [← add_assoc, ← add_mul, z]; simp
      · simp only [sumOf]; ring
    · split
      · split <;> simp [sumOf, *]
      · simp only [sumOf, put_val x i c r]; ring

theorem Lin.add_val (x : Nat → W) (a : Lin) (s : W) (b : Lin) : (a.add s b).val x = a.val x + s * b.val x := by
  have : ∀ l : List (Nat × W), sumOf x (l.foldr (fun e l => put e.1 (s * e.2) l) a.2) = sumOf x a.2 + s * sumOf x l := fun l => by
    induction l with
    | nil => simp [sumOf]
    | cons e r ih => simp only [List.foldr_cons, put_val, ih, sumOf]; ring
  simp only [Lin.val, Lin.add, this]; ring

def Good (x σ : Nat → W) (t : Trie Lin) : Prop := ∀ i l, t.get i = some l → σ i = l.val x

theorem Good.set {x σ t i l} (h : Good x σ t) (e : σ i = Lin.val x l) : Good x σ (t.set i l) := fun j m g => by
  rw [Trie.get_set] at g
  split at g
  · cases g; subst_vars; exact e
  · exact h j m g

theorem atomLin_val {x σ t a l} (h : Good x σ t) (e : atomLin t a = some l) : a.eval σ = l.val x := by
  cases a with
  | c v => cases e; simp [Atom.eval, Lin.val, sumOf]
  | n i => exact h i l e

theorem bodyLin_good {F x σ} : ∀ (l : List Stmt) (i t t'), Good x σ t → Sat F σ i l → bodyLin l i t = some t' → Good x σ t'
  | [], _, _, _, h, _, e => by cases e; exact h
  | s :: r, i, t, t', h, S, e => by
    unfold bodyLin at e
    split at e
    · rename_i e'; cases e'
    all_goals try (cases e; done)
    all_goals
      rename_i e'
      obtain ⟨rfl, rfl⟩ := List.cons.inj e'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨a, ha, b, hb, e⟩ := e
      refine bodyLin_good _ _ _ _ (h.set ?_) S.2 e
      rw [Lin.add_val, ← atomLin_val h ha, ← atomLin_val h hb, show σ _ = _ from S.1]
      simp only [Op.eval]; ring

theorem inputs_good {x σ} : ∀ n, (∀ i, i < n → σ i = x i) → Good x σ (inputs n)
  | 0, _ => fun _ _ h => by simp [inputs] at h
  | n + 1, h => (inputs_good n fun i hi => h i (by omega)).set (by simp [Lin.val, sumOf, h])

theorem linear_sound {f n want} (h : linear f n want = true) (F : Calls) (x : List W) (j : Nat) (hj : j < n) :
    (f.eval F x).getD j 0 = (want j).val (x.getD · 0) := by
  simp only [linear, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨w, t, e, len, h⟩ := h
  have := atomLin_val (bodyLin_good _ _ _ _ (inputs_good _ (f.nodes_in F x)) (f.nodes_sat F x w) e)
    (h (f.outs[j], j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _)))
  rw [Lin.add_val, one_mul, show Lin.val _ (0, []) = 0 by simp [Lin.val, sumOf], zero_add] at this
  rw [← this]
  simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (len ▸ hj)]
  rfl

end NistP.GoSmall.Asm
