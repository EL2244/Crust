import NistP.Small.Check.Routine
import NistP.Small.Routine.Parts
import NistP.Small.Tuned.Glue
import NistP.Cert.Shell.P384.Defs
/-! # What the handlers compute around the routines -/
namespace NistP.Small.X86
open Isa Isa.Sym NistP.Word Isa.Word NistP.Small.Inv NistP.Shell
open Tuned (none' seg_words val_number sub_words words_all)
set_option maxHeartbeats 400000
set_option exponentiation.threshold 700

/-- How the routines hold coordinates: canonical as inputs, loose as results. -/
structure Limbs (C : Curve) where
  w : ℕ
  can : List W → Prop
  loose : List W → Prop
  fe : List W → C.F
def limbs521 : Limbs NistP.P521 := { w := 9, can := P521.Can, loose := P521.Cls 8, fe := P521.fe }
def limbs384 : Limbs NistP.P384 := ⟨6, P384.Can, P384.Cls 8, P384.fe⟩

variable {C : Curve}

def Coords.Of : Coords → C.Point → (ℕ → C.F) → Prop
  | .jac, P, t => Rep.jac P (t 0) (t 1) (t 2)
  | .hom, P, t => ∃ a b, IsAff P a b ∧ t 2 ≠ 0 ∧ t 0 = a * t 2 ∧ t 1 = b * t 2

namespace Routine
variable (r : Routine) (L : Limbs C)

def part (y : List W) (j : ℕ) : List W := sub y (r.w * j) r.w

/-- For a scalar k in range, and G or a point P in Jacobian coordinates (over 1 if pub), the results are coordinates of [k]P. -/
def Multiplies (f : List W → List W) : Prop := ∀ x (P : C.Point), 0 < wv (sub x 0 L.w) → wv (sub x 0 L.w) < C.n →
  (if r.point then (∀ j ∈ if r.pub then [1, 2] else [1, 2, 3], L.can (sub x (L.w * j) L.w)) ∧ Coords.Of .jac P fun j => if r.pub ∧ j = 2 then 1 else L.fe (sub x (L.w * (j + 1)) L.w) else P = C.G) →
  (∀ j < 3, L.loose (r.part (f x) j)) ∧ r.form.Of ((wv (sub x 0 L.w) : C.S) • P) fun j => L.fe (r.part (f x) j)

/-- The routine meets the contract of a System V function on words, for a function that multiplies. -/
def Provided (env : Isa.Core.Env) (p : Isa.Core.Program) : Prop := ∃ f, r.Multiplies L f ∧ ∀ F : Calls, F.fn 0 = f → (r.use p).Valid env p F

structure Converts (l : Parts) : Prop where
  leaves : callsBelow 0 l.scalar.body ∧ callsBelow 0 l.limbs.body ∧ callsBelow 0 l.words.body
  sizes : l.scalar.outs.length = L.w ∧ l.limbs.outs.length = L.w ∧ l.words.outs.length = 9
  scalar : ∀ k : List W, k.length = 9 → number k < C.n → wv (l.scalar.eval none' (-1 :: k)) = number k
  limbs : ∀ x : List W, x.length = 9 → number x < C.p → L.can (l.limbs.eval none' x) ∧ L.fe (l.limbs.eval none' x) = number x
  words : ∀ y : List W, y.length = L.w → L.loose y → number (l.words.eval none' y) < 2 * C.p ∧ (number (l.words.eval none' y) : C.F) = L.fe y

theorem scalar_ok {k : List W} (l : k.length = 9) : cut.scalar.eval none' (-1 :: k) = k := by
  let F : Calls := ⟨fun _ => cut.scalar.eval none', fun _ _ => True⟩
  have i : Inlines F (Trie.nil.set 1 cut.scalar) := fun i g e x => by
    simp only [Trie.get_set] at e
    split at e; · cases e; exact (eval_congr (k := 0) (by decide +kernel) (fun _ c => absurd c (Nat.not_lt_zero _)) x).1
    simp at e
  have e := sameFn_sound (f := ⟨9, [.app 1 (.c (-1) :: nodes 0 9) 9], nodes 9 9⟩) (g := ⟨9, [], nodes 0 9⟩) (d := 2) i (by decide +kernel) k
  obtain ⟨σ, s, a, z⟩ := opened (F := F) ⟨9, [.app 1 (.c (-1) :: nodes 0 9) 9], nodes 9 9⟩ k (by decide) l
  obtain ⟨τ, -, b, y⟩ := opened (F := F) ⟨9, [], nodes 0 9⟩ k (by decide) l
  rw [z, y] at e
  simp only [Sat, Stmt.Sat, List.map_cons, nodes_eval, evC, F] at s a b e
  rw [← b, ← seg_of s.1 rfl, ← a] at e
  exact e

theorem conv521 : Converts limbs521 parts521 :=
  ⟨by decide +kernel, ⟨rfl, rfl, rfl⟩, fun k l _ => (congrArg wv (scalar_ok l)).trans (val_number k),
    fun _ l h => ⟨(Tuned.limbs_ok l h).1, congrArg Nat.cast (Tuned.limbs_ok l h).2⟩, fun _ => Tuned.words_ok⟩

theorem six {x : List W} (l : x.length = 9) (h : number x < 2 ^ 384) : wv (x.take 6) = number x := by
  obtain ⟨a, b, c, d, e, f, g, k, i, rfl⟩ := nine l
  simp only [number, List.take, val] at h ⊢
  omega

theorem conv384 : Converts limbs384 parts384 := by
  have p : NistP.P384.p < 2 ^ 384 ∧ 2 ^ 384 ≤ 2 * NistP.P384.p := by decide +kernel
  refine ⟨by decide +kernel, ⟨rfl, rfl, rfl⟩, fun k l h => ?_, fun x l h => ?_, fun y l _ => ?_⟩
  · rw [← six l (h.trans (NistP.P384.n_lt_p.trans p.1)), ← congrArg (List.take 6) (scalar_ok l)]
    exact congrArg wv (List.map_take ..)
  · have : parts384.limbs.eval none' x = x.take 6 := by obtain ⟨a, b, c, d, e, f, g, k, i, rfl⟩ := nine l; rfl
    have v := six l (h.trans p.1)
    rw [this]; exact ⟨v.trans_lt h, congrArg Nat.cast v⟩
  · match y, l with
    | [a, b, c, d, e, f], _ =>
      have : number (parts384.words.eval none' [a, b, c, d, e, f]) = wv [a, b, c, d, e, f] := by
        show number [a, b, c, d, e, f, 0, 0, 0] = _
        simp [number, val]
      have lt := number_lt [a, b, c, d, e, f]
      rw [← val_number] at lt
      rw [this]; exact ⟨lt.trans_le p.2, rfl⟩

def calls (l : Parts) (f : List W → List W) : Calls :=
  ⟨fun | 0 => f | 1 => l.scalar.eval none' | 2 => l.limbs.eval none' | _ => l.words.eval none', fun _ _ => True⟩

variable {r L} {l : Parts} {f : List W → List W}

theorem inlines (c : Converts L l) (f) : Inlines (calls l f) l.trie := fun i g e x => by
  have k (h : Fn) (c : callsBelow 0 h.body) : h.eval none' x = h.eval (calls l f) x := (eval_congr c (fun _ c => absurd c (Nat.not_lt_zero _)) x).1
  simp only [Parts.trie, Trie.get_set] at e
  split at e; · cases e; subst_vars; exact k _ c.leaves.2.2
  split at e; · cases e; subst_vars; exact k _ c.leaves.2.1
  split at e; · cases e; subst_vars; exact k _ c.leaves.1
  simp at e

/-- Coordinate j, from ok with the scalar and from the coordinates of the point -/
def around (r : Routine) (l : Parts) (f : List W → List W) (k : List W) (pt : ℕ → List W) (j : ℕ) : List W :=
  l.words.eval none' (r.part (f (l.scalar.eval none' k ++ if r.point then l.limbs.eval none' (pt 0) ++ (l.limbs.eval none' (pt 1) ++ if r.pub then [] else l.limbs.eval none' (pt 2)) else [])) j)


theorem words_seg {σ a k s n} (h : s + n ≤ k) : words (Inv.seg σ a k) (List.range' s n) = Inv.seg σ (a + s) n := by
  refine List.ext_getElem (by simp [words]) fun i u v => ?_
  have : i < n := by simpa using v
  simp [Inv.seg, words, show s + i < k by omega, Nat.add_assoc]

theorem fn_eval (c : Converts L l) (w : r.w = L.w ∧ r.w ≤ 9) (wf : wfBody r.fn.nIn r.fn.body) (x) {j} (hj : j < 3) :
    words (r.fn.eval (calls l f) x) (List.range' (9 * j) 9) = around r l f (words x (List.range' 0 10)) (fun i => words x (List.range' (11 + 9 * i) 9)) j := by
  obtain ⟨σ, s, e, z⟩ := opened (F := calls l f) r.fn (words x (List.range r.nArg)) wf (by simp [words, fn])
  rw [← eval_cut, show r.fn.nIn = r.nArg from rfl, z]
  have la (y) : (l.scalar.eval none' y).length = r.w := by simp [Fn.eval, c.sizes.1, w.1]
  have lb (y) : (l.limbs.eval none' y).length = r.w := by simp [Fn.eval, c.sizes.2.1, w.1]
  have lc (y) : (l.words.eval none' y).length = 9 := by simp [Fn.eval, c.sizes.2.2]
  have tail {a} (h : Sat (calls l f) σ a (.app 0 (nodes r.nArg (r.w * r.ins)) (3 * r.w) :: [0, 1, 2].map fun j => .app 3 (nodes (a + r.w * j) r.w) 9)) :
      words ((nodes (a + (3 * r.w)) 27).map (·.eval σ)) (List.range' (9 * j) 9) = l.words.eval none' (r.part (f (Inv.seg σ r.nArg (r.w * r.ins))) j) := by
    simp only [List.map, Sat, Stmt.Sat, Stmt.width, nodes_eval] at h
    have q : r.part (f (Inv.seg σ r.nArg (r.w * r.ins))) j = Inv.seg σ (a + r.w * j) r.w := by
      rw [part, sub_words]
      refine List.ext_getElem (by simp [words]) fun n u v => ?_
      have : n < r.w := by simpa using v
      simpa [Inv.seg, words, Nat.add_assoc, calls] using (h.1 (r.w * j + n) (by nlinarith)).symm
    rw [nodes_eval, words_seg (by omega), q]
    interval_cases j
    exacts [(seg_of h.2.1 (lc ..)).symm, (seg_of h.2.2.1 (lc ..)).symm, (seg_of h.2.2.2.1 (lc ..)).symm]
  unfold around
  cases hp : r.point <;> simp only [fn, nArg, ins, hp, Bool.false_eq_true, if_true, if_false, List.map, List.cons_append, List.nil_append, List.append_nil, Nat.mul_one] at s e tail ⊢
  · obtain ⟨a, t⟩ := s
    simp only [Stmt.Sat, Stmt.width, nodes_eval, calls] at a
    rw [tail (by simpa only [Stmt.width] using t), ← seg_words e (by omega), seg_of a (la _)]
  cases hq : r.pub <;> simp only [hq, Bool.false_eq_true, if_true, if_false, List.map, List.cons_append, List.nil_append, List.append_nil] at s tail ⊢; swap
  · obtain ⟨a, b, c, t⟩ := s
    simp only [Stmt.Sat, Stmt.width, nodes_eval, calls] at a b c
    rw [tail (by simpa only [Stmt.width, show 38 + r.w + r.w + r.w = 38 + r.w * 3 by omega] using t), ← seg_words e (by omega), ← seg_words e (by omega), ← seg_words e (by omega),
      seg_of a (la _), seg_of b (lb _), seg_of c (lb _), ← seg_add (38 + r.w), ← seg_add 38, show r.w + (r.w + r.w) = r.w * 3 by omega]
  · obtain ⟨a, b, c, d, t⟩ := s
    simp only [Stmt.Sat, Stmt.width, nodes_eval, calls] at a b c d
    rw [tail (by simpa only [Stmt.width, show 38 + r.w + r.w + r.w + r.w = 38 + r.w * 4 by omega] using t), ← seg_words e (by omega), ← seg_words e (by omega), ← seg_words e (by omega), ← seg_words e (by omega),
      seg_of a (la _), seg_of b (lb _), seg_of c (lb _), seg_of d (lb _), ← seg_add (38 + r.w + r.w), ← seg_add (38 + r.w), ← seg_add 38, show r.w + (r.w + (r.w + r.w)) = r.w * 4 by omega]

theorem words_left {a b : List W} {s n} (h : s + n ≤ a.length) : words (a ++ b) (List.range' s n) = words a (List.range' s n) :=
  List.map_congr_left fun i hi => by have := List.mem_range'_1.1 hi; simp [List.getElem?_append_left (show i < a.length by omega)]
theorem words_right {a b : List W} {s n} : words (a ++ b) (List.range' (a.length + s) n) = words b (List.range' s n) := by
  refine List.ext_getElem (by simp [words]) fun i u v => ?_
  simp [words, List.getElem?_append_right, Nat.add_assoc]
theorem words_whole {a : List W} {n} (h : a.length = n) : words a (List.range' 0 n) = a := by rw [← List.range_eq_range', words_all h]

/-- With ok set and a scalar in range, the numbers lie below 2p and are coordinates of the multiple. -/
theorem around_ok (c : Converts L l) (w : r.w = L.w) (hf : r.Multiplies L f) {k : List W} {pt : ℕ → List W} (lk : k.length = 9) (lp : ∀ i, (pt i).length = 9) (k0 : 0 < number k) (k1 : number k < C.n)
    {P : C.Point} (hP : if r.point then (∀ i < 3, number (pt i) < C.p) ∧ Coords.Of .jac P fun i => number (pt i) else P = C.G) (one : r.pub → number (pt 2) = 1) :
    (∀ j < 3, number (around r l f (-1 :: k) pt j) < 2 * C.p) ∧ ∃ t : ℕ → C.F, (∀ j < 3, (number (around r l f (-1 :: k) pt j) : C.F) = t j) ∧ r.form.Of ((number k : C.S) • P) t := by
  have la (y) : (l.scalar.eval none' y).length = L.w := by simp [Fn.eval, c.sizes.1]
  have lb (y) : (l.limbs.eval none' y).length = L.w := by simp [Fn.eval, c.sizes.2.1]
  unfold around
  generalize hx : (_ ++ _ : List W) = x
  have s : wv (sub x 0 L.w) = number k := by rw [sub_words, ← hx, words_left (by rw [la]; omega), words_whole (la _), c.scalar k lk k1]
  have := hf x P (s ▸ k0) (s ▸ k1) (by
    split <;> rename_i e <;> simp only [e, if_true, Bool.false_eq_true, if_false] at hP hx
    swap; · exact hP
    have g (a b : List W) (la : a.length = L.w) (s) : words (a ++ b) (List.range' (L.w * (s + 1)) L.w) = words b (List.range' (L.w * s) L.w) := by
      rw [Nat.mul_succ, Nat.add_comm, ← words_right (a := a) (b := b), la]
    have e0 : sub x (L.w * (0 + 1)) L.w = l.limbs.eval none' (pt 0) := by rw [sub_words, ← hx, g _ _ (la _), Nat.mul_zero, words_left (by rw [lb]; omega), words_whole (lb _)]
    have e1 : sub x (L.w * (1 + 1)) L.w = l.limbs.eval none' (pt 1) := by rw [sub_words, ← hx, g _ _ (la _), g _ _ (lb _) 0, Nat.mul_zero, words_left (by rw [lb]; omega), words_whole (lb _)]
    have q (i) (h : i < 3) := c.limbs _ (lp i) (hP.1 i h)
    cases hq : r.pub <;> simp only [hq, Bool.false_eq_true, if_true, if_false, false_and, true_and] at hx ⊢; swap
    · refine ⟨by simp only [List.forall_mem_cons]; exact ⟨e0 ▸ (q 0 (by decide)).1, e1 ▸ (q 1 (by decide)).1, nofun⟩, ?_⟩
      simpa only [Coords.Of, e0, e1, (q 0 (by decide)).2, (q 1 (by decide)).2, one hq, Nat.cast_one, Nat.reduceEqDiff, if_true, if_false] using hP.2
    have e2 : sub x (L.w * (2 + 1)) L.w = l.limbs.eval none' (pt 2) := by rw [sub_words, ← hx, g _ _ (la _), g _ _ (lb _) 1, g _ _ (lb _) 0, Nat.mul_zero, words_whole (lb _)]
    refine ⟨by simp only [List.forall_mem_cons]; exact ⟨e0 ▸ (q 0 (by decide)).1, e1 ▸ (q 1 (by decide)).1, e2 ▸ (q 2 (by decide)).1, nofun⟩, ?_⟩
    simp only [Coords.Of, e0, e1, e2, (q 0 (by decide)).2, (q 1 (by decide)).2, (q 2 (by decide)).2]
    exact hP.2)
  rw [s] at this
  have one (j) (hj : j < 3) : number (l.words.eval none' (r.part (f x) j)) < 2 * C.p ∧ (number (l.words.eval none' (r.part (f x) j)) : C.F) = L.fe (r.part (f x) j) := by
    exact c.words _ (by simp [part, sub_words, words, w]) (this.1 j hj)
  exact ⟨fun j hj => (one j hj).1, _, fun j hj => (one j hj).2, this.2⟩

end Routine
end NistP.Small.X86
