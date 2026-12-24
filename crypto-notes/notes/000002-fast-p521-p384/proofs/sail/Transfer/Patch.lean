import Transfer.Signs
import Isa.Kernel.Meanings
import Isa.Sym.Mem
/-! # The guarded text and its tables, from those of the text by a few changes -/
namespace Compose.Arm
open Isa Isa.Core Isa.Sym

abbrev Changes := List (Nat × Instr)
def patch (l : Changes) (p : Program) : Program := { p with code := l.foldl (fun c e => c.set e.1 e.2) p.code }
def Plan.places (Z : Plan) : List Nat := Z.leave :: Z.enter :: Z.entries ++ Z.sites.flatMap fun z => [z.pac, z.aut, z.back]
def Plan.changes (Z : Plan) (t : Trie Instr) : Option Changes := Z.places.mapM fun i => (t.get i).map fun x => (i, Z.guard i x)
def patchCode (l : Changes) (t : Trie Instr) : Trie Instr := l.foldl (fun t e => t.set e.1 e.2) t
def patchSems (l : List (Nat × Option (Mn × Micro))) (t : Trie (Mn × Micro)) : Trie (Mn × Micro) := l.foldl (fun t e => Trie.setR e.2 t (e.1 + 1)) t

section
variable {α : Type} {x y : Option α}
open Trie
theorem set_path : ∀ f k, 0 < k → k ≤ f → setC x (pathC y f k) k = pathC x f k
  | 0, _, _, _ => by omega
  | f + 1, k, a, b => by
    rw [pathC, pathC]
    cases c : Nat.beq k 1
    · have : k ≠ 1 := Nat.ne_of_beq_eq_false c
      have ih := set_path f (Nat.shiftRight k 1) (show 0 < k / 2 by omega) (show k / 2 ≤ f by omega)
      cases d : Nat.beq (Nat.land k 1) 0 <;> simp only [cond_true, cond_false, setC, c, d, ih]
    · simp only [cond_true, setC, c]
theorem set_set : ∀ (t : Trie α) k, 0 < k → setC x (setC y t k) k = setC x t k
  | .nil, k, a => set_path k k a (Nat.le_refl _)
  | .node v l r, k, a => by
    cases c : Nat.beq k 1
    · have : k ≠ 1 := Nat.ne_of_beq_eq_false c
      have h : 0 < Nat.shiftRight k 1 := show 0 < k / 2 by omega
      cases d : Nat.beq (Nat.land k 1) 0 <;> simp only [cond_true, cond_false, setC, c, d, set_set l _ h, set_set r _ h]
    · simp only [cond_true, setC, c]
theorem set_comm : ∀ (t : Trie α) k j, k ≠ j → getC t k ≠ none → setC y (setC x t k) j = setC x (setC y t j) k
  | .nil, _, _, _, h => absurd rfl h
  | .node v l r, k, j, n, h => by
    have half (e : Nat.beq (Nat.land k 1) 0 = Nat.beq (Nat.land j 1) 0) : Nat.shiftRight k 1 ≠ Nat.shiftRight j 1 := fun q => by
      have p (a : Nat) : Nat.beq (Nat.land a 1) 0 = decide (a % 2 = 0) := by rw [show Nat.land a 1 = a % 2 from Nat.and_one_is_mod a]; cases a % 2 <;> rfl
      rw [p, p, decide_eq_decide] at e; change k / 2 = j / 2 at q; omega
    rw [getC] at h
    cases a : Nat.beq k 1 <;> cases b : Nat.beq j 1 <;> cases c : Nat.beq (Nat.land k 1) 0 <;> cases d : Nat.beq (Nat.land j 1) 0 <;>
      simp only [cond_true, cond_false, setC, a, b, c, d] at h ⊢ <;>
      first | rfl | exact absurd ((Nat.eq_of_beq_eq_true a).trans (Nat.eq_of_beq_eq_true b).symm) n | rw [set_comm _ _ _ (half (c.trans d.symm)) h]
theorem setList_push {x : α} : ∀ (l : List α) (t : Trie α) k j, k < j → t.get k ≠ none → (t.set k x).setList j l = (t.setList j l).set k x
  | [], _, _, _, _, _ => rfl
  | a :: l, t, k, j, n, h => by
    rw [setList, setList, ← setList_push l _ k _ (by omega) (by rwa [get_set, if_neg (by omega)])]
    simp only [Trie.set, Trie.get, setR_eq, getR_eq] at h ⊢; rw [set_comm t _ _ (by omega) h]
theorem setList_set {x : α} : ∀ (l : List α) (t : Trie α) k i, i < l.length → t.setList k (l.set i x) = (t.setList k l).set (k + i) x
  | a :: l, t, k, 0, _ => by
    rw [List.set_cons_zero, setList, setList, show k + 0 = k from rfl, ← setList_push l _ k _ (by omega) (by simp)]
    simp only [Trie.set, setR_eq]; rw [set_set _ _ (by omega)]
  | a :: l, t, k, i + 1, h => by rw [List.set_cons_succ, setList, setList, setList_set l _ _ i (by simpa using h), Nat.add_right_comm]; rfl
end

theorem meanings_path : ∀ f k, (Trie.pathC o f k).meanings = Trie.pathC (o.bind meaning) f k
  | 0, _ => rfl
  | f + 1, k => by
    rw [Trie.pathC, Trie.pathC]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp only [cond_true, cond_false, Trie.meanings, meanings_path f, Option.bind_none]
theorem meanings_set : ∀ (t : Trie Instr) k, (Trie.setC o t k).meanings = Trie.setC (o.bind meaning) t.meanings k
  | .nil, k => meanings_path k k
  | .node v l r, k => by
    rw [Trie.meanings, Trie.setC, Trie.setC]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp only [cond_true, cond_false, Trie.meanings, meanings_set l, meanings_set r]
theorem sems_eq {l : Changes} (h : s = t.meanings) (e : l.map (fun e => (e.1, meaning e.2)) = m) : patchSems m s = (patchCode l t).meanings := by
  subst e
  induction l generalizing s t with
  | nil => exact h
  | cons a l ih => exact ih (s := Trie.setR (meaning a.2) s (a.1 + 1)) (t := t.set a.1 a.2) (by simp only [h, Trie.set, Trie.setR_eq, meanings_set]; rfl)
theorem code_eq {l : Changes} {c : List Instr} (h : ∀ e ∈ l, e.1 < c.length) : patchCode l (Trie.ofList c) = Trie.ofList (l.foldl (fun c e => c.set e.1 e.2) c) := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ← ih fun e m => by simpa using h e (.tail _ m), Trie.ofList, Trie.ofList, setList_set _ _ _ _ (h a (.head _)), Nat.zero_add]; rfl

variable {Z : Plan} {p : Program} {l : Changes}
theorem mapM_mem {g : Nat → Option Instr} {f : Nat → Instr → Instr} : ∀ {k : List Nat} {l : Changes}, k.mapM (fun i => (g i).map fun x => (i, f i x)) = some l → (∀ e ∈ l, ∃ x, g e.1 = some x ∧ e.2 = f e.1 x) ∧ l.map (·.1) = k
  | [], _, h => by rw [List.mapM_nil] at h; exact Option.some.inj h ▸ ⟨fun _ m => (List.not_mem_nil m).elim, rfl⟩
  | i :: k, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨x, a, rfl⟩, r, b, rfl⟩ := h
    exact ⟨List.forall_mem_cons.2 ⟨⟨x, a, rfl⟩, (mapM_mem b).1⟩, congrArg (i :: ·) (mapM_mem b).2⟩
theorem changes_mem (h : Z.changes (Trie.ofList p.code) = some l) : (∀ e ∈ l, ∃ x, p.code[e.1]? = some x ∧ e.2 = Z.guard e.1 x) ∧ l.map (·.1) = Z.places := by
  simpa only [Trie.get_ofList] using mapM_mem h
theorem trie_eq {t} (e : t = Trie.ofList p.code) (h : Z.changes t = some l) : patchCode l t = Trie.ofList (patch l p).code := by
  subst e; exact code_eq fun e m => let ⟨_, a, _⟩ := (changes_mem h).1 e m; (List.getElem?_eq_some_iff.1 a).1
theorem patch_at {f : Nat → Option Instr} {c : List Instr} (h : ∀ e ∈ l, e.1 < c.length ∧ f e.1 = some e.2) (i) : (l.foldl (fun c e => c.set e.1 e.2) c)[i]? = if i ∈ l.map (·.1) then f i else c[i]? := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih fun e m => by simpa using h e (.tail _ m)]
    have := h a (.head _)
    by_cases x : i ∈ l.map (·.1) <;> by_cases y : i = a.1 <;> simp_all [List.getElem?_set, eq_comm]
theorem guarded_eq {t} (e : t = Trie.ofList p.code) (h : Z.changes t = some l) : Z.guarded p = patch l p := by
  subst e
  obtain ⟨a, b⟩ := changes_mem h
  unfold Plan.guarded patch; congr 1; apply List.ext_getElem?; intro i
  rw [patch_at (f := fun i => p.code[i]?.map (Z.guard i)) (fun e m => let ⟨x, q, r⟩ := a e m; ⟨(List.getElem?_eq_some_iff.1 q).1, by rw [q, r]; rfl⟩), b, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
  split
  · rfl
  · rename_i n
    have : Z.special i = false ∧ Z.backs i = false := by
      simp only [Plan.places, List.mem_cons, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and, List.not_mem_nil, or_false, List.cons_append] at n
      simp only [Plan.special, Plan.backs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false, List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq, not_or]
      exact ⟨⟨⟨⟨n.1, n.2.1⟩, n.2.2.1⟩, fun z m => ⟨Ne.symm (n.2.2.2 z m).1, Ne.symm (n.2.2.2 z m).2.1⟩⟩, fun z m => Ne.symm (n.2.2.2 z m).2.2⟩
    cases p.code[i]? <;> simp [Plan.guard, this]

end Compose.Arm
