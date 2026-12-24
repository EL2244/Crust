import NistP.Kernel.Word
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # The invariant of a program under construction, checked where a plan cuts a loop -/
namespace NistP.Kernel
open Isa.Kernel
open Isa Isa.Sym

def chainOk (base : Nat) : List (Nat × Stmt) → Nat → Bool
  | [], next => Nat.beq next base
  | (i, s) :: r, next => Nat.beq next (i + s.width) && chainOk base r i

theorem chainOk_sound {base} : ∀ {l next}, chainOk base l next = true → Sym.Chain base l next
  | [], _, h => Nat.eq_of_beq_eq_true h
  | _ :: _, _, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, chainOk_sound h.2⟩

def allAt {α : Type} (p : Nat → α → Bool) : Trie α → Nat → Nat → Bool
  | .nil, _, _ => true
  | .node v l r, a, b => v.all (p (a + b)) && (allAt p l a (2 * b) && allAt p r (a + b) (2 * b))

theorem allAt_sound {α : Type} {p : Nat → α → Bool} {x} : ∀ {t a b k}, allAt p t a b = true → 0 < k → Trie.getC t k = some x → p (a + b * k) x = true
  | .node v l r, a, b, k, h, hk, e => by
    simp only [allAt, Bool.and_eq_true] at h
    have two : Nat.shiftRight k 1 = k / 2 := rfl
    have odd : Nat.land k 1 = k % 2 := Nat.and_one_is_mod k
    simp only [Trie.getC, two, odd] at e
    cases e1 : Nat.beq k 1
    · have n1 := Nat.ne_of_beq_eq_false e1
      cases e0 : Nat.beq (k % 2) 0 <;> simp only [e1, e0, cond_true, cond_false] at e
      · have := allAt_sound h.2.2 (by omega) e
        have n0 := Nat.ne_of_beq_eq_false e0
        rwa [show a + b + 2 * b * (k / 2) = a + b * k by rw [Nat.add_assoc, Nat.mul_comm 2 b, Nat.mul_assoc, Nat.add_comm b, ← Nat.mul_succ]; congr 2; omega] at this
      · have n0 := Nat.eq_of_beq_eq_true e0
        have := allAt_sound h.2.1 (by omega) e
        rwa [show a + 2 * b * (k / 2) = a + b * k by rw [Nat.mul_comm 2 b, Nat.mul_assoc]; congr 2; omega] at this
    · simp only [e1, cond_true] at e
      obtain rfl := Nat.eq_of_beq_eq_true e1
      subst e
      simpa using h.1

def index (l : List (Nat × Stmt)) (t : Trie Stmt) : Trie Stmt := l.foldl (fun t e => bif Nat.beq e.2.width 0 then t else t.set e.1 e.2) t

theorem index_mem {i s} : ∀ {l t}, (index l t).get i = some s → (i, s) ∈ l ∨ t.get i = some s
  | [], _, h => .inr h
  | e :: r, t, h => by
    rcases index_mem (l := r) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · cases c : Nat.beq e.2.width 0 <;> simp only [c, cond_true, cond_false] at h
      · rw [Trie.get_set] at h
        split at h
        · cases h; subst i; exact .inl (List.mem_cons_self ..)
        · exact .inr h
      · exact .inr h

def holdsAt (T : Trie Stmt) (i : Nat) (s : Stmt) : Bool := T.get i == some s

def entriesOk (T : Trie Stmt) (memo : Trie (List (Nat × Stmt))) (flags : Trie Stmt) : Bool :=
  allAt (fun _ l => l.all fun e => holdsAt T e.1 e.2) memo 0 1 && allAt (fun k s => holdsAt T (k - 1) s) flags 0 1

theorem inv_of {base next rev memo flags} (c : chainOk base rev next = true) (h : entriesOk (index rev .nil) memo flags = true) :
    Sym.Inv base next rev memo flags := by
  simp only [entriesOk, Bool.and_eq_true] at h
  have mem {i s} (h : holdsAt (index rev .nil) i s = true) : (i, s) ∈ rev := (index_mem (beq_iff_eq.1 h)).resolve_right (by simp)
  have get {α} (t : Trie α) (k) : t.get k = t.getC (k + 1) := by rw [Trie.get, Trie.getR_eq]
  refine ⟨chainOk_sound c, fun k x hx => ?_, fun i s hs => ?_⟩
  · cases g : memo.get k <;> simp only [g, Option.getD] at hx
    · cases hx
    · exact mem (List.all_eq_true.1 (allAt_sound h.1 (Nat.succ_pos k) (get memo k ▸ g)) x hx)
  · have := allAt_sound h.2 (Nat.succ_pos i) (get flags i ▸ hs)
    exact mem (by simpa using this)

open Lean Meta in
initialize holeProver.set fun p => do
  unless p.isAppOfArity ``Sym.Inv 5 do return none
  let plan ← planning.swap none
  try
    let g ← mkFreshExprMVar p
    for h in ← g.mvarId!.applyConst ``inv_of { newGoals := .all } do
      if ← isProp (← h.getType) then unsafe kernelRfl h
    some <$> addThm p (← instantiateMVars g)
  finally planning.set plan

end NistP.Kernel
