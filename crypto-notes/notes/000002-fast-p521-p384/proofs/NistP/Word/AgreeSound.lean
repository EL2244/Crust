import NistP.Word.Agree
import NistP.Word.NormSound
/-! # Soundness of the comparison of tables -/
namespace NistP.Word
open Isa Isa.Sym

theorem renCalls_eval (G H : Calls) (r : Nat → Nat) (h : ∀ j, G.fn (r j) = H.fn j) (f : Fn) (x : List W) :
    (f.renCalls r).eval G x = f.eval H x := by
  have : ∀ (l : List Stmt) (v : Array W), (l.map (renCall r)).foldl (Stmt.exec G.fn) v = l.foldl (Stmt.exec H.fn) v := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons s l ih =>
      intro v
      have : Stmt.exec G.fn v (renCall r s) = Stmt.exec H.fn v s := by
        cases s <;> simp only [renCall, Stmt.exec, h]
      simp only [List.map_cons, List.foldl_cons, this, ih]
  simp only [Fn.eval, Fn.nodes, Fn.renCalls, this]

theorem without_get (π : List (Nat × Nat)) : ∀ (t : Table) (k j : Nat),
    (without π t k)[j]? = t[j]?.map fun e => bif (π.lookup (k + j)).isSome then none else e
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: r, k, j + 1 => by
    simp only [without, List.getElem?_cons_succ, without_get π r (k + 1) j, Nat.add_assoc, Nat.add_comm 1 j]

theorem addAll_inlines {G : Calls} {key r p} : ∀ (t : Table) (k : Nat) (m : Trie Fn), Inlines G m →
    (∀ j f, t[j]? = some (some f) → ∀ x, G.fn (key (k + j)) x = (f.renCalls r).eval G x) → Inlines G (addAll key r p t k m)
  | [], _, _, hm, _ => hm
  | none :: l, k, m, hm, h => addAll_inlines l (k + 1) m hm fun j f e => by
      have := h (j + 1) f (by simpa using e); rwa [show k + (j + 1) = k + 1 + j by omega] at this
  | some g :: l, k, m, hm, h => by
    refine addAll_inlines l (k + 1) _ ?_ fun j f e => by
      have := h (j + 1) f (by simpa using e); rwa [show k + (j + 1) = k + 1 + j by omega] at this
    cases p k
    · exact hm
    · intro i f e
      rw [Bool.cond_true, Trie.get_set] at e
      split at e
      · cases e; subst i; exact h 0 g rfl
      · exact hm i f e

theorem along₀_mapped {F : Calls} {t π j i} (h : π.lookup j = some i) : (along₀ F t π).fn j = F.fn i := by
  have := (close_open ⟨fun j => F.fn ((π.lookup j).getD 0), fun _ _ => True⟩ (without π t 0) j fun f e => by
    rw [without_get, Nat.zero_add, h] at e
    cases hj : t[j]? <;> simp [hj] at e).1
  simpa [along₀, h] using this

theorem agree_fn {F : Calls} {s t π} (hs : Implements F s) (e : agree s t π = true) :
    ∀ j g, t[j]? = some (some g) → ∀ x, (along₀ F t π).fn j x = g.eval (along₀ F t π) x := by
  simp only [agree, Bool.and_eq_true] at e
  obtain ⟨⟨w, w'⟩, e⟩ := e
  let H := along₀ F t π
  let G : Calls := ⟨fun n => if n % 2 = 0 then F.fn (n / 2) else H.fn (n / 2), fun _ _ => True⟩
  have g0 : ∀ i, G.fn (2 * i) = F.fn i := fun i => by simp [G]
  have g1 : ∀ j, G.fn (2 * j + 1) = H.fn j := fun j => by
    simp [G, show (2 * j + 1) / 2 = j by omega]
  have gj : ∀ j, G.fn (joint π j) = H.fn j := fun j => by
    unfold joint
    split
    · rename_i i h; rw [g0, along₀_mapped h]
    · exact g1 j
  have rest : ∀ j f, (without π t 0)[j]? = some (some f) → ∀ x, H.fn j x = f.eval H x := fun j f h x =>
    (close_implements _ _ w' j f h x).1
  have inl : Inlines G (jointTrie s t π) :=
    addAll_inlines _ _ _ (addAll_inlines _ _ _ (Inlines.nil G) fun j f h x => by
        rw [Nat.zero_add, g1, renCalls_eval G H _ gj, rest j f h]) fun i f h x => by
      rw [Nat.zero_add, g0, renCalls_eval G F _ g0, (hs i f h x).1]
  intro j g hj x
  cases hp : π.lookup j with
  | none => exact rest j g (by rw [without_get, Nat.zero_add, hp, hj]; rfl) x
  | some i =>
    have a := allBelow_spec e j (List.getElem?_eq_some_iff.1 hj).1
    simp only [agreeAt, hj, hp] at a
    split at a
    · rename_i f hf
      have := sameFn_sound inl a x
      rw [renCalls_eval G F _ g0, renCalls_eval G H _ gj] at this
      rw [along₀_mapped hp, (hs i f hf x).1, this]
    · cases a

theorem agree_wf {s t π} (e : agree s t π = true) : wfTable 0 t = true := by
  simp only [agree, Bool.and_eq_true] at e
  exact e.1.1

theorem agree_sound {F : Calls} {s t π} (e : agree s t π = true) : Implements (along F t π) t :=
  close_implements _ _ (agree_wf e)

theorem along_fn {F : Calls} {s t π} (hs : Implements F s) (e : agree s t π = true) (j : Nat) :
    (along F t π).fn j = (along₀ F t π).fn j := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    by_cases h : ∃ g, t[j]? = some (some g)
    · obtain ⟨g, hg⟩ := h
      funext x
      have c := (wfTable_get t 0 (agree_wf e) j g hg).2
      rw [Nat.zero_add] at c
      rw [(agree_sound e j g hg x).1, agree_fn hs e j g hg x]
      simp only [Fn.eval, Fn.nodes, exec_congr ih g.body _ c]
    · exact (close_open _ _ j fun g hg => h ⟨g, hg⟩).1

/-- STATUS: if the check `agree` accepts, a meaning of the first table gives a meaning of the second one
(`agree_sound`) in which related functions are equal. -/
theorem along_mapped {F : Calls} {s t π j i} (hs : Implements F s) (e : agree s t π = true) (h : π.lookup j = some i) :
    (along F t π).fn j = F.fn i := (along_fn hs e j).trans (along₀_mapped h)

/-- A table with a definition for a function that another leaves open. -/
theorem Implements.unset {F : Calls} {t : Table} {j : Nat} {f : Fn} (h : Implements F (t.set j (some f)))
    (o : t[j]? = some none) : Implements F t := fun i g e => h i g (by
  rw [List.getElem?_set_ne (fun c => by subst c; rw [o] at e; cases e), e])

end NistP.Word
