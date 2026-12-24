import NistP.Word.Outline
import NistP.Word.NormSound
/-! # Soundness of the check of occurrences -/
namespace NistP.Word
open Isa Isa.Sym

def pullT (σ : Nat → W) (ρ : Trie Atom) : Nat → W := fun i => (ren ρ (.n i)).eval σ

theorem ren_eval (σ : Nat → W) (ρ : Trie Atom) (a : Atom) : (ren ρ a).eval σ = a.eval (pullT σ ρ) := by
  cases a <;> rfl

theorem catNat_ren (σ : Nat → W) (ρ : Trie Atom) : ∀ l : List Slice,
    catNat σ (l.map fun s => ⟨ren ρ s.src, s.lo, s.len⟩) = catNat (pullT σ ρ) l
  | [] => rfl
  | s :: r => by simp [catNat, catNat_ren σ ρ r, ren_eval]

theorem runIs_spec {ρ : Trie Atom} (σ : Nat → W) : ∀ (k i x : Nat), runIs ρ i x k = true →
    ∀ d, d < k → pullT σ ρ (i + d) = σ (x + d)
  | k + 1, i, x, h, d, hd => by
    simp only [runIs, Bool.and_eq_true, beq_iff_eq] at h
    cases d with
    | zero => simp [pullT, h.1, Atom.eval]
    | succ d =>
      have := runIs_spec σ k (i + 1) (x + 1) h.2 d (by omega)
      rwa [show i + 1 + d = i + (d + 1) by omega, show x + 1 + d = x + (d + 1) by omega] at this

theorem sat_ren {F : Calls} {σ ρ} {s : Stmt} {i x : Nat} (hr : runIs ρ i x s.width = true)
    (h : (renStmt ρ s).Sat F σ x) : s.Sat F (pullT σ ρ) i := by
  have m := runIs_spec σ _ _ _ hr
  cases s with
  | op o a b c => simpa only [Stmt.Sat, renStmt, ren_eval, ← show pullT σ ρ i = σ x from m 0 Nat.one_pos] using h
  | cat l =>
    simpa only [Stmt.Sat, renStmt, catEval, catNat_ren, ← show pullT σ ρ i = σ x from m 0 Nat.one_pos] using h
  | sel y alts =>
    simp only [Stmt.Sat, renStmt, ← show pullT σ ρ i = σ x from m 0 Nat.one_pos] at h
    show _ = _
    rw [h, ren_eval σ ρ y, ← ren_eval σ ρ (alts.getD _ _)]
    congr 1
    simp only [List.getD, List.getElem?_map]
    cases alts[(y.eval (pullT σ ρ)).toNat]? <;> rfl
  | app f args k =>
    intro j hj
    rw [m j hj, h j hj]
    simp only [List.map_map, Function.comp_def, ren_eval]
  | assert a => trivial

theorem stmtTrie_sat {F : Calls} {σ} : ∀ (l : List Stmt) (i : Nat) (t : Trie Stmt), Sat F σ i l →
    (∀ x s, t.get x = some s → s.Sat F σ x) → ∀ x s, (stmtTrie l i t).get x = some s → s.Sat F σ x
  | [], _, _, _, h => h
  | s :: r, i, t, hs, h => stmtTrie_sat r _ _ hs.2 fun x s' e => by
    rw [Trie.get_set] at e
    split at e
    · cases e; subst x; exact hs.1
    · exact h x s' e

theorem occurs_sat {F : Calls} {σ g ρ} (hg : ∀ x s, Trie.get g x = some s → Stmt.Sat F σ x s) :
    ∀ (l : List Stmt) (i : Nat) (p : List Nat), occurs g ρ i l p = true → Sat F (pullT σ ρ) i l
  | [], _, _, _ => trivial
  | _ :: _, _, [], h => by simp [occurs] at h
  | s :: r, i, x :: p, h => by
    simp only [occurs, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨sat_ren h.1.2 (hg _ _ h.1.1), occurs_sat hg r _ p h.2⟩

theorem allSome_mem : ∀ {l : List (Option α)} {r : List α}, allSome l = some r → ∀ a ∈ r, some a ∈ l
  | [], _, h, a, ha => by cases h; cases ha
  | none :: _, _, h, _, _ => by cases h
  | some b :: l, r, h, a, ha => by
    simp only [allSome, Option.map_eq_some_iff] at h
    obtain ⟨r', h1, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (allSome_mem h1 a ha)

/-- STATUS: at every occurrence that `sitesOf` accepts, the named nodes of the long function are the value of the
stage at the named arguments. -/
theorem sitesOf_sound {F : Calls} {σ} {g : Fn} {stages l r} (e : sitesOf g stages l = some r)
    (hs : Sat F σ g.nIn g.body) : ∀ s ∈ r, ∃ u, stages[s.1]? = some u ∧
      s.2.2.map (·.eval σ) = u.eval F (s.2.1.map (·.eval σ)) := by
  unfold sitesOf at e
  cases w : stages.all Fn.wf <;> rw [w] at e
  · cases e
  intro s hm
  obtain ⟨o, _, ho⟩ := List.mem_map.1 (allSome_mem e s hm)
  unfold siteOf at ho
  split at ho
  · cases ho
  rename_i u hu
  dsimp only at ho
  rw [Bool.cond_eq_ite] at ho
  split at ho <;> cases ho
  rename_i c
  refine ⟨u, hu, ?_⟩
  have := u.eval_of_sat (List.all_eq_true.1 w u (List.mem_of_getElem? hu))
    (occurs_sat (stmtTrie_sat _ _ _ hs fun _ _ h => by simp at h) _ _ _ c)
  simp only [List.map_map, Function.comp_def, ren_eval]
  exact this.symm

end NistP.Word
