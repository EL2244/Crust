import NistP.Small.Check.Sums
import NistP.Word.NormSound
/-! # The order of sums does not matter -/
namespace NistP.Small.Sums
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ τ : Nat → W} {k : Nat} {m : Trie (List Term)}

def val (τ : Nat → W) : List Term → W
  | [] => 0
  | t :: r => t.2.eval τ + val τ r

def Holds (F : Calls) (τ : Nat → W) (b : New) : Prop := ∀ e ∈ b.2, e.2.Sat F τ e.1

theorem val_insert (t : Term) : ∀ l, val τ (insert t l) = t.2.eval τ + val τ l
  | [] => rfl
  | u :: r => by
    unfold insert
    cases Nat.ble t.1 u.1
    · simp only [cond_false, val, val_insert t r]; ac_rfl
    · rfl

theorem val_merge : ∀ (b a : List Term), val τ (merge a b) = val τ a + val τ b
  | [], _ => (BitVec.add_zero _).symm
  | t :: r, a => by simp only [merge, val_merge r, val_insert, val]; ac_rfl

theorem chain_val : ∀ (l : List Term) (t b), Holds F τ (chain t b l).2 → Holds F τ b ∧ (chain t b l).1.2.eval τ = t.2.eval τ + val τ l
  | [], _, _, h => ⟨h, (BitVec.add_zero _).symm⟩
  | u :: r, t, b, h => by
    obtain ⟨h1, h2⟩ := chain_val r _ _ h
    refine ⟨fun e he => h1 e (.tail _ he), h2.trans ?_⟩
    have : τ b.1 = t.2.eval τ + u.2.eval τ := h1 _ (.head _)
    simp only [Atom.eval, this, val, BitVec.add_assoc]

theorem total_val : ∀ (l : List Term) (b), Holds F τ (total b l).2 → Holds F τ b ∧ (total b l).1.2.eval τ = val τ l
  | [], _, h => ⟨h, rfl⟩
  | _ :: r, _, h => chain_val r _ _ h

/-- The old nodes below i are the sums of their terms. -/
def Maps (σ τ : Nat → W) (k : Nat) (m : Trie (List Term)) (i : Nat) : Prop := ∀ j, j < i → σ j = val τ (terms k m (.n j))

theorem terms_val {i} (h : Maps σ τ k m i) : ∀ {a : Atom}, a.lt i = true → a.eval σ = val τ (terms k m a)
  | .c _, _ => (BitVec.add_zero _).symm
  | .n j, l => h j (of_decide_eq_true l)

theorem totals_val {i} (M : Maps σ τ k m i) : ∀ (l : List Atom) (b), l.all (·.lt i) = true → Holds F τ (totals k m l b).2 →
    Holds F τ b ∧ ((totals k m l b).1.map (·.2)).map (·.eval τ) = l.map (·.eval σ)
  | [], _, _, h => ⟨h, rfl⟩
  | a :: r, b, w, h => by
    simp only [List.all_cons, Bool.and_eq_true] at w
    obtain ⟨h1, h2⟩ := totals_val M r _ w.2 h
    obtain ⟨h3, h4⟩ := total_val _ _ h1
    exact ⟨h3, by simp only [totals, List.map_cons, h2, h4, terms_val M w.1]⟩

theorem totals_holds : ∀ (l : List Atom) (b), Holds F τ (totals k m l b).2 → Holds F τ b
  | [], _, h => h
  | _ :: r, _, h => (total_val _ _ (totals_holds r _ h)).1

theorem slices_val : ∀ (s : List Slice) (l : List Term), (l.map (·.2)).map (·.eval τ) = (s.map (·.src)).map (·.eval σ) → catNat τ (slices s l) = catNat σ s
  | [], _, _ => by simp [slices, catNat]
  | _ :: _, [], h => nomatch h
  | s :: r, t :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [slices, catNat, h.1, slices_val r l h.2]

theorem onto_val {s : Stmt} {l i n} (e : (l.map (·.2)).map (·.eval τ) = s.atoms.map (·.eval σ)) (old : s.Sat F σ i) (new : (onto s l).2.Sat F τ n) :
    ∀ j, j < s.width → σ (i + j) = τ (n + j) := fun j hj => by
  cases s
  case assert => cases hj
  case app f args w => exact (old j hj).trans ((show (l.map (·.2)).map (·.eval τ) = args.map (·.eval σ) from e) ▸ (new j hj).symm)
  all_goals obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  case op o a b c =>
    match l, e, new with
    | [], e, _ | [_], e, _ | [_, _], e, _ | _ :: _ :: _ :: _ :: _, e, _ => simp [Stmt.atoms] at e
    | [x, y, z], e, new =>
      simp only [Stmt.atoms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      exact old.trans (by rw [← e.1, ← e.2.1, ← e.2.2]; exact new.symm)
  case cat s => exact old.trans (by rw [catEval, ← slices_val s l e]; exact new.symm)
  case sel x alts =>
    match l, e, new with
    | y :: l, e, new =>
      simp only [Stmt.atoms, List.map_cons, List.cons.injEq] at e
      have pick (ρ : Nat → W) (u : List Atom) (q : Nat) : (u.getD q (.c 0)).eval ρ = (u.map (·.eval ρ)).getD q 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases u[q]? <;> rfl
      exact old.trans (by rw [pick, ← e.1, ← e.2, ← pick]; exact new.symm)

theorem results_get {key i n} : ∀ (w j : Nat), (results key i n m w).get j = if i ≤ j ∧ j < i + w then some [(mix (key + (j - i)), .n (n + (j - i)))] else m.get j
  | 0, j => by rw [results, if_neg (by omega)]
  | w + 1, j => by
    rw [results, Trie.get_set, results_get w j]
    by_cases h : i + w = j
    · subst h; simp
    · have : (i ≤ j ∧ j < i + (w + 1)) ↔ (i ≤ j ∧ j < i + w) := by omega
      simp only [this]
      split
      · omega
      · rfl

theorem step_holds (x) (s : Stmt) (h : Holds F τ (step k x s).2.2) : Holds F τ x.2.2 := by
  unfold step at h
  split at h
  · exact h
  · exact h
  · exact totals_holds _ _ fun e he => h e (.tail _ he)

theorem step_maps {x : Nat × Trie (List Term) × New} {s : Stmt} (le : k ≤ x.1) (M : Maps σ τ k x.2.1 x.1) (w : s.atoms.all (·.lt x.1) = true) (old : s.Sat F σ x.1)
    (h : Holds F τ (step k x s).2.2) : (step k x s).1 = x.1 + s.width ∧ Maps σ τ k (step k x s).2.1 (x.1 + s.width) := by
  have low {j} (a : x.1 ≤ j) : Nat.blt j k = false := by cases e : Nat.blt j k; rfl; rw [Nat.blt_eq] at e; omega
  revert h
  unfold step
  split <;> intro h
  · rename_i a b c
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at w
    by_cases e : x.1 = j
    · subst e
      simp only [terms, low (Nat.le_refl _), cond_false, Trie.get_set, if_pos, Option.getD_some, val_merge]
      exact old.trans (by rw [terms_val M w.1, terms_val M w.2.1]; rfl)
    · have := M j (by simp only [Stmt.width] at hj; omega)
      simpa only [terms, Trie.get_set, if_neg e, if_neg (Ne.symm e)] using this
  · exact ⟨rfl, M⟩
  · refine ⟨rfl, fun j hj => ?_⟩
    have e := (totals_val M s.atoms x.2.2 w fun e he => h e (.tail _ he)).2
    have v := onto_val (n := (totals k x.2.1 s.atoms x.2.2).2.1) e old (h ((totals k x.2.1 s.atoms x.2.2).2.1, (onto s (totals k x.2.1 s.atoms x.2.2).1).2) (.head _))
    by_cases a : x.1 ≤ j
    · have := v (j - x.1) (by omega)
      rw [show x.1 + (j - x.1) = j by omega] at this
      simp only [terms, low a, cond_false, results_get, a, hj, and_self, if_true, Option.getD_some, val, Atom.eval, this]
      exact (BitVec.add_zero _).symm
    · simpa only [terms, results_get, a, false_and, if_false] using M j (by omega)

theorem fold_holds : ∀ (l : List Stmt) (x), Holds F τ (l.foldl (step k) x).2.2 → Holds F τ x.2.2
  | [], _, h => h
  | s :: r, x, h => step_holds x s (fold_holds r _ h)

theorem fold_maps : ∀ (l : List Stmt) (x : Nat × Trie (List Term) × New), k ≤ x.1 → Maps σ τ k x.2.1 x.1 → wfBody x.1 l = true → Sat F σ x.1 l →
    Holds F τ (l.foldl (step k) x).2.2 → Maps σ τ k (l.foldl (step k) x).2.1 (l.foldl (step k) x).1
  | [], _, _, M, _, _, _ => M
  | s :: r, x, le, M, w, old, h => by
    simp only [wfBody, Bool.and_eq_true] at w
    obtain ⟨e, N⟩ := step_maps le M w.1 old.1 (fold_holds r _ h)
    exact fold_maps r _ (by omega) (e ▸ N) (e ▸ w.2) (e ▸ old.2) h

theorem inTurn_sat : ∀ (l : List (Nat × Stmt)) (i), inTurn i l = true → Sat F τ i (l.map (·.2)) → ∀ e ∈ l, e.2.Sat F τ e.1
  | a :: r, i, h, s, e, he => by
    simp only [inTurn, Bool.and_eq_true, Nat.beq_eq] at h
    cases he
    · exact h.1 ▸ s.1
    · exact inTurn_sat r _ h.2 s.2 e ‹_›

theorem sorted_sound {f g : Fn} (e : sorted f = some g) (x : List W) : g.eval F x = f.eval F x := by
  unfold sorted at e
  dsimp only at e
  generalize hy : totals _ _ _ _ = y at e
  cases c : (wfBody f.nIn f.body && _ && _ && _) <;> rw [c] at e <;> cases e
  simp only [Bool.and_eq_true] at c
  let g : Fn := ⟨f.nIn, y.2.2.reverse.map (·.2), y.1.map (·.2)⟩
  have h : Holds F (g.nodes F.fn x) y.2 := fun e he => inTurn_sat _ _ c.1.2 (g.nodes_sat F x c.2) e (List.mem_reverse.2 he)
  subst hy
  have M : Maps (f.nodes F.fn x) (g.nodes F.fn x) f.nIn .nil f.nIn := fun j hj => by
    simp only [terms, Nat.blt_eq.mpr hj, cond_true, val, Atom.eval, f.nodes_in F x j hj, g.nodes_in F x j hj]
    exact (BitVec.add_zero _).symm
  exact (totals_val (fold_maps f.body (f.nIn, .nil, f.nIn, []) (Nat.le_refl _) M c.1.1.1 (f.nodes_sat F x c.1.1.1) (totals_holds _ _ h)) _ _ c.1.1.2 h).2

end Sums
open Isa Isa.Sym NistP.Word

theorem sameSums_sound {F t d f g} (ht : Inlines F t) (e : sameSums t d f g = true) (x : List W) : f.eval F x = g.eval F x := by
  unfold sameSums at e
  split at e
  · rename_i a b ha hb
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨v, h3, h4⟩ := Option.bind_eq_some_iff.1 hb
    rw [← flatten_sound ht h1, ← Sums.sorted_sound h2, sameFn_sound (Inlines.nil F) e, Sums.sorted_sound h4, flatten_sound ht h3]
  · cases e

theorem alike_sound {F t d f g} (ht : Inlines F t) (e : alike t d f g = true) (x : List W) : f.eval F x = g.eval F x :=
  (Bool.or_eq_true_iff.1 e).elim (sameFn_sound ht · x) (sameSums_sound ht · x)

end NistP.Small
