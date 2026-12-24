import AuthorizationDebts.StepsAndDeletableChecks
import LedgerRules.RecursiveSteps
/-! Completeness tools: grafting derivations (ok_mono, valid_app, Gd, Dv), and join bits that give the full tree. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W}
theorem ok_mono {K K' : Nat → List W} (h : ∀ i, K i ⊆ K' i) : ∀ s : St W, s.ok o P Hs d alg X K → s.ok o P Hs d alg X K'
  | .baseStep (.v ..), k | .l _, k | .a _, k => k
  | .baseStep (.s ..), k => nomatch k
  | .baseStep (.n ..), k => by simp only [St.ok, Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem] at k ⊢; exact ⟨fun r m => h _ (k.1 r m), k.2⟩
  | .g w .., k => by
    simp only [St.ok, Bool.and_eq_true] at k ⊢; refine ⟨⟨⟨?_, k.1.1.2⟩, k.1.2⟩, k.2⟩; have k := k.1.1.1
    split at k <;> simp only [*, ite_true, Bool.false_eq_true, ite_false]
    simp only [Bool.and_eq_true, contains_iff_mem] at k ⊢; exact ⟨h _ k.1, k.2⟩
  | .j .., k => by simp only [St.ok, Bool.and_eq_true, Bool.or_eq_true, contains_iff_mem] at k ⊢; exact ⟨⟨h _ k.1.1, k.1.2.imp_right (h _ ·)⟩, k.2⟩
  | .r .., k => by simp only [St.ok, Bool.and_eq_true, contains_iff_mem] at k ⊢; exact ⟨h _ k.1, k.2⟩
  | .p _ none _, k => by simp only [St.ok, Bool.and_eq_true, contains_iff_mem] at k ⊢; exact ⟨⟨⟨h _ k.1.1.1, k.1.1.2⟩, k.1.2⟩, k.2⟩
  | .p _ (some _) _, k => by simp only [St.ok, ck, Bool.and_eq_true, Bool.or_eq_true, contains_iff_mem] at k ⊢; exact ⟨⟨⟨h _ k.1.1.1, k.1.1.2.imp_right (.imp_right (h _ ·))⟩, k.1.2⟩, k.2⟩
  | .q _, k => by simp only [St.ok, ck, all_eq_true, Bool.or_eq_true, contains_iff_mem, mem_cons] at k ⊢; exact fun x m => (k x m).imp_right (.imp_right (h _ ·))
theorem roots_app {u v : List (St W)} {i} : roots o P (u ++ v) i = roots o P u i ++ roots o P v i := by simp [roots]
theorem valid_app : ∀ {u v : List (St W)}, valid o P Hs d alg X u → valid o P Hs d alg X v → valid o P Hs d alg X (u ++ v)
  | [], _, _, h => h
  | s :: u, v, k, h => by
    simp only [valid, cons_append, Bool.and_eq_true] at k ⊢; exact ⟨ok_mono (fun i => by rw [roots_app]; exact subset_append_left ..) s k.1, valid_app k.2 h⟩
variable (o P Hs d alg X) in
/-- a derivation with no b = 1 node whose steps have Q -/
def Gd (Q : St W → Prop) (l : List (St W)) : Prop := valid o P Hs d alg X l ∧ stps o P l = [] ∧ ∀ s ∈ l, Q s
variable {Q : St W → Prop}
theorem Gd.nil : Gd o P Hs d alg X Q [] := ⟨rfl, rfl, fun _ m => nomatch m⟩
theorem Gd.app {u v} (h : Gd o P Hs d alg X Q u) (k : Gd o P Hs d alg X Q v) : Gd o P Hs d alg X Q (u ++ v) :=
  ⟨valid_app h.1 k.1, by have := h.2.1; have := k.2.1; simp_all [stps], forall_mem_append.2 ⟨h.2.2, k.2.2⟩⟩
theorem Gd.cons {s u} (h : Gd o P Hs d alg X Q u) (k : s.ok o P Hs d alg X (roots o P u)) (n : stps o P [s] = []) (q : Q s) : Gd o P Hs d alg X Q (s :: u) :=
  ⟨Bool.and_eq_true_iff.2 ⟨k, h.1⟩, by have := h.2.1; simp only [stps, flatMap_cons, flatMap_nil, append_nil] at *; simp [*], forall_mem_cons.2 ⟨q, h.2.2⟩⟩
variable (o P Hs d alg X Q) in
def Dv (i : Nat) (r : W) : Prop := ∃ l, Gd o P Hs d alg X Q l ∧ r ∈ roots o P l i
/-- one step on up to two derived roots -/
theorem Dv.step {i j a b} (h : Dv o P Hs d alg X Q i a) (k : Dv o P Hs d alg X Q j b) (s : St W) (e : ∀ K : Nat → List W, a ∈ K i → b ∈ K j → s.ok o P Hs d alg X K) (n : stps o P [s] = []) (q : Q s) :
    Dv o P Hs d alg X Q s.kind (s.root o P) := let ⟨u, g, m⟩ := h; let ⟨v, f, y⟩ := k
  ⟨s :: (u ++ v), (g.app f).cons (e _ (by rw [roots_app]; exact mem_append_left _ m) (by rw [roots_app]; exact mem_append_right _ y)) n q, mem_map_of_mem (mem_filter.2 ⟨.head _, beq_self_eq_true _⟩)⟩
theorem Dv.leaf (s : St W) (e : s.ok o P Hs d alg X (roots o P [])) (n : stps o P [s] = []) (q : Q s) : Dv o P Hs d alg X Q s.kind (s.root o P) :=
  ⟨[s], Gd.cons Gd.nil e n q, mem_map_of_mem (mem_filter.2 ⟨.head _, beq_self_eq_true _⟩)⟩
/-! join bits -/
theorem lev_bits : ∀ c p : Nat, ∃ b : List Bool, ∃ p', b.length = (c + p) / 2 ∧ (c + 1) / 2 + p' = (c + p + 1) / 2 ∧ ∀ (l r : List W) j, l.length = c → r.length = p →
    (level o false false (l ++ r) (b ++ j)).2.1 = j ∧ (level o false true l []).2.1 = [] ∧ (level o false true l []).1.length = (c + 1) / 2 ∧
    ∃ r', r'.length = p' ∧ (level o false false (l ++ r) (b ++ j)).1 = (level o false true l []).1 ++ r'
  | c + 2, p => let ⟨b, p', e, f, h⟩ := lev_bits c p; ⟨true :: b, p', by simp; omega, by omega, fun
    | x :: y :: l, r, j, u, v => by
      obtain ⟨h1, h2, h3, r', h4, h5⟩ := h l r j (by simpa using u) v
      simp only [level, cons_append, tail_cons, headD_cons, tail_nil, headD_nil, ite_true, length_cons, h5]; exact ⟨h1, h2, by omega, r', h4, rfl⟩⟩
  | 1, p + 1 => let ⟨b, p', e, f, h⟩ := lev_bits 0 p; ⟨false :: b, p', by simp; omega, by omega, fun
    | [x], y :: r, j, _, v => by
      obtain ⟨h1, -, -, r', h4, h5⟩ := h [] r j rfl (by simpa using v)
      exact ⟨h1, rfl, rfl, r', h4, congrArg (x :: ·) h5⟩⟩
  | 0, p + 2 => let ⟨b, p', e, f, h⟩ := lev_bits 0 p; ⟨false :: b, p' + 1, by simp; omega, by omega, fun
    | [], x :: y :: r, j, _, v => by
      obtain ⟨h1, -, -, r', h4, h5⟩ := h [] r j rfl (by simpa using v)
      exact ⟨h1, rfl, rfl, x :: r', by simp [h4], congrArg (x :: ·) h5⟩⟩
  | 1, 0 => ⟨[], 0, rfl, rfl, fun | [_], [], _, _, _ => ⟨rfl, rfl, rfl, [], rfl, rfl⟩⟩
  | 0, 1 => ⟨[], 1, rfl, rfl, fun | [], [x], _, _, _ => ⟨rfl, rfl, rfl, [x], rfl, rfl⟩⟩
  | 0, 0 => ⟨[], 0, rfl, rfl, fun | [], [], _, _, _ => ⟨rfl, rfl, rfl, [], rfl, rfl⟩⟩
theorem tree_one {a b g j} {x : W} : (tree o a b g [x] j).1 = x := by cases g <;> rfl
/-- c + 1 leaves and p idle ones: join bits give the full tree -/
theorem tree_bits : ∀ f c p : Nat, c + p ≤ f → ∃ j : List Bool, j.length = c + p ∧ ∀ (l r : List W) g, l.length = c + 1 → r.length = p → c ≤ g → (tree o false false f (l ++ r) j).1 = (tree o false true g l []).1
  | f, 0, 0, _ => ⟨[], rfl, fun | [_], [], _, _, _, _ => tree_one.trans tree_one.symm⟩
  | 0, _ + 1, _, h | 0, 0, _ + 1, h => by omega
  | f + 1, 0, p + 1, h => by
    obtain ⟨b, p', e, e', k⟩ := lev_bits (o := o) 1 (p + 1); obtain ⟨j, u, v⟩ := tree_bits f 0 p' (by omega)
    refine ⟨b ++ j, by simp; omega, fun | [x], y :: r, g, _, m, _ => ?_⟩
    obtain ⟨h1, -, -, r', h4, h5⟩ := k [x] (y :: r) j rfl m
    simp only [cons_append, nil_append] at h1 h5 ⊢; simp only [tree, h1, h5]; exact (v [x] r' 0 rfl h4 (Nat.le_refl _)).trans (by cases g <;> rfl)
  | f + 1, c + 1, p, h => by
    obtain ⟨b, p', e, e', k⟩ := lev_bits (o := o) (c + 2) p; obtain ⟨j, u, v⟩ := tree_bits f ((c + 1) / 2) p' (by omega)
    refine ⟨b ++ j, by simp; omega, fun | x :: y :: l, r, g + 1, n, m, q => ?_⟩
    obtain ⟨h1, h2, h3, r', h4, h5⟩ := k (x :: y :: l) r j n m
    simp only [cons_append] at h1 h5 ⊢; simp only [tree, h1, h2, h5]; exact v _ r' g (by omega) h4 (by omega)
/-- the word of a bundle is the tree of its cells -/
theorem full_pairs (l : List (W × W)) : (full o false (l.flatMap fun x => [x.1, x.2])).1 = (full o false (l.map fun x => sn o x.1 x.2)).1 := by
  have h : ∀ l : List (W × W), (level o false true (l.flatMap fun x => [x.1, x.2]) []).1 = l.map (fun x => sn o x.1 x.2) ∧ (level o false true (l.flatMap fun x => [x.1, x.2]) []).2.1 = [] ∧
      l.length ≤ (l.flatMap fun x => [x.1, x.2]).length := fun l => by induction l <;> simp_all [level]; omega
  obtain _ | ⟨x, l⟩ := l
  · rfl
  obtain ⟨j, -, v⟩ := tree_bits (o := o) l.length l.length 0 (Nat.le_refl _)
  have a := h (x :: l); have b := (h l).2.2
  simp only [flatMap_cons, cons_append, nil_append, length_cons] at a ⊢; simp only [full, length_cons, tree, a]
  exact (v _ [] _ (by simp) rfl (by omega)).symm.trans (v _ [] _ (by simp) rfl (by simp))
end LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
