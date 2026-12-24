import NistP.Arith.Whole.Norm
import NistP.Word.Embed
/-! # Where its assertions hold, the rewritten function is the function -/
namespace NistP.Arith.Whole
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {d : Trie Stmt}

theorem plain_width (s : Stmt) : (plain d s).width = s.width := by
  unfold plain; split
  · split <;> rfl
  · rfl

theorem width_eq : ∀ l : List Stmt, width l = bodyWidth l
  | [] => rfl
  | s :: r => by simp [width, bodyWidth, width_eq r]

theorem sat_append : ∀ (l r : List Stmt) (i : Nat), Sat F σ i (l.map (plain d) ++ r) → Sat F σ i (l.map (plain d)) ∧ Sat F σ (i + width l) r
  | [], _, _, h => ⟨trivial, h⟩
  | s :: l, r, i, h => by
    have := sat_append l r _ h.2
    rw [plain_width] at this
    exact ⟨⟨h.1, by rw [plain_width]; exact this.1⟩, by rw [width, ← Nat.add_assoc]; exact this.2⟩

def Defs (F : Calls) (σ : Nat → W) (d t : Trie Stmt) : Prop := ∀ j s, t.get j = some s → (plain d s).Sat F σ j

theorem trie_plain : ∀ (l : List Stmt) (i : Nat) (t : Trie Stmt), Sat F σ i (l.map (plain d)) → Defs F σ d t → Defs F σ d (stmtTrie l i t)
  | [], _, _, _, h => h
  | s :: r, i, t, hs, h => trie_plain r _ _ (by have := hs.2; rwa [plain_width] at this) fun x s' e => by
    rw [Trie.get_set] at e
    split at e
    · cases e; subst x; exact hs.1
    · exact h x s' e

theorem defOf_op (D : Defs F σ d d) {a o x y z} (h : defOf d a = some (.op o x y z)) (ho : o ≠ .mux) :
    a.eval σ = o.eval (x.eval σ) (y.eval σ) (z.eval σ) := by
  cases a with
  | c v => cases h
  | n i =>
    have := D i _ h
    cases o <;> first | exact absurd rfl ho | exact this

def Small (w : W) : Prop := (w + quarter).toNat < 2 ^ 63

theorem small_sval {u : W} (hu : Small u) : -4611686018427387904 ≤ u.toInt ∧ u.toInt < 4611686018427387904 := by
  have := u.isLt
  have q : quarter.toNat = 4611686018427387904 := by decide
  rw [Small, BitVec.toNat_add, q] at hu
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem sval_toInt (u : W) : u.sval 64 = u.toInt := by
  rw [W.sval, BitVec.toInt_eq_toNat_cond, Nat.mod_eq_of_lt u.isLt]

theorem ovf_zero (k : Nat) (u w : W) (h1 : ¬ 2 * (u.sval k + w.sval k) < -((2 ^ k : Nat) : Int)) (h2 : ¬ ((2 ^ k : Nat) : Int) ≤ 2 * (u.sval k + w.sval k)) :
    Op.eval (.ovfAdd k) u w 0 = 0 := by
  simp only [Op.eval, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Int.natCast_zero, Int.add_zero, h1, h2, decide_false, Bool.or_false]
  rfl

theorem no_overflow {u w : W} (hu : Small u) (hw : Small w) : Op.eval (.ovfAdd 64) u w 0 = 0 := by
  have a := small_sval hu
  have b := small_sval hw
  apply ovf_zero <;> rw [sval_toInt, sval_toInt] <;> omega

theorem overflows_zero (D : Defs F σ d d) {o u w} (h : overflows d o = some (u, w)) (hu : Small (u.eval σ)) (hw : Small (w.eval σ)) : o.eval σ = 0 := by
  unfold overflows at h
  split at h
  · rename_i e
    cases h
    rw [defOf_op D e (by decide)]
    exact no_overflow hu hw
  · cases h

theorem neither_zero (D : Defs F σ d d) {e x} (h : neither d e = some x) (hx : x.eval σ ≠ 0) : e.eval σ = 0 := by
  unfold neither at h
  split at h
  · rename_i e1
    split at h
    · rename_i e2
      cases h
      rw [defOf_op D e1 (by decide), defOf_op D e2 (by decide)]
      show W.ofBool (decide (_ = _)) = 0
      rw [decide_eq_false]; rfl
      exact fun k => hx (BitVec.or_eq_zero_iff.1 k).1
    · cases h
  · cases h

theorem saturates_zero (D : Defs F σ d d) {c u w x} (h : saturates d c = some (u, w, x)) (hu : Small (u.eval σ)) (hw : Small (w.eval σ))
    (hx : x.eval σ ≠ 0) : c.eval σ = 0 := by
  unfold saturates at h
  split at h
  · rename_i e
    rw [defOf_op D e (by decide)]
    split at h
    · rename_i a b
      cases h
      rw [overflows_zero D a hu hw, neither_zero D b hx]; rfl
    · split at h
      · rename_i a b
        cases h
        rw [overflows_zero D a hu hw, neither_zero D b hx]; rfl
      · cases h
  · obtain ⟨p, e, k⟩ := Option.map_eq_some_iff.1 h
    cases k
    exact overflows_zero D e hu hw

theorem small_sound {n u r} (hs : Sat F σ n (small n u ++ r)) (ho : Ok F σ (small n u ++ r)) : Small (u.eval σ) ∧ Sat F σ (n + 2) r ∧ Ok F σ r := by
  obtain ⟨a, b, -, c⟩ := hs
  refine ⟨?_, c, fun s h => ho s (List.mem_append_right _ h)⟩
  have k : σ (n + 1) ≠ 0 := ho (.assert (.n (n + 1))) (by simp [small])
  replace a : σ n = u.eval σ + quarter := a
  replace b : σ (n + 1) = W.ofBool ((σ n).toNat < least.toNat) := b
  rw [b, a] at k
  refine Classical.byContradiction fun q => k ?_
  rw [decide_eq_false (show ¬ _ < least.toNat from q)]; rfl

theorem body_sat (D : Defs F σ d d) : ∀ (l : List Stmt) (i n : Nat), Sat F σ i (l.map (plain d)) → Sat F σ n (conds d l n) → Ok F σ (conds d l n) → Sat F σ i l
  | [], _, _, _, _, _ => trivial
  | s :: r, i, n, h, hc, ho => by
    have h2 := h.2
    rw [plain_width] at h2
    by_cases m : ∃ c x y, s = .op .mux c x y
    · obtain ⟨c, x, y, rfl⟩ := m
      have h1 := h.1
      unfold conds at hc ho
      unfold plain at h1
      cases e : saturates d c with
      | none => simp only [e] at hc ho h1; exact ⟨h1, body_sat D r _ _ h2 hc ho⟩
      | some p =>
        obtain ⟨u, w, z⟩ := p
        simp only [e] at hc ho h1
        obtain ⟨hu, hc, ho⟩ := small_sound hc ho
        obtain ⟨hw, hc, ho⟩ := small_sound hc ho
        refine ⟨?_, body_sat D r _ _ h2 hc.2 fun s h => ho s (List.mem_cons_of_mem _ h)⟩
        have := saturates_zero D e hu hw (ho _ List.mem_cons_self)
        replace h1 : σ i = y.eval σ + 0 := h1
        simp [Stmt.Sat, Op.eval, this, h1]
    · have p : plain d s = s := by unfold plain; split <;> simp_all
      have q : conds d (s :: r) n = conds d r n := by rw [conds]; intro c x y e; exact m ⟨c, x, y, e⟩
      rw [q] at hc ho
      exact ⟨p ▸ h.1, body_sat D r _ _ h2 hc ho⟩

theorem ok_plain {s : Stmt} (h : (plain d s).Ok F σ) : s.Ok F σ := by
  unfold plain at h
  split at h
  · trivial
  · exact h

theorem ok_congr {τ : Nat → W} {k : Nat} (e : ∀ i, i < k → σ i = τ i) {s : Stmt} (h : s.atoms.all (·.lt k) = true) (o : s.Ok F σ) : s.Ok F τ := by
  have at' : ∀ a ∈ s.atoms, a.eval σ = a.eval τ := fun a ha => Atom.eval_congr e (List.all_eq_true.1 h a ha)
  cases s with
  | app f args n => simp only [Stmt.Ok, Stmt.atoms] at *; rwa [← List.map_congr_left at']
  | assert a => simp only [Stmt.Ok, Stmt.atoms] at *; rwa [← at' a (by simp)]
  | _ => trivial

theorem wf_lt : ∀ (l : List Stmt) (i : Nat), wfBody i l = true → ∀ s ∈ l, s.atoms.all (·.lt (i + width l)) = true
  | [], _, _, _, h => nomatch h
  | t :: r, i, h, s, hs => by
    simp only [wfBody, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hs with rfl | hs
    · refine List.all_eq_true.2 fun a ha => ?_
      have := List.all_eq_true.1 h.1 a ha
      cases a <;> simp_all [Atom.lt]; omega
    · have := wf_lt r _ h.2 s hs
      rwa [width, ← Nat.add_assoc]

theorem desat_sound {f : Fn} (c : closed f = true) (w : wfBody (desat f).nIn (desat f).body = true) {x : List W} (h : (desat f).Pre F x) :
    (desat f).eval F x = f.eval F x ∧ f.Pre F x := by
  simp only [closed, Bool.and_eq_true] at c
  have hs := (desat f).nodes_sat F x w
  have hi := (desat f).nodes_in F x
  unfold Fn.Pre at h
  unfold Fn.eval
  generalize (desat f).nodes F.fn x = σ at hs hi h
  obtain ⟨a, b⟩ := sat_append _ _ _ hs
  have s := body_sat (trie_plain _ _ _ a fun _ _ e => by simp at e) _ _ _ a b fun s k => h s (List.mem_append_right _ k)
  have e := Sat.unique f.body f.nIn c.1 (fun i k => (hi i k).trans (f.nodes_in F x i k).symm) s (f.nodes_sat F x c.1)
  rw [← width_eq] at e
  exact ⟨List.map_congr_left fun a k => Atom.eval_congr e (List.all_eq_true.1 c.2 a k),
    fun t k => ok_congr e (wf_lt _ _ c.1 t k) (ok_plain (h _ (List.mem_append_left _ (List.mem_map_of_mem k))))⟩

/-- STATUS: where the assertions of the rewritten function hold, it computes what the function computes, and the function's own assertions hold. -/
theorem norm_sound {f : Fn} (c : closed f = true) (w : wfBody (norm f).nIn (norm f).body = true) {x : List W} (h : (norm f).Pre F x) :
    (norm f).eval F x = f.eval F x ∧ f.Pre F x := desat_sound c w h

end NistP.Arith.Whole
