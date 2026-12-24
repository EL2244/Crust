import AuthorizationDebts.FreeTermThefts
/-! The debt machine does less than Pend allows (free terms): while two debts a, b stay, a right child q = sn(k1, k2) whose left sibling holds one of them is never opened; sn(a, a) never becomes a. -/
set_option linter.constructorNameAsVariable false
namespace LedgerRules.RecursiveRows.WideDebts.FreeTermModel
open LedgerRules.ChainCircuits LedgerRules.Safe List Tm
def dr (i : Int) := o.H 1051 [n i]
def qq := sn o (dr 3) (dr 4)
/-- debts over 0, the words dr 1, dr 2 (counted) and, if the bit is set, one q -/
inductive J : Bool → Nat → Tm → Prop
  | z : J false 0 z | a : J false 1 (dr 1) | b : J false 1 (dr 2)
  | q {p} : J false 1 p → J true 1 (sn o p qq)
  | s {x y i j u v} : J x i u → J y j v → (x && y) = false → J (x || y) (i + j) (sn o u v)
/-- chains of row words other than dr 1, dr 2 -/
inductive Ch : Tm → Prop | z : Ch z | c {r i} : Ch r → 2 < i → Ch (ls o r (dr i))
theorem J.ne {x i t j} (h : J x i t) (k : 2 < j) : t ≠ dr j := by
  rintro e; cases h with
  | z => cases e | a | b => cases (H_inj e).2; omega | q | s => cases (H_inj e).1
theorem J.nil {x i t} (h : J x i t) (e : t = FreeTermModel.z) : x = false ∧ i = 0 := by cases h <;> first | exact ⟨rfl, rfl⟩ | cases e
theorem J.op {x i t u v} (h : J x i t) (e : t = sn o u v) : x = true ∧ i = 1 ∧ J false 1 u ∧ v = qq ∨ ∃ x1 y i1 j, J x1 i1 u ∧ J y j v ∧ (x1 && y) = false ∧ x = (x1 || y) ∧ i = i1 + j := by
  cases h with
  | z => cases e | a | b => cases (H_inj e).1
  | q p => cases (H_inj e).2; exact .inl ⟨rfl, rfl, p, rfl⟩
  | s p q r => cases (H_inj e).2; exact .inr ⟨_, _, _, _, p, q, r, rfl, rfl⟩
theorem Ch.op {t u v} (h : Ch t) (e : t = ls o u v) : Ch u ∧ ∃ i, 2 < i ∧ v = dr i := by
  cases h with | z => cases e | c p q => cases (H_inj e).2; exact ⟨p, _, q, rfl⟩
def Inv (c : Bool) (s : Tm × Tm × Tm) : Prop := Ch s.2.2 ∧ ∃ x y i j, J x i s.1 ∧ J y j s.2.1 ∧ (x && y) = false ∧ (x || y) = c ∧ i + j = 2
theorem step {c s y} (h : Inv c s) (k : (mach o (Pn 0) s y).2.1) : Inv c (mach o (Pn 0) s y).1 := by
  obtain ⟨r, x, w, i, j, p, q, a, rfl, e⟩ := h
  simp only [mach, Ms.see, ck, sw, p0_ok.on, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.false_eq_true, ite_false] at k ⊢
  obtain ⟨⟨⟨k1, ⟨k2, k3⟩, k4⟩, k5⟩, k6⟩ := k
  have f : y.b1 = false := k5.elim id fun k5 => k4.elim id fun k4 => by
    obtain ⟨-, m, g, t⟩ := r.op (k2.resolve_left (by simp [k4])); rw [t] at k5; exfalso; split at k5
    · obtain ⟨-, -, -, v⟩ | ⟨_, _, _, _, -, v, -⟩ := p.op (k1.resolve_left (by simp [*]))
      · cases (H_inj (v.symm.trans k5)).1
      · exact v.ne g k5
    · exact p.ne g k5
  refine ⟨?_, ?_⟩ <;> simp only [f, Bool.false_eq_true, ite_false]
  · split
    · exact (r.op (k2.resolve_left (by simp [k3.resolve_left (by simp [*])]))).1
    · exact r
  cases g : y.b0 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · split
    · exact ⟨_, _, _, _, q, p, Bool.and_comm .. ▸ a, Bool.or_comm .., by omega⟩
    · exact ⟨_, _, _, _, p, q, a, rfl, e⟩
  obtain ⟨rfl, rfl, u, v⟩ | ⟨x1, y1, _, _, u, v, m, rfl, rfl⟩ := p.op (k1.resolve_left (by simp [g])) <;> split
  · have := (q.nil (k6.resolve_left (by simp [*]))).2; omega
  · cases (show w = false from a); cases (show j = 1 by omega); exact ⟨_, _, _, _, u, v ▸ J.q q, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := q.nil (k6.resolve_left (by simp [*])); exact ⟨_, _, _, _, u, v, m, by simp, e⟩
  · exact ⟨_, _, _, _, u, .s q v (by revert a; cases w <;> simp +contextual), by revert a m; cases x1 <;> cases w <;> simp, by cases x1 <;> cases y1 <;> simp, by omega⟩
theorem steps {c} : ∀ l s, Inv c s → (run (mach o (Pn 0)) l s).2.1 → Inv c (run (mach o (Pn 0)) l s).1
  | [], _, h, _ => h
  | _ :: l, _, h, k => have k := Bool.and_eq_true_iff.1 k; steps l _ (step h k.1) k.2
/-- an rj of any length keeps the class J c 2 of the debt, and does not free the word -/
theorem stuck {c r k} {w : Pw Tm} (h : w.ok o (Pn 0) r k) (p : Ch r) (q : J c 2 w.b.d) : J c 2 (w.dd o (Pn 0) r) ∧ w.e1 = false := by
  simp only [Pw.ok, ck, p0_ok.on, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨-, x, y, i, j, a, b, e, rfl, g⟩ := steps (c := c) _ (w.b.d, zero o, r) ⟨p, _, _, _, _, q, .z, by simp, by simp, rfl⟩ h1
  have : J (x || y) 2 (w.dd o (Pn 0) r) := by
    unfold Pw.dd; split
    · obtain ⟨rfl, rfl⟩ := b.nil (h2.resolve_left (by simp [*])); cases (show i = 2 by omega); rw [Bool.or_false]; exact a
    · rw [Bool.or_comm, ← g, Nat.add_comm]; exact .s b a (Bool.and_comm .. ▸ e)
  exact ⟨this, h3.elim id fun e => nomatch (this.nil e).2⟩
/-- in the classes: sn(a, sn(b, sn(k1, k2))) and sn(a, a). A term of class true, of any count, still owes k1; a alone is not in class (false, 2). -/
theorem limit : J true 2 (sn o (dr 1) (sn o (dr 2) qq)) ∧ J false 2 (sn o (dr 1) (dr 1)) ∧ ¬ J false 2 (dr 1) ∧
    ∀ i t, J true i t → ∃ D, Dr o D (dr 3) t := by
  refine ⟨.s .a (.q .b) rfl, .s .a .a rfl, fun h => ?_, fun i t h => ?_⟩
  · generalize e : dr 1 = t, f : 2 = i, false = x at h; cases h <;> first | cases (H_inj e).1 | cases f
    all_goals cases f
  have m : ∀ {D D' t}, D ⊆ D' → Dr o D (dr 3) t → Dr o D' (dr 3) t := fun s h => by
    induction h with | here a b => exact .here (s a) b | l a _ i => exact .l (s a) i | r a _ i => exact .r (s a) i
  generalize e : true = x at h
  induction h with
  | z | a | b => cases e
  | q => exact ⟨[_, _, _], .r (.head _) (.l (.tail _ (.head _)) (.here (.tail _ (.tail _ (.head _))) rfl))⟩
  | @s x _ _ _ _ _ _ _ _ i j =>
    cases x
    · obtain ⟨D, h⟩ := j e; exact ⟨_ :: D, .r (.head _) (m (subset_cons_self ..) h)⟩
    · obtain ⟨D, h⟩ := i rfl; exact ⟨_ :: D, .l (.head _) (m (subset_cons_self ..) h)⟩
end LedgerRules.RecursiveRows.WideDebts.FreeTermModel
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.stuck
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.limit
