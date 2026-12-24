import LedgerRules.OpcodeSound
import LedgerRules.LimbHomomorphism
/-! Rows => every call that a checked term reads is in the log. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf Classical
abbrev Pt := K × K × Dg × Dg × Dg
def ptOf (o : Opc) (x : List K) : Option Pt := match o with
  | .call n f _ => some (x.getD 0 0, n64 (n + 2 ^ 32 * f), dg x 1, dg x 5, dg x 9)
  | .node f => some (x.getD 0 0, n64 (64 + 2 ^ 32 * f), dg x 1, dg x (if x.getD 5 0 = 1 then 10 else 6), dg x (if x.getD 5 0 = 1 then 6 else 10))
  | _ => none
def Tm.In (ρ : Env) (B : Pt → Prop) : Tm → Prop
  | .nil => True
  | .cons h t => h.In ρ B ∧ t.In ρ B
  | .app o a => a.In ρ B ∧ ∀ z ∈ ptOf o (a.ev ρ), B z
  | .out _ t => t.In ρ B
theorem in_tup {ρ B} : ∀ {l : List Tm}, (tup l).In ρ B ↔ ∀ t ∈ l, t.In ρ B
  | [] => by simp [tup, Tm.In]
  | a :: l => by rw [List.forall_mem_cons, ← in_tup]; rfl
theorem in_ap {ρ B o l} : (ap o l).In ρ B ↔ (∀ t ∈ l, t.In ρ B) ∧ ∀ z ∈ ptOf o (l.map (·.v ρ)), B z := by rw [ap, Tm.In, in_tup, ev_tup]
def Lgd (Lg : Calls) (z : Pt) : Prop := ∃ lo hi, Lg z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 lo hi
variable {w : Nat → K} {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (X : Nat → List K → List K) {L : Lay} {cap : Nat}
  (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (blk w b))
include hL one bk
theorem symb_in (r o) {y x} (h : Val w y x) (ok : (symb L cap r o y).ok = true) (rows : ∀ q ∈ (symb L cap r o y).rows, Holds w q) : ∀ z ∈ ptOf o x, Lgd Lg z := fun z m => by_contra fun n => by
  let c' : Cf := fun t lf k p q => if Lgd Lg (t, lf, k, p, q) then c t lf k p q else (⟨~~~(c t lf k p q).1.a, 0, 0, 0⟩, Z)
  have e := (symb_sound hL (fun _ _ => []) one bk r o h ok rows).1.symm.trans (symb_sound (c := c') (fun t lf k p q lo hi g => (if_pos ⟨lo, hi, g⟩).trans (hL _ _ _ _ _ _ _ g)) (fun _ _ => []) one bk r o h ok rows).1
  cases o <;> cases m <;> (simp only [sem, Lay.env, c', if_neg n, D.l, List.cons_append, List.cons.injEq] at e; exact absurd e.1 (by simp))
theorem check_in {R s find p} (h : check R cap s find p L = true) (rows : ∀ r ∈ R, r.Holds w) : ∀ z ∈ s.zs, z.In (L.env w c X) (Lgd Lg) := by
  simp only [check, Bool.and_eq_true, same_eq] at h
  rw [Stm.tm_inj h.2]
  generalize hm : (fun (s : Bool) q => s && decide (R[find (toRow q)]? = some (toRow q))) = em at h
  have hE : ∀ s q, em s q = true → s = true ∧ Holds w q := fun s q e => by
    subst hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at e; exact ⟨e.1, (holds_toRow q).1 (rows _ (Array.mem_of_getElem? e.2))⟩
  have G : ∀ {A : Array Rg}, (∀ x ∈ A, x.t.In (L.env w c X) (Lgd Lg)) → ∀ r : Nat, A[r]!.t.In (L.env w c X) (Lgd Lg) := fun {A} i r => by
    by_cases l : r < A.size; rw [getElem!_pos A r l]; exact i _ (Array.getElem_mem l); rw [getElem!_neg A r l]; trivial
  have S : ∀ (l : List Op) (z : Sy Bool), (l.foldl (step L cap em) z).ok = true → (l.foldl (step L cap em) z).s = true → Inv w (L.env w c X) z.regs → (∀ x ∈ z.regs, x.t.In (L.env w c X) (Lgd Lg)) →
      ∀ x ∈ (l.foldl (step L cap em) z).regs, x.t.In (L.env w c X) (Lgd Lg) := fun l => by
    induction l with
    | nil => exact fun _ _ _ _ => id
    | cons o l ih =>
      intro z a b i j
      have u := steps_sound hL X one bk (P := (· = true)) hE l _ a b
      refine ih _ a b ((step_sound hL X one bk (P := (· = true)) hE z o u.1 u.2.1).2.2 i) ?_
      obtain ⟨A, k, s⟩ := z
      cases o <;> simp only [step, Array.mem_push, Bool.and_eq_true] at u ⊢ <;> rintro x (m | rfl)
      exacts [j x m, in_ap.2 ⟨by simpa using fun r _ => G j r, symb_in hL one bk _ _ (i.args _) u.1.2 (fold_emit (P := (· = true)) hE _ _ u.2.1).2⟩, j x m, G j _]
  simp only [Prog.run, ← Array.foldl_toList] at h ⊢
  exact List.forall_mem_map.2 fun r _ => G (S _ _ h.1.1 (fold_emit (P := (· = true)) hE _ _ h.1.2).1 (by intro x m; simp at m) (by intro x m; simp at m)) r
#print axioms check_in
end CompiledCircuits
