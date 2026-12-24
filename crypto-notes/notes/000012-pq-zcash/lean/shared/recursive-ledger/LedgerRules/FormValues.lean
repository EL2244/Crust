import LedgerRules.LimbTerms
import CircuitAlgebra.RowAlgebra
/-! Values of forms and rows. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits
open TowerField RowChecker Leaf
macro "kq" : tactic => `(tactic| (apply iK_inj; simp only [iK_xor, iK_mul, iK_zero, iK_one, BitVec.ofNat_eq_ofNat]))
variable {w : Nat → K}
@[simp] theorem ev_nil : ev w [] = 0#64 := rfl
theorem ev_cons (e l) : ev w (e :: l) = kmul e.2 (w e.1) ^^^ ev w l := rfl
theorem ev_app (a b) : ev w (a ++ b) = ev w a ^^^ ev w b := by induction a <;> simp_all [ev_cons, BitVec.xor_assoc]
theorem ev_addF : ∀ n a b, ev w (addF n a b) = ev w a ^^^ ev w b
  | 0, a, b => by rw [addF, ev_app]; simp
  | _ + 1, [], b => by rw [addF, ev_app]; simp
  | _ + 1, _ :: _, [] => by rw [addF, ev_app]; simp
  | n + 1, a :: l, b :: m => by
    rw [addF]; split
    · next h =>
      split
      · next e => rw [ev_addF n, ev_cons, ev_cons, h, e]; kq; linear_combination (-(iK b.2 * iK (w b.1))) * k2
      · rw [ev_cons, ev_addF n, ev_cons, ev_cons, h]; kq; ring
    · split <;> (rw [ev_cons, ev_addF n]; simp only [ev_cons]; kq; ring)
@[simp] theorem ev_add (a b) : ev w (add a b) = ev w a ^^^ ev w b := ev_addF ..
@[simp] theorem ev_scl (c a) : ev w (scl c a) = kmul (ev w a) c := by
  unfold scl; split; · next h => simp [h]
  split; · next h => simp [h]
  induction a with
  | nil => simp
  | cons e l ih => rw [List.map_cons, ev_cons, ev_cons, ih]; kq; ring
@[simp] theorem ev_vr (c) : ev w (vr c) = w c := by simp [vr, ev_cons]
theorem ev_ck (one : w 168 = 1#64) (c) : ev w (ck c) = c := by unfold ck; split <;> simp [*, ev_cons]
theorem ev_const (one : w 168 = 1#64) : ∀ a : Kv, a.all (·.1 = 168) = true → ev (fun _ => 1) a = ev w a
  | [], _ => rfl
  | e :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ev_cons, ev_cons, ev_const one l h.2, h.1, one]; rfl
def dot (w : Nat → K) : List (Kv × Kv) → K
  | [] => 0
  | p :: l => kmul (ev w p.1) (ev w p.2) ^^^ dot w l
def Holds (w : Nat → K) (q : Rq) : Prop := dot w q.1 = ev w q.2
theorem xz {a b : K} : 0#64 = a ^^^ b ↔ a = b := eq_comm.trans BitVec.xor_eq_zero_iff
theorem holds_eq (a b) : Holds w (eqR a b) ↔ ev w a = ev w b := by simp [Holds, eqR, dot, xz]
theorem holds_mul (a b c) : Holds w ([(a, b)], c) ↔ kmul (ev w a) (ev w b) = ev w c := by simp [Holds, dot]
theorem holds_zero (c) : Holds w ([], c) ↔ ev w c = 0#64 := eq_comm
theorem holds_wire (x c o n) : (∀ q ∈ wire x c o n, Holds w q) ↔ ∀ i < n, w (c + i) = ev w (x.getD (o + i) []) := by
  simp only [wire, List.forall_mem_map, List.mem_range, holds_eq, ev_vr]
theorem dot_prs (f) : ∀ x : List Kv, dot w (prs f x).1 ^^^ ev w (prs f x).2 = ev w f ^^^ dotK (x.map (ev w))
  | [] => by simp [prs, dot, dotK]
  | [_] => by simp [prs, dot, dotK]
  | a :: b :: l => by simp only [prs, dot, List.map_cons, dotK, BitVec.xor_assoc, dot_prs f l]; kq; ring
theorem holds_prs (f x) : Holds w (prs f x) ↔ ev w f = dotK (x.map (ev w)) := by rw [Holds, ← xz, dot_prs, xz]
theorem dot_fx : ∀ x : List Kv, dotK ((fx 0 x).map (ev w)) = (dotF (x.map (ev w))).c0 ∧ dotK ((fx 1 x).map (ev w)) = (dotF (x.map (ev w))).c1 ∧ dotK ((fx 2 x).map (ev w)) = (dotF (x.map (ev w))).c2
  | a :: b :: c :: d :: e :: f :: l => by
    have := dot_fx l
    simp only [fx, List.map_cons, List.cons_append, List.nil_append, dotK, dotF, fadd, fmul, this, ev_add, ite_true, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
    refine ⟨?_, ?_, ?_⟩ <;> kq <;> ring
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => ⟨rfl, rfl, rfl⟩
theorem sum_bits (f : Nat → Kv) (i) : ∀ l : List Nat, l.Nodup → (∀ j ∈ l, j < 64 ∧ (ev w (f j) = 0#64 ∨ ev w (f j) = 1#64)) →
    (ev w (l.foldr (fun j => add (scl (.twoPow 64 j) (f j))) [])).getLsbD i = decide (i ∈ l ∧ ev w (f i) = 1#64)
  | [], _, _ => by simp
  | j :: l, d, h => by
    have k := h j (.head _); have n := (List.nodup_cons.1 d).1
    rw [List.foldr_cons, ev_add, ev_scl, BitVec.getLsbD_xor, sum_bits f i l (List.nodup_cons.1 d).2 fun a m => h a (.tail _ m)]
    by_cases e : j = i
    · subst e; rcases k.2 with u | u <;> simp [u, n, k.1]
    · rcases k.2 with u | u <;> simp [u, e, Ne.symm e]
theorem lcv_toL (x) : lcv w (toL x) = kT (ev w x) := by
  induction x with
  | nil => rfl
  | cons e l ih => rw [toL, List.map_cons, lcv_cons, ← toL, ih, ev_cons]; simp [kT, fadd, fmul]
theorem holds_toRow (q) : (toRow q).Holds w ↔ Holds w q := by
  have : ∀ ps : List (Kv × Kv), dotv w (ps.map fun p => (toL p.1, toL p.2)) = kT (dot w ps) := fun ps => by
    induction ps with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, dotv, dot, lcv_toL, ih]; simp [kT, fadd, fmul]
  rw [toRow, holds_norm, RowChecker.Row.Holds, this, lcv_toL]
  exact ⟨congrArg T.c0, congrArg kT⟩
theorem same_eq {a b} : same a b = true ↔ a = b := @decide_eq_true_iff (a = b) (deq a b)
theorem tup_inj : ∀ {a b}, tup a = tup b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: m, h => by
    have h : Tm.cons a (tup l) = .cons b (tup m) := h
    injection h with h1 h2; rw [h1, tup_inj h2]
theorem Stm.tm_inj {s t : Stm} (h : s.tm = t.tm) : s = t := by
  have := tup_inj h; simp only [List.cons.injEq, and_true] at this
  cases s; cases t; simp only [Stm.mk.injEq]; exact ⟨tup_inj this.1, tup_inj this.2.1, tup_inj this.2.2⟩
theorem ev_tup (ρ) (l) : (tup l).ev ρ = l.map (·.v ρ) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (_ :: ·) ih
theorem ev_ap (ρ o l) : (ap o l).ev ρ = sem ρ o (l.map (·.v ρ)) := by rw [ap, Tm.ev, ev_tup]
end CompiledCircuits
