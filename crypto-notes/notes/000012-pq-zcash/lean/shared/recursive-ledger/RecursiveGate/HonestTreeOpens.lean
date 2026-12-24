import RecursiveGate.HonestLogExec
import RecursiveGate.HonestTrees
import RecursiveGate.CallGraphParse
/-! The honest log: one call a digest; a whole tree opens at every place. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits LedgerRules.ChainCircuits
open ChildLayoutSteps (Cell)
theorem cu_of (u) : (ofCu u).cu = u := rfl
theorem of_cu (u : Cx) : ofCu u.cu = u := rfl
theorem lo_cu (u : Cx) : lo realC u.cu = encW u.lo := (ByteBridge.cmp_eq ..).symm
theorem lo_fc (u) : lo fc u = lo realC u := (lo_cu (ofCu u)).symm
variable {F : ℕ → Tr} {E : Array Cx} {find : UInt64 → ℕ} {τ : ℕ}
local notation "Cl" => Calls F E find
theorem calls_inj (u v) (a : Cl u) (b : Cl v) (e : lo realC u = lo realC v) : u = v := by
  have : (ofCu u).lo = (ofCu v).lo := congrArg decW ((lo_cu (ofCu u)).symm.trans (e.trans (lo_cu (ofCu v))))
  unfold Calls at a b; rw [this, b] at a; exact congrArg Cx.cu (Option.some.inj a).symm
theorem inE_ok {u} (h : inE E find u = true) : Cl u.cu := by simp only [inE, Bool.and_eq_true, decide_eq_true_eq] at h; exact (if_pos h.1).trans h.2
/-- no call of the log has the key as its digest if find sends the key's first word past E -/
theorem no_key {k : Leaf.Dg} (h : find ⟨k.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨k.a⟩) (u) (a : Cl u) : lo realC u ≠ k := fun e => by
  have : (ofCu u).lo.a = ⟨k.a⟩ := congrArg (fun y => (decW y).a) ((lo_cu (ofCu u)).symm.trans e)
  rw [Calls, this, cf, if_pos h.1, Array.getElem?_eq_none h.2] at a; cases a
theorem top_fc (k m) : top fc k m = top realC k m := by
  have a : ∀ a j, chn fc k m a j = chn realC k m a j := fun a j => by induction j with | zero => rfl | succ j i => simp only [chn, i, lo_fc]
  have : ∀ h a n f, tr fc k m h a n f = tr realC k m h a n f := fun h => by induction h with | zero => exact fun _ _ _ => a .. | succ h i => intro a n f; simp only [tr, i, lo_fc]
  exact this ..
theorem wb_of {c B k m} (l : m.length ≤ 2048) (h : ∀ u ∈ (top c k m).1 :: (top c k m).2, B u) : ∃ e, WB c B e ∧ e.1.1 = cD k ∧ WholeMessageStep.ms e.1 = m ∧ dg e = cD (lo c (Leaf.n64 0, (top c k m).1.2)) :=
  ⟨((cD k, ⟨m, l⟩), xo c (cD k, ⟨m, l⟩)), ⟨rfl, h⟩, rfl, rfl, rfl⟩
theorem msg_ok {k m} (h : msgOk E find k m = true) : m.length ≤ 2048 ∧ ∃ e, WB realC Cl e ∧ e.1.1 = cD k ∧ WholeMessageStep.ms e.1 = m ∧ dg e = cD (xof fc k m 0).1 := by
  simp only [msgOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, top_fc] at h
  have := wb_of (c := realC) (k := k) (B := Cl) h.1 fun u v => cu_of u ▸ inE_ok (h.2 u v)
  rw [← lo_fc, ← top_fc] at this; exact ⟨h.1, this⟩
/-- the log has no collision, and no digest is the key if find sends the key's first word past E -/
theorem hon_nc : ¬ sig.Col (WB realC Cl) := CipherLift.nocol calls_inj
theorem hon_np {k : Leaf.Dg} (h : find ⟨k.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨k.a⟩) (e) (a : WB realC Cl e) : dg e ≠ cD k := fun x => by
  have g : ∀ {c B e}, WB c B e → dg e = cD (lo c (top c (uD e.1.1) (WholeMessageStep.ms e.1)).1) := fun a => by rw [WholeMessageStep.dg, a.1, lo, (CipherLift.top_ps a).1.2]; rfl
  exact no_key h _ (a.2 _ (.head _)) (CipherLift.cD_inj ((g a).symm.trans x))
theorem ml_get (m : Us) (i) : (ml m).getD i 0 = (m.getD i 0).toBitVec := by simp only [ml, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]; cases m[i]? <;> rfl
theorem bk_cu (m v) {b} (h : b < 16) : (bkX m b v).cu = bk (ml m) b (encW v) := by
  simp only [bkX, Cx.cu, bk, CompiledCircuits.dg, ml_get, Nat.div_eq_of_lt h, show (ml m).length = m.size by simp [ml]]; rfl
theorem go_ok {i k m} (c : ∀ b < 16, cf F E (i + b) = some (chX k m b)) : ∀ j < 16, let y := goX E find i k m j; let z := chn realC (encW k) (ml m) 0 j
    y.1 = (chX k m j).lo ∧ z.1 = (chX k m j).cu ∧ (y.2 = true → ∀ u ∈ z.1 :: z.2, Cl u)
  | 0, l => ⟨rfl, (bk_cu _ _ l).symm, fun h => List.forall_mem_singleton.2 (by
      simp only [goX, Bool.or_eq_true, decide_eq_true_eq] at h; rw [chn, ← bk_cu _ _ l]; exact h.elim (fun h => by rw [Calls, of_cu, h]; exact c 0 l) inE_ok)⟩
  | j + 1, l => by
    obtain ⟨a, b, d⟩ := go_ok c j (by omega)
    simp only [goX, chn, chX, a, b, lo_cu, Nat.zero_add, ← bk_cu _ _ l, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and] at d ⊢
    exact fun h => List.forall_mem_cons.2 ⟨h.2.elim (fun h => by rw [Calls, of_cu, h]; exact c _ l) inE_ok, d h.1⟩
theorem hX_ok {h x} (a : h < 256) (b : x < 2 ^ 28) : let T := F τ; let y := hX E find (tag τ h x) (T.k h) (T.ms h x)
    y.2 = true → y.1 = hsX (T.k h) (T.ms h x) ∧ ∃ e, WB realC Cl e ∧ WholeMessageStep.ms e.1 = ml (T.ms h x) ∧ dg e = cD (encW y.1) := fun o => by
  simp only [hX, Bool.and_eq_true, decide_eq_true_eq] at o
  have n : (ml ((F τ).ms h x)).length = ((F τ).ms h x).size := by simp [ml]
  obtain ⟨p, q, r⟩ := go_ok (F := F) (E := E) (find := find) (i := tag τ h x) (k := (F τ).k h) (m := (F τ).ms h x) (fun j u => by
    unfold cf tag; rw [if_neg (by omega)]; dsimp only; congr 2 <;> first | omega | (congr 2 <;> omega)) ((((F τ).ms h x).size - 1) / 8) (by omega)
  have t : top realC (encW ((F τ).k h)) (ml ((F τ).ms h x)) = chn realC (encW ((F τ).k h)) (ml ((F τ).ms h x)) 0 ((((F τ).ms h x).size - 1) / 8) := by
    rw [top, n, show (((F τ).ms h x).size + 127) / 128 = 1 by omega]; simp only [tr, n]; norm_num; congr 1; omega
  obtain ⟨e, e1, -, e2, e3⟩ := wb_of (B := Cl) (by omega) (t ▸ r o.1.1)
  refine ⟨p, e, e1, e2, e3.trans (congrArg cD ?_)⟩
  rw [show (hX ..).1 = _ from p, t, q, ← lo_cu]; congr 1; cases (_ / 8 : ℕ) <;> rfl
theorem sub_ok {D} (d : ∀ X, (D X).2 = true → D X = hX E find (tag τ 0 X) ((F τ).k 0) ((F τ).L X)) : ∀ h x, h < 256 → (x + 1) * 2 ^ h ≤ 2 ^ 28 → let y := sub E find τ (F τ) D h x
    y.2 = true → y.1 = hsX ((F τ).k h) ((F τ).ms h x) ∧ ∀ X, X / 2 ^ h = x → Pa (WB realC Cl) (Rn h fun j => 4 * (X.testBit j).toNat).reverse (ml ((F τ).L X)) (cD (encW y.1))
  | 0, x, a, b => fun o => by
    have e := d x o; simp only [sub] at o ⊢; rw [e] at o ⊢
    obtain ⟨p, z, q, r, s⟩ := hX_ok a (by omega) o
    exact ⟨p, fun X u => by rw [pow_zero, Nat.div_one] at u; subst u; exact s ▸ r ▸ .nil q⟩
  | h + 1, x, a, b => fun o => by
    simp only [sub, Bool.and_eq_true] at o ⊢; rw [pow_succ] at b; have := Nat.two_pow_pos h
    obtain ⟨p1, q1⟩ := sub_ok d h (2 * x) (by omega) (by nlinarith) o.1.1; obtain ⟨p2, q2⟩ := sub_ok d h (2 * x + 1) (by omega) (by nlinarith) o.1.2
    rw [p1, p2] at o ⊢; rw [p1] at q1; rw [p2] at q2
    obtain ⟨p, z, q, r, s⟩ := hX_ok a (by nlinarith) o.2
    refine ⟨p, fun X u => ?_⟩
    rw [Rn, List.range_succ, List.map_append, List.reverse_append]; erw [← s]; refine .cons q (by have := Bool.toNat_le (X.testBit h); beta_reduce; omega) ?_
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at u; beta_reduce; rw [r, Nat.testBit_eq_decide_div_mod_eq (i := h)]
    by_cases c : X / 2 ^ h % 2 = 1; exacts [by rw [decide_eq_true c]; exact q2 X (by omega), by rw [decide_eq_false c]; exact q1 X (by omega)]
theorem par_get {α} (n) (f : ℕ → α) (i) : (par n f)[i]? = if i < n then some (f i) else none := by by_cases h : i < n <;> simp [par, h, Task.spawn]
theorem w4_flat {α} (f : α → Leaf.Dg) : ∀ (l : List α) i a, l[i]? = some a → w4 (l.flatMap fun y => (f y).l) (4 * i) = cD (f a)
  | _ :: _, 0, _, e => by cases e; rfl
  | _ :: l, i + 1, a, e => w4_flat f l i a e
/-- The tree test -/
theorem tree_ok {r} (h : treeOk E find τ (F τ) r = true) : Full (WB realC Cl) (F τ).t (F τ).d (fun X => ml ((F τ).L X)) (cD r) := fun X u => by
  simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, rfl⟩ := h
  obtain ⟨-, z, e', -, w, q⟩ := msg_ok (F := F) e
  obtain ⟨k, hk⟩ : ∃ k, (F τ).d = k + 1 := ⟨_, (Nat.sub_add_cancel a).symm⟩
  simp only [hk, Nat.add_sub_cancel, pow_succ] at *
  have x : X / 2 ^ k < 2 * (F τ).t := Nat.div_lt_of_lt_mul (by nlinarith)
  have o : 8 * (X / (2 ^ k * 2)) + 4 * (X.testBit k).toNat = 4 * (X / 2 ^ k) := by
    rw [← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]; by_cases c : X / 2 ^ k % 2 = 1 <;> simp [c] <;> omega
  rw [← q, route, Nat.add_sub_cancel, pow_succ, o]
  refine .cons e' (by omega) ?_
  rw [w, w4_flat _ _ _ _ (Array.getElem?_toList.trans ((par_get _ _ _).trans (if_pos x)))]
  refine (sub_ok (fun Y v => ?_) k _ (by omega) ((Nat.mul_le_mul (show _ ≤ 2 ^ 9 by omega) (Nat.pow_le_pow_right two_pos (show k ≤ 19 by omega))).trans (by norm_num)) (d _ (Array.mem_of_getElem? ((par_get _ _ _).trans (if_pos x))))).2 X rfl
  simp only [Array.getD_eq_getD_getElem?, par_get] at v ⊢; split_ifs at v ⊢; swap; cases v
  simp [lvX, Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_add_div, Tr.L]
#print axioms tree_ok
end RecursiveGate
