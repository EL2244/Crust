import RowVerifier.TreesLine
/-! Cells against states: coins, squeezes, ground bits. -/
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle TowerProofs.SlotPrograms List
variable {ρ : Env} {F : Type} [Field F] [CharP F 2] (e : Emb F) {c : Par} {V : ℕ → ℕ → ℕ → Tm} {s : St} {y : Cell}
theorem g_es2 : ∀ (l : List Tm) i, l.length % 2 = 0 → g (es l) i = (w l (2 * i), w l (2 * i + 1))
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: l, i + 1, h => g_es2 l i (by simp at h; omega)
theorem es_len : ∀ l : List Tm, (es l).length = l.length / 2
  | [] | [_] => by simp [es]
  | _ :: _ :: l => by simp [es, es_len l]; omega
theorem v_es {m : List Tm} (h : m.length % 2 = 0) (i) : e.dK (pm ρ m) i = e.v ρ (g (es m) i) := by rw [g_es2 _ _ h, Emb.dK, pm_get, pm_get]; rfl
theorem cw0 (h : vl ρ s.1 = ol y.1) : ∀ i < 8, cw y i = (w s.1 i).v ρ := fun i l => by rw [w_v, h]; interval_cases i <;> rfl
theorem cwS (h : Cv ρ s y) : ∀ a < 3, ∀ i < 8, cw y (8 + (8 * a + i)) = (w (more s a) i).v ρ := fun a k i l => by
  rw [w_v]; interval_cases a <;> simp only [h.1, h.2.1, h.2.2] <;> interval_cases i <;> rfl
theorem sqn_v (h : Cv ρ s y) {n i} (l : i < n) (k : n ≤ 12) : e.v ρ (g (sqn s n) i) = e.el y (4 + i) := by
  have f : ∀ j < 8 * ((n + 3) / 4), (w ((range ((n + 3) / 4)).flatMap (more s)) j).v ρ = cw y (8 + j) := fun j b => by
    have m := Nat.mod_lt j (show 8 > 0 by omega)
    rw [← Nat.div_add_mod j 8, cwS h _ (by omega) _ m, w, w, getD_eq_getElem?_getD, getD_eq_getElem?_getD, flat m _ _ fun _ _ => rfl, getElem?_range (by omega)]; rfl
  rw [sqn, g, getD_eq_getElem?_getD, getElem?_take_of_lt l, ← getD_eq_getElem?_getD, ← g, g_es2 _ _ (by rw [flat_len (n := 8) _ fun _ _ => rfl]; omega), Emb.v, f _ (by omega), f _ (by omega), Emb.el]
  congr 3 <;> omega
theorem gr_le {a b} (l : a ≤ b) (h : gr b y) : gr a y := by
  unfold gr at *; ext i u
  have := congrArg (·.getLsbD i) h
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, u] at this ⊢
  simp at this ⊢; exact fun p q => by have := this p q; omega
theorem cells {P : St → Cell → Prop} {o ys} (h : Forall₂ (fun o y => vl ρ o.1 = ol y.1 ∧ P o y) o ys) : ∀ {m : List Msg}, (∀ t ∈ ground m o, t.v ρ = 0) → ∀ (j : ℕ) x, ((m.map (pm ρ ·.1)).zip ys)[j]? = some x →
    ∃ a s, m[j]? = some a ∧ o[j]? = some s ∧ x.1 = pm ρ a.1 ∧ gr a.2.2 x.2 ∧ vl ρ s.1 = ol x.2.1 ∧ P s x.2 := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rintro (_ | ⟨a, m⟩) z j x u; · simp at u
    simp only [ground, zip_cons_cons, flatMap_cons, cons_append, nil_append, forall_mem_cons, vAND] at z
    cases j with
    | zero => cases u; exact ⟨a, _, rfl, rfl, rfl, by rw [gr, cw0 h.1 _ (by omega)]; exact z.2.1, h⟩
    | succ j => exact ih z.2.2 j x u
theorem coin_v (h : vl ρ s.1 = ol y.1) : e.el y 2 = e.v ρ (coin s) ∧ e.el y 0 = e.v ρ (w s.1 0, w s.1 1) := by
  simp only [Emb.el, cw0 h, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]; exact ⟨rfl, rfl⟩
theorem plc_eq (h : Cv ρ s y) (t : c.s.t ≤ 32) (j) : plc c y j = pos c.s.d (fun k => (w (more s 0) k).v ρ) j := Fin.ext (Nat.eq_of_testBit_eq fun i => by
  have := cwS h 0 (by omega) (j / 4) (by omega)
  rw [Nat.mul_zero, Nat.zero_add] at this
  simp only [plc, pos, this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_ofBits]
  split <;> simp [*, add_comm, BitVec.getLsbD])
theorem fr_len : c.fr.length = 33 + c.s.LR := by simp [Par.fr]; omega
theorem ax_len : c.ax.length = 19 + c.s.LR := by simp [Par.ax]; omega
theorem fr_get {j a} (h : c.fr[j]? = some a) : a.2 = if j = 0 then c.s.x + 3 else if j = 32 + c.s.LR then c.s.gq else c.s.x + if 24 ≤ j ∧ j < 31 then 0 else if j = 31 + c.s.LR then 2 else 1 := by
  simp only [Par.fr, getElem?_append, getElem?_cons, getElem?_replicate, length_append, length_cons, length_replicate, getElem?_nil] at h
  split_ifs at h ⊢ <;> cases h <;> first | rfl | omega
theorem ax_get {j a} (h : c.ax[j]? = some a) : c.s.x + (if 6 ≤ j ∧ j < 13 then 0 else if j = 18 + c.s.LR then 2 else 1) ≤ a.2 ∧ (a.1 = 1 ∨ a.1 = 2) := by
  simp only [Par.ax, getElem?_append, getElem?_cons, getElem?_replicate, length_append, length_cons, length_replicate, getElem?_nil] at h
  split_ifs at h ⊢ <;> cases h <;> simp <;> omega
theorem dA_v {n j a} (g4 : 4 ≤ c.G) (l : n < c.G) (h : c.ax[j]? = some a) (i) : e.dA c n (pm ρ ((range c.G).flatMap (amsg c V · j))) i = e.v ρ (g (es (amsg c V n j)) i) := by
  have u : ∀ k, (amsg c V k j).length = 2 * a.1 := fun k => by simp [amsg, R, h]
  have k : (if (pm ρ ((range c.G).flatMap (amsg c V · j))).length < 4 * c.G then 1 else 2) = a.1 := by
    rw [pm_len, flat_len _ fun k _ => u k, length_range, nb]; rcases (ax_get h).2 with z | z <;> rw [z] <;> split <;> omega
  have f : ∀ b < 2 * a.1, w ((range c.G).flatMap (amsg c V · j)) (2 * a.1 * n + b) = w (amsg c V n j) b := fun b v => by
    rw [w, w, getD_eq_getElem?_getD, getD_eq_getElem?_getD, flat v _ _ fun k _ => u k, getElem?_range l]; rfl
  rw [Emb.dA, k]; split
  · rw [Emb.dK, pm_get, pm_get, mul_add, ← mul_assoc, add_assoc, f _ (by omega), f _ (by omega), g_es2 _ _ (by rw [u]; omega)]; rfl
  · rw [g, getD_eq_default _ _ (by rw [es_len, u]; omega), e.v0]
theorem cv_get {n j} (h : c.s.w ≤ 5) (i) : (cv20 ρ c V n j).getD i 0 = ((R 4 (V n 0) ++ col c V n j).map (fun t : Tm => t.v ρ) ++ []).getD i 0 := by
  have l : (col c V n j).length ≤ 16 := by simp [col, R]; omega
  rw [append_nil, ← vl, ← w_v, cv20]; generalize col c V n j = q at l
  by_cases u : i < 20
  · simp only [pad, dg, ← w_v, D.l]; interval_cases i <;> simp [w, R, range_succ]
  · rw [getD_eq_default _ _ (show 20 ≤ i by omega), w, getD_eq_default _ _ (by simp [R]; omega)]; rfl
theorem Jn_congr {M Cl} {x dK seed qch sd G Y co co' mm p} {u u' : List K} (a : ∀ i, u'.getD i 0 = u.getD i 0) (b : ∀ i < c.s.w + 2, co i = co' i) (h : (e.C3 (Msg := M) (Cell := Cl) c x dK seed qch).Jn sd G Y co mm p u) :
    (e.C3 c x dK seed qch).Jn sd G Y co' mm p u' := by
  have : ∀ i : Fin (c.s.w + 2), co' i = co i := fun i => (b i i.2).symm
  simp only [PC.Jn, Emb.C3, a, this] at h ⊢; exact h
end CompiledCircuits.BlakeRowVerifier
