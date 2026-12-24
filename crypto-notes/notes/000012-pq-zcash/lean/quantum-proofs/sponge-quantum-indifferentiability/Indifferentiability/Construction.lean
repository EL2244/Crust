import Indifferentiability.Primitive
/-! One construction query, as 2k − 1 primitive queries with work registers. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt del)

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
variable {W : Type} [Fintype W]
/-- The registers with the work registers Z_i. -/
abbrev Ext (W R C : Type) (ℓ : ℕ) := Regs W R C ℓ × (Fin ℓ → R × C)
variable (str : W → Str R ℓ) (sel : W → Fin ℓ → Bool)
/-- The construction query when F is held in the cells. -/
def XF : Matrix (Ext W R C ℓ × Ideal R C ℓ) (Ext W R C ℓ × Ideal R C ℓ) ℂ := look fun a i =>
  if ∀ j, i.2 ((str a.1.1).pre j) ≠ none then some (addF (fun w => ((i.2 w).map (·.1)).getD 0) str sel a.1, a.2) else none
/-- The errors of the query that finds i pairs, against the permutation and against the ideal world. -/
def e₁ (R C : Type) [Fintype R] [Fintype C] (i : ℕ) : ℝ :=
  2 * del (Fintype.card (R × C)) (i + 1) + 3 * √(zeta C i) + 2 * (√(Fintype.card (R × C)))⁻¹
/-- The first error, when the real state has length α and the state on records has length β. -/
def e₃ (R C : Type) [Fintype R] [Fintype C] (α β : ℝ) (i : ℕ) : ℝ :=
  (2 * del (Fintype.card (R × C)) (i + 1) + 3 * √(zeta C i)) * α + 2 * (√(Fintype.card (R × C)))⁻¹ * β
def e₂ (C : Type) [Fintype C] (i : ℕ) : ℝ :=
  6 * √2 * (√(Fintype.card C))⁻¹ * √(i + 1) + 3 * (√(Fintype.card C))⁻¹ + 3 * √(zeta C i)
theorem addF_inj (f f' : Str R ℓ → R) (a a' : Regs W R C ℓ) (h : addF f str sel a = addF f' str sel a')
    (e : ∀ j, f ((str a.1).pre j) = f' ((str a.1).pre j)) : a = a' := by
  obtain ⟨a, z, y⟩ := a
  obtain ⟨a', z', y'⟩ := a'
  simp only [addF, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  simp only at e
  simp only [e] at h
  exact congrArg _ (congrArg _ (funext fun i => add_right_cancel (congrFun h i)))
theorem XF_con : Con (fun _ => True) (XF str sel : Matrix (Ext W R C ℓ × Ideal R C ℓ) _ ℂ) := look_con fun a a₁ a' i h k => by
  split_ifs at h k
  have := (Option.some.inj h).trans (Option.some.inj k).symm
  exact Prod.ext (addF_inj str sel _ _ _ _ (Prod.mk.inj this).1 fun _ => rfl) (Prod.mk.inj this).2
section rel
variable {A : Type} [Fintype A] {t : ℕ} {ε : ℝ} {f : Equiv.Perm (R × C) → A → ℂ} {ψ : A × Rc (R × C) → ℂ}
theorem rel_H {α : ℝ} (r : Rel t ε f ψ) (n : Av α f) (h : 2 * (t + 1) + 1 < Fintype.card (R × C)) (z : zeta C t ≤ 1 / 2)
    (Q : Call A (R × C)) (o : ∀ a, Q.ad a = none → Q.act a 0 = a) :
    Rel (t + 1) (ε + (2 * del (Fintype.card (R × C)) (t + 1) + 3 * √(zeta C t)) * α) (fun π => Q.real π *ᵥ f π) (HX Q ℓ *ᵥ ψ) :=
  r.call n h Q (lkH_reads Q o) zeta0 z fun D b m l => le_trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_le_univ _) (by linarith)) (fresh_many b m l)
/-- A cell that holds a known value is hardly moved. -/
theorem thin {x y : R × C} (z : zeta C t ≤ 1 / 2) : Near (fun D => (rest (some (false, x)) D).card ≤ t ∧ (x, y) ∈ D)
    (swp (parH (some (false, x)))) (pk some) (2 * (√(Fintype.card (R × C)))⁻¹) := fun v o => by
  have N : (0 : ℝ) < Fintype.card (R × C) := by exact_mod_cast Fintype.card_pos
  have g : ∀ D E, parH (some (false, x)) D = some E → val false x E = none := fun D E h => by
    obtain ⟨y', m, a, rfl, -⟩ := parX_iff.1 h; exact val_gone m a
  rw [pk_one]
  refine (swp_thin (σ := 2 / Fintype.card (R × C)) (parX_wf _ _) (by positivity) (fun D E h c => val_none.1 (g D E h) y c.2)
    (fun E => ?_) o).trans_eq ?_
  · by_cases e : ∃ D, parH (some (false, x)) D = some E ∧ (rest (some (false, x)) D).card ≤ t
    swap
    · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun D k => e ⟨D, by simp only [mem_filter, mem_kids] at k; exact ⟨k.1, k.2.1⟩⟩)]
      simp; positivity
    obtain ⟨D, h, e⟩ := e
    have k := kids_many z (parX_mt h).2 ((parX_rest h).1 ▸ e) (g D E h) le_rfl
    refine le_trans (Nat.cast_le.2 (card_le_card (t := {insert (x, y) E}) fun D' e' => mem_singleton.2 ?_)) ?_
    · simp only [mem_filter, mem_kids] at e'
      obtain ⟨y', m, a, rfl, -⟩ := parX_iff.1 e'.1
      rw [← m.2 _ a _ e'.2.2 (Or.inl rfl), insert_erase a]
    · rw [card_singleton, div_mul_eq_mul_div, le_div_iff₀ N]; push_cast; nlinarith
  · rw [show 2 * (2 / (Fintype.card (R × C) : ℝ)) = 2 ^ 2 / Fintype.card (R × C) by ring, Real.sqrt_div (by norm_num), Real.sqrt_sq two_pos.le,
      div_eq_mul_inv]
end rel
/-- The prefix of j blocks. -/
def pl (w : Str R ℓ) (j : ℕ) : List R := w.1.drop (w.1.length - j)
theorem pl_succ (w : Str R ℓ) {j : ℕ} (h : j < w.1.length) : pl w (j + 1) = (w.pre j).last :: pl w j := by
  rw [show pl w (j + 1) = (w.pre j).1 from rfl, (w.pre j).eq_cons, Str.pre, List.tail_drop, pl]
  congr 2; omega
theorem pl_len (w : Str R ℓ) {j : ℕ} (h : j ≤ w.1.length) : (pl w j).length = j := by rw [pl, List.length_drop]; omega
theorem pl_zero (w : Str R ℓ) : pl w 0 = [] := by simp [pl]
theorem pre_top (w : Str R ℓ) {j : ℕ} (h : w.1.length ≤ j + 1) : w.pre j = w.pre (w.1.length - 1) := by
  simp only [Str.pre]; congr 2; omega
def zg (z : Fin ℓ → R × C) : ℕ → R × C
  | 0 => 0
  | j + 1 => if h : j < ℓ then z ⟨j, h⟩ else 0
def pt (a : Ext W R C ℓ) (j : ℕ) : R × C := zg a.2 j + (((str a.1.1).pre j).last, 0)
theorem zg_congr {z z' : Fin ℓ → R × C} {j : ℕ} (h : ∀ i : Fin ℓ, i < j → z i = z' i) : zg z j = zg z' j := by
  cases j
  · rfl
  · simp only [zg]; split_ifs; exacts [h _ (Nat.lt_succ_self _), rfl]
/-- Block j into Z_j, and the last block. -/
def stepC (j : ℕ) : Call (Ext W R C ℓ) (R × C) where
  ad a := if j + 1 < (str a.1.1).1.length then some (false, pt str a j) else none
  act a y := (a.1, fun i => if i = j then a.2 i + y else a.2 i)
  inj a a' y _ h := Prod.ext (Prod.mk.inj h).1 (funext fun i => by
    have := congrFun (Prod.mk.inj h).2 i
    split_ifs at this; exacts [add_right_cancel this, this])
  fix a y := by simp only [pt]; rw [zg_congr fun i h => if_neg h.ne]
def midC : Call (Ext W R C ℓ) (R × C) where
  ad a := some (false, pt str a ((str a.1.1).1.length - 1))
  act a y := (addF (fun w => if w = str a.1.1 then y.1 else (zg a.2 w.1.length).1) str sel a.1, a.2)
  inj a a' y _ h := by
    have e := (Prod.mk.inj h).2
    have e' : a.1.1 = a'.1.1 := congrArg (·.1.1) h
    exact Prod.ext (addF_inj str sel _ _ _ _ (Prod.mk.inj h).1 fun _ => by simp only [e, e']) e
  fix _ _ := rfl
def Call.fn {A X : Type} (Q : Call A X) (π : Equiv.Perm X) (a : A) : A := ((Q.ad a).map fun q => Q.act a (answer π q)).getD a
def proc (π : Equiv.Perm (R × C)) : ℕ → ℕ → Ext W R C ℓ → Ext W R C ℓ
  | 0, _, a => (midC str sel).fn π a
  | d + 1, j, a => (stepC str j).fn π (proc π d (j + 1) ((stepC str j).fn π a))
/-- The work registers hold the first lv states, and 0 after them. -/
def Zc (lv : W → ℕ) (a : Ext W R C ℓ) (g : GTab R C ℓ) : Prop :=
  ∀ i : Fin ℓ, (i < lv a.1.1 → g ((str a.1.1).pre i) = some (a.2 i)) ∧ (lv a.1.1 ≤ i → a.2 i = 0)
def lev (j : ℕ) (a : W) : ℕ := min j ((str a).1.length - 1)
theorem len_pos (w : Str R ℓ) : 0 < w.1.length := List.length_pos_iff.2 w.2.1
theorem pre_last (w : Str R ℓ) : w.pre (w.1.length - 1) = w := Subtype.ext (by
  have := len_pos w; simp only [Str.pre]; rw [show w.1.length - (w.1.length - 1 + 1) = 0 by omega]; rfl)
theorem pre_len (w : Str R ℓ) {j : ℕ} (h : j < w.1.length) : (w.pre j).1.length = j + 1 := pl_len w h
variable {str}
theorem Zc.zg {lv : W → ℕ} {a : Ext W R C ℓ} {f : List R → Option (R × C)} (f0 : f [] = some 0) (h : Zc str lv a fun w => f w.1) {j : ℕ}
    (l : j ≤ lv a.1.1) (n : j < (str a.1.1).1.length) : f (pl (str a.1.1) j) = some (zg a.2 j) := by
  cases j
  · rw [pl_zero]; exact f0
  · have := (str a.1.1).2.2
    rw [SpongeIndiff.zg, dif_pos (by omega)]; exact (h ⟨_, by omega⟩).1 l
/-- Writing block j, and erasing it. -/
theorem Zc.push {j : ℕ} {a : Ext W R C ℓ} {g : GTab R C ℓ} (h : Zc str (lev str j) a g) {y : R × C}
    (k : if j + 1 < (str a.1.1).1.length then g ((str a.1.1).pre j) = some y else y = 0) : Zc str (lev str (j + 1)) ((stepC str j).act a y) g := fun i => by
  have := h i
  simp only [lev, stepC] at this ⊢
  by_cases c : j + 1 < (str a.1.1).1.length <;> by_cases d : i.1 = j <;> simp only [c, if_true, if_false] at k <;>
    first | rw [if_pos d] | rw [if_neg d]
  · exact ⟨fun _ => by rw [this.2 (by omega), zero_add, d, k], fun _ => by omega⟩
  · exact ⟨fun _ => this.1 (by omega), fun _ => this.2 (by omega)⟩
  · exact ⟨fun _ => by omega, fun _ => by rw [this.2 (by omega), k, add_zero]⟩
  · exact ⟨fun _ => this.1 (by omega), fun _ => this.2 (by omega)⟩
theorem Zc.pop {j : ℕ} {a : Ext W R C ℓ} {g : GTab R C ℓ} (h : Zc str (lev str (j + 1)) a g) {y : R × C}
    (k : if j + 1 < (str a.1.1).1.length then g ((str a.1.1).pre j) = some y else y = 0) : Zc str (lev str j) ((stepC str j).act a y) g := fun i => by
  have := h i
  simp only [lev, stepC] at this ⊢
  by_cases c : j + 1 < (str a.1.1).1.length <;> by_cases d : i.1 = j <;> simp only [c, if_true, if_false] at k <;>
    first | rw [if_pos d] | rw [if_neg d]
  · refine ⟨fun _ => by omega, fun _ => ?_⟩
    rw [Option.some.inj ((this.1 (by omega)).symm.trans (d ▸ k))]
    exact Prod.ext (ZModModule.add_self _) (ZModModule.add_self _)
  · exact ⟨fun _ => this.1 (by omega), fun _ => this.2 (by omega)⟩
  · exact ⟨fun _ => by omega, fun _ => by rw [this.2 (by omega), k, add_zero]⟩
  · exact ⟨fun _ => this.1 (by omega), fun _ => this.2 (by omega)⟩
theorem Zc.uniq {lv : W → ℕ} {a a' : Ext W R C ℓ} {g : GTab R C ℓ} (h : Zc str lv a g) (k : Zc str lv a' g) (e : a.1 = a'.1) : a = a' :=
  Prod.ext e (funext fun i => by
    have k := k i
    rw [← e] at k
    exact (lt_or_ge i.1 (lv a.1.1)).elim (fun l => Option.some.inj (((h i).1 l).symm.trans (k.1 l))) fun l => ((h i).2 l).trans (k.2 l).symm)
theorem mid_act {j : ℕ} {a : Ext W R C ℓ} {f : List R → Option (R × C)} (f0 : f [] = some 0) (h : Zc str (lev str j) a fun w => f w.1)
    (l : (str a.1.1).1.length ≤ j + 1) {y : R × C} (k : f (str a.1.1).1 = some y) :
    (∀ i, f ((str a.1.1).pre i).1 ≠ none) ∧ (midC str sel).act a y = (addF (fun w => ((f w.1).map (·.1)).getD 0) str sel a.1, a.2) := by
  have p := len_pos (str a.1.1)
  have e : ∀ i, f ((str a.1.1).pre i).1 = some (if (str a.1.1).pre i = str a.1.1 then y else zg a.2 ((str a.1.1).pre i).1.length) := fun i => by
    by_cases c : (str a.1.1).1.length ≤ i + 1
    · rw [pre_top _ c, pre_last, if_pos rfl, k]
    · rw [if_neg fun e => by have := pre_len (str a.1.1) (j := i) (by omega); rw [e] at this; omega, pre_len _ (by omega)]
      exact h.zg f0 (j := i + 1) (by simp only [lev]; omega) (by omega)
  refine ⟨fun i => by simp [e], Prod.ext ?_ rfl⟩
  simp only [midC, addF, e, Option.map_some, Option.getD_some, apply_ite Prod.fst]
theorem step_fn (π : Equiv.Perm (R × C)) {j j' : ℕ} {a : Ext W R C ℓ} (h : Zc str (lev str j') a fun w => some (absorb π w.1)) (l : j ≤ j') :
    ∃ y, (stepC str j).fn π a = (stepC str j).act a y ∧
      if j + 1 < (str a.1.1).1.length then some (absorb π ((str a.1.1).pre j).1) = some y else y = 0 := by
  by_cases c : j + 1 < (str a.1.1).1.length
  · refine ⟨π (pt str a j), by simp [Call.fn, stepC, c, answer], ?_⟩
    rw [if_pos c, show ((str a.1.1).pre j).1 = _ from pl_succ _ (by omega), absorb,
      Option.some.inj (h.zg (f := fun w => some (absorb π w)) rfl (j := j) (by simp only [lev]; omega) (by omega))]; rfl
  · exact ⟨0, by simp [Call.fn, stepC, c], by rw [if_neg c]⟩
/-- With a permutation, the procedure is the construction query. -/
theorem proc_eq (π : Equiv.Perm (R × C)) : ∀ d j (a : Ext W R C ℓ), (str a.1.1).1.length ≤ j + d + 1 →
    (Zc str (lev str j) a fun w => some (absorb π w.1)) → proc str sel π d j a = (addF (sponge π) str sel a.1, a.2)
  | 0, j, a, l, h => by
    have p := len_pos (str a.1.1)
    refine Eq.trans ?_ (mid_act sel (f := fun w => some (absorb π w)) rfl h l rfl).2
    have := pl_succ (str a.1.1) (j := (str a.1.1).1.length - 1) (by omega)
    rw [show pl (str a.1.1) ((str a.1.1).1.length - 1 + 1) = _ from congrArg Subtype.val (pre_last _)] at this
    rw [proc, this, absorb, Option.some.inj (h.zg (f := fun w => some (absorb π w)) rfl (j := (str a.1.1).1.length - 1)
      (by simp only [lev]; omega) (by omega))]
    rfl
  | d + 1, j, a, l, h => by
    obtain ⟨y, e, k⟩ := step_fn π h le_rfl
    have h' := h.push k
    rw [proc, e, proc_eq π d (j + 1) _ (by simp only [stepC]; omega) h']
    have h'' : Zc str (lev str (j + 1)) (addF (sponge π) str sel a.1, ((stepC str j).act a y).2) fun w => some (absorb π w.1) := h'
    obtain ⟨y', e', k'⟩ := step_fn π h'' j.le_succ
    exact e'.trans ((h''.pop k').uniq (a' := (addF (sponge π) str sel a.1, a.2)) h rfl)
/-- U at the prefixes of at most j blocks. -/
def ovP (j : ℕ) (w u : Str R ℓ) : Option Bool := if ∃ i < j, u = w.pre i then some false else none
theorem ovP_succ (j : ℕ) (w : Str R ℓ) : ovP (j + 1) w = Function.update (ovP j w) (w.pre j) (some false) := funext fun u => by
  by_cases c : u = w.pre j
  · rw [c, Function.update_self, ovP, if_pos ⟨j, j.lt_succ_self, rfl⟩]
  · rw [Function.update_of_ne c]
    exact if_congr ⟨fun ⟨i, a, b⟩ => ⟨i, by_contra fun n => c (by rw [b]; congr 1; omega), b⟩, fun ⟨i, a, b⟩ => ⟨i, by omega, b⟩⟩ rfl rfl
theorem pre_ne {w : Str R ℓ} {i j : ℕ} (a : i < j) (h : j < w.1.length) : w.pre j ≠ w.pre i := fun e => by
  have := pre_len w h; rw [e, pre_len w (a.trans h)] at this; omega
theorem pre_up {w u : Str R ℓ} {j : ℕ} (h : j < w.1.length) (e : (w.pre j).up = some u) : ∃ i, j = i + 1 ∧ u = w.pre i := by
  rw [up_iff, show (w.pre j).1 = _ from pl_succ w h, List.tail_cons] at e
  cases j
  · exact absurd (e.symm.trans (pl_zero w)) u.2.1
  · exact ⟨_, rfl, Subtype.ext e.symm⟩
def rz {B : Type} (x : Ext W R C ℓ × B) : Option (Ext W R C ℓ × B) := some ((x.1.1, 0), x.2)
variable (str)
def KZ (lv : W → ℕ) : Matrix (Ext W R C ℓ × Ideal R C ℓ) (Ext W R C ℓ × OTab R C × GTab R C ℓ) ℂ := bk fun a => TG (ovP (lv a.1.1) (str a.1.1))
/-- The isometry when the first lv prefixes are held open; the work registers are dropped. -/
def Tj (lv : W → ℕ) : Matrix (Ext W R C ℓ × Ideal R C ℓ) (Ext W R C ℓ × Rc (R × C)) ℂ :=
  KZ str lv * pk fun x => some ((x.1.1, 0), unf ℓ x.2)
def InvR (lv : W → ℕ) (Q : Call (Ext W R C ℓ) (R × C)) (t : ℕ) (x : Ext W R C ℓ × Rc (R × C)) : Prop :=
  (CF ℓ x.2 ∧ (rest (Q.ad x.1) x.2).card ≤ t) ∧ Zc str lv x.1 (unf ℓ x.2).2
def Inv (lv : W → ℕ) (t : ℕ) (x : Ext W R C ℓ × Rc (R × C)) : Prop := (CF ℓ x.2 ∧ x.2.card ≤ t) ∧ Zc str lv x.1 (unf ℓ x.2).2
/-- Q asks, or not, at the point after lv blocks. -/
def Asks (Q : Call (Ext W R C ℓ) (R × C)) (lv lv' : W → ℕ) : Prop := ∀ a,
  (Q.ad a = some (false, pt str a (lv a.1.1)) ∧ lv a.1.1 < (str a.1.1).1.length ∧ lv' a.1.1 = lv a.1.1 + 1) ∨ (Q.ad a = none ∧ lv' a.1.1 = lv a.1.1)
variable {str}
theorem bk_pk {A B B' : Type} [Fintype A] [Fintype B] [Fintype B'] (f : B → B') :
    bk (fun _ : A => pk fun b => some (f b)) = pk fun x => some (x.1, f x.2) := by
  ext ⟨a', b'⟩ ⟨a, b⟩; by_cases h : a' = a <;> simp [bk, pk, h, eq_comm (a := a)]
theorem bk_nz {A B B' : Type} [Fintype A] [Fintype B] [Fintype B'] {M : A → Matrix B' B ℂ} {x' : A × B'} {x : A × B} (h : bk M x' x ≠ 0) :
    x'.1 = x.1 ∧ M x.1 x'.2 x.2 ≠ 0 := by_contra fun n => h (ite_eq_right_iff.2 fun e => by_contra fun z => n ⟨e, z⟩)
theorem rz_bk {B B' : Type} [Fintype B] [Fintype B'] (M : W → Matrix B' B ℂ) :
    pk rz * bk (fun a : Ext W R C ℓ => M a.1.1) = bk (fun a => M a.1.1) * pk rz := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  rw [mul_pk, Matrix.mul_apply, sum_eq_single (a, b') (fun x _ n => by
    by_cases h : x.1 = a
    · exact mul_eq_zero_of_left (by_contra fun z => n (Prod.ext h (Prod.mk.inj (Option.some.inj (pk_nz z))).2)) _
    · rw [bk, of_apply, if_neg h, mul_zero]) (by simp)]
  by_cases h : a' = (a.1, 0) <;> simp [bk, pk, rz, h, eq_comm (a := (a.1, _))]
variable {Q : Call (Ext W R C ℓ) (R × C)} {lv lv' : W → ℕ} {t : ℕ} (as : Asks str Q lv lv')
theorem InvR.node {x : Ext W R C ℓ × Rc (R × C)} (h : InvR str lv Q t x) (l : lv x.1.1.1 < (str x.1.1.1).1.length) :
    node x.2 (pl (str x.1.1.1) (lv x.1.1.1)) = some (zg x.1.2 (lv x.1.1.1)) := Zc.zg (f := SpongeIndiff.node x.2) rfl h.2 le_rfl l
include as
theorem inv_cl (a : Ext W R C ℓ) : Cl (parH (Q.ad a)) fun D => InvR str lv Q t (a, D) := fun D E h => by
  simp only [InvR]
  rw [← show _ ∧ _ ↔ _ ∧ _ from cl_rest _ D E h]
  refine and_congr_right fun c => ?_
  rcases as a with ⟨e, l, -⟩ | ⟨e, -⟩
  swap; · simp [e, parH, parX] at h
  rw [e] at h
  have L := (str a.1.1).2.2
  have k : node D (pl (str a.1.1) (lv a.1.1)) = some (zg a.2 (lv a.1.1)) ∨ node E (pl (str a.1.1) (lv a.1.1)) = some (zg a.2 (lv a.1.1)) →
      ∀ i < lv a.1.1, node D ((str a.1.1).pre i).1 = node E ((str a.1.1).pre i).1 := fun n i b =>
    node_keep c.1 (by rw [pl_len _ l.le]; omega) h n (by simp [pt]) ((str a.1.1).pre i).2.2 fun e => by
      have := congrArg List.length e
      rw [pre_len _ (by omega), List.length_cons, pl_len _ l.le] at this; omega
  exact ⟨fun z i => ⟨fun b => (k (Or.inl (Zc.zg (f := node D) rfl z le_rfl l)) i b).symm.trans ((z i).1 b), (z i).2⟩,
    fun z i => ⟨fun b => (k (Or.inr (Zc.zg (f := node E) rfl z le_rfl l)) i b).trans ((z i).1 b), (z i).2⟩⟩
theorem inv_sw : Keeps (InvR str lv Q t) (InvR str lv Q t) (Q.sw Fresh) := bk_keeps fun a => swp_keeps (parX_wf _ _) (inv_cl as a)
/-- Lemma 22(2): decompressing the next cell. -/
theorem down (z : zeta C t ≤ 1 / 2) : Near (InvR str lv Q t) (Tj str lv' * Q.sw Fresh) (Tj str lv) (1.5 * √(zeta C t)) := by
  let G : W → Matrix (OTab R C × GTab R C ℓ) (OTab R C × GTab R C ℓ) ℂ := fun a =>
    bk fun _ => swp (if lv' a = lv a then fun _ => none else parG ((str a).pre (lv a)))
  let S : Ext W R C ℓ × OTab R C × GTab R C ℓ → Prop := fun x => (PC x.2.2 ∧ ∀ u, ((str x.1.1.1).pre (lv x.1.1.1)).up = some u →
    lv x.1.1.1 < (str x.1.1.1).1.length → x.2.2 u ≠ none) ∧ Zc str lv x.1 x.2.2
  have k : ∀ a, Keeps (fun D => InvR str lv Q t (a, D)) (fun c => S (a, c)) (pk fun D => some (unf ℓ D)) := fun a => keeps_of fun D _ c z =>
    Option.some.inj (pk_nz z) ▸ ⟨⟨unf_pc D, fun u b l => by
      obtain ⟨i, e, rfl⟩ := pre_up l b
      have := (str a.1.1).2.2
      simp only at l e
      exact ne_of_eq_of_ne ((c.2 ⟨i, by omega⟩).1 (by simp only; omega)) (Option.some_ne_none _)⟩, c.2⟩
  have n : Near (InvR str lv Q t) (bk fun a => pk (fun D => some (unf ℓ D)) * swp (parH (Q.ad a)))
      (bk fun a => G a.1.1 * pk fun D => some (unf ℓ D)) (1.5 * √(zeta C t)) := bk_near (by positivity) fun a => by
    rcases as a with ⟨e, l, e'⟩ | ⟨e, e'⟩
    · have := (str a.1.1).2.2
      simp only [G]
      rw [if_neg (by omega), e]
      exact (file_node z (by rw [pl_len _ l.le]; omega) (pl_succ _ l)).mono (fun D c => ⟨c.1.1, (e ▸ c.1.2 :), c.node l⟩) le_rfl
    · simp only [G]
      rw [if_pos e', e]
      refine Near.mono (.of_eq fun v _ => ?_) (fun _ h => h) (by positivity)
      rw [← mulVec_mulVec, ← mulVec_mulVec, show parH none = fun _ => none from rfl, swp_none, ← swp_bk]
      exact (swp_none _).symm
  have g : ∀ a, Keeps (fun c => S (a, c)) (fun c => S (a, c)) (G a.1.1) := fun a => bk_keeps fun o => by
    rcases as a with ⟨-, l, e'⟩ | ⟨-, e'⟩
    · rw [if_neg (by omega)]
      refine swp_keeps (parG_wf _) fun g g' h => and_congr (by simpa only [l, true_imp_iff] using cl_G _ g g' h) ?_
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact forall_congr' fun i => and_congr_left' (imp_congr_right fun b => by simp only [Function.update_of_ne (pre_ne b l).symm])
    · rw [if_pos e']; exact fun v o => by rwa [swp_none]
  have c : Con S (KZ str lv' * pk rz) := Con.mul (S' := fun x => PC x.2.2) (bk_con fun _ => TG_con _)
    (keeps_of fun x _ c z => Option.some.inj (pk_nz z) ▸ c.1.1) (pk_con fun x x' _ c c' a b => by
      obtain ⟨e, e'⟩ := Prod.mk.inj (Option.some.inj (a.trans b.symm))
      exact Prod.ext (c.2.uniq (e' ▸ c'.2) (Prod.mk.inj e).1) e')
  have := n.left c (bk_keeps fun a => (k a).mul (swp_keeps (parX_wf _ _) (inv_cl as a))) (bk_keeps fun a => (g a).mul (k a))
  rw [← bk_mul, ← bk_mul, bk_pk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (pk rz), Matrix.mul_assoc _ (pk rz), rz_bk, pk_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (pk rz), pk_mul] at this
  refine Eq.mp (congrArg (Near _ _ · _) ?_) this
  rw [Tj, KZ, KZ, bk_mul]
  congr 2; funext a
  rcases as a with ⟨-, l, e'⟩ | ⟨-, e'⟩
  · simp only [G, TG]
    rw [bk_mul, if_neg (by omega), e', ovP_succ, TT_G (if_neg fun ⟨i, b, c⟩ => pre_ne b l c) fun u b => by
      obtain ⟨i, e, rfl⟩ := pre_up l b
      rw [ovP, if_pos ⟨i, by omega, rfl⟩]; simp]
  · simp only [G, TG]
    rw [bk_mul, if_pos e', e']
    exact congrArg bk (funext fun _ => Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, swp_none])
/-- On the tree the lookup reads the next cell. -/
theorem lk_cell {a : Ext W R C ℓ} {D : Rc (R × C)} (h : InvR str lv Q t (a, D)) :
    lkH Q ℓ a D = (if lv' a.1.1 = lv a.1.1 then some 0 else node D ((str a.1.1).pre (lv a.1.1)).1).map (Q.act a) := by
  rcases as a with ⟨e, l, e'⟩ | ⟨e, e'⟩
  · have := (str a.1.1).2.2
    have n := h.node l
    rw [lkH, e, if_neg (by omega), show ((str a.1.1).pre (lv a.1.1)).1 = _ from pl_succ _ l, node, n, Option.bind_some, valH,
      if_pos ⟨rfl, _, _, by rw [pl_len _ l.le]; omega, n, by simp [pt]⟩, pt]
    cases val false _ D <;> rfl
  · rw [lkH, e, if_pos e']; rfl
omit as
theorem asks_step (j : ℕ) : Asks (C := C) str (stepC str j) (lev str j) (lev str (j + 1)) := fun a => by
  by_cases c : j + 1 < (str a.1.1).1.length
  · exact Or.inl ⟨by simp only [stepC, if_pos c, lev]; rw [min_eq_left (by omega)], by simp only [lev]; omega, by simp only [lev]; omega⟩
  · exact Or.inr ⟨if_neg c, by simp only [lev]; omega⟩
theorem asks_mid {j : ℕ} (l : ∀ a, (str a).1.length ≤ j + 1) : Asks (C := C) str (midC str sel) (lev str j) fun a => (str a).1.length := fun a => by
  have := len_pos (str a.1.1); have := l a.1.1
  exact Or.inl ⟨by simp only [midC, lev]; rw [min_eq_right (by omega)], by simp only [lev]; omega, by simp only [lev]; omega⟩
theorem lk_step {j : ℕ} {a a' : Ext W R C ℓ} {D : Rc (R × C)} (h : InvR str (lev str j) (stepC str j) t (a, D)) (e : lkH (stepC str j) ℓ a D = some a') :
    ∃ y, a' = (stepC str j).act a y ∧ if j + 1 < (str a.1.1).1.length then (unf ℓ D).2 ((str a.1.1).pre j) = some y else y = 0 := by
  rw [lk_cell (asks_step j) h] at e
  obtain ⟨y, k, rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨y, rfl, ?_⟩
  split_ifs with c
  · rwa [if_neg (by simp only [lev]; omega), lev, min_eq_left (by omega)] at k
  · rw [if_pos (by simp only [lev]; omega)] at k; exact (Option.some.inj k).symm
/-- An empty open cell is removed by the ideal query. -/
theorem X_kill {a : Ext W R C ℓ} {c : OTab R C × GTab R C ℓ} {j : ℕ} (l : j < lv a.1.1) (h : c.2 ((str a.1.1).pre j) = none) (i) :
    (XF str sel * KZ str lv : Matrix _ _ ℂ) i (a, c) = 0 := sum_eq_zero fun i' _ => by
  by_contra z
  obtain ⟨e, z2⟩ := bk_nz (right_ne_zero_of_mul z)
  have := TT_U (w := (str a.1.1).pre j) (if_pos ⟨j, l, rfl⟩) (bk_nz z2).2
  obtain ⟨_, k, -⟩ := Option.map_eq_some_iff.1 (pk_nz (left_ne_zero_of_mul z))
  beta_reduce at k
  rw [if_neg fun n => n j (by rw [e]; simpa [h] using this)] at k
  exact nomatch k
theorem X_mid {j : ℕ} (l : ∀ a, (str a).1.length ≤ j + 1) {φ : Ext W R C ℓ × Rc (R × C) → ℂ} (o : On (InvR str (lev str j) (midC str sel) t) φ) :
    XF str sel *ᵥ (Tj str (fun a => (str a).1.length) *ᵥ φ) = Tj str (fun a => (str a).1.length) *ᵥ (look (lkH (midC str sel) ℓ) *ᵥ φ) := by
  rw [Tj, ← mulVec_mulVec, XF, KZ, look_bk (T := fun _ => True) (lk := fun a c => if ∀ j, c.2 ((str a.1.1).pre j) ≠ none then
    some (addF (fun w => ((c.2 w).map (·.1)).getD 0) str sel a.1, a.2) else none) (fun _ _ => trivial) (fun a c i _ z => by
      have e : ∀ j, (i.2 ((str a.1.1).pre j)).map (·.1) = (c.2 ((str a.1.1).pre j)).map (·.1) := fun j =>
        TT_U (if_pos (by
          have := len_pos (str a.1.1)
          by_cases b : j < (str a.1.1).1.length
          exacts [⟨j, b, rfl⟩, ⟨_, by omega, pre_top _ (by omega)⟩])) (bk_nz z).2
      refine if_congr (forall_congr' fun j => not_congr ?_) (by simp only [addF, e]) rfl
      rw [← Option.map_eq_none_iff (f := (·.1)), e, Option.map_eq_none_iff]) fun a c a' _ h => by
      split_ifs at h; rw [← Option.some.inj h]; rfl, ← mulVec_mulVec]
  refine congrArg _ ?_
  rw [mulVec_mulVec, mulVec_mulVec, look, look, pk_mul, pk_mul]
  refine (mv_congr o fun ⟨a, D⟩ x h => ?_)
  simp only [pk, of_apply]
  congr 2
  have p := len_pos (str a.1.1)
  have := l a.1.1
  rw [lk_cell (asks_mid sel l) h, if_neg (by simp only [lev]; omega), lev, min_eq_right (by omega), pre_last, Option.bind_some]
  rcases k : node D (str a.1.1).1 with _ | y
  · rw [if_neg fun n => n ((str a.1.1).1.length - 1) (by rw [pre_last]; exact k)]; rfl
  · obtain ⟨b, e⟩ := mid_act sel (f := node D) rfl h.2 this k
    erw [if_pos b, Option.map_some, Option.map_some, e]; rfl
theorem X_step {j : ℕ} {φ : Ext W R C ℓ × Rc (R × C) → ℂ} (o : On (InvR str (lev str j) (stepC str j) t) φ) :
    XF str sel *ᵥ (Tj str (lev str (j + 1)) *ᵥ (look (lkH (stepC str j) ℓ) *ᵥ φ)) = XF str sel *ᵥ (Tj str (lev str (j + 1)) *ᵥ φ) := by
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Tj, ← Matrix.mul_assoc, look]
  refine mv_congr o fun ⟨a, D⟩ i h => ?_
  rw [mul_pk]
  rcases e : lkH (stepC str j) ℓ a D with _ | a'
  · rw [lk_cell (asks_step j) h, Option.map_eq_none_iff] at e
    split_ifs at e with c
    simp only [lev] at c
    rw [mul_pk]
    exact (X_kill sel (j := lev str j a.1.1) (by simp only [lev]; omega) e i).symm
  · obtain ⟨y, rfl, -⟩ := lk_step h e
    simp only [mul_pk, Option.map_some, Option.elim]; rfl
theorem cell_has {j : ℕ} {a : Ext W R C ℓ} {D : Rc (R × C)} (h : Zc str (lev str (j + 1)) a (unf ℓ D).2) (c : j + 1 < (str a.1.1).1.length) :
    (pt str a j, zg a.2 (j + 1)) ∈ D ∧ node D ((str a.1.1).pre j).1 = some (zg a.2 (j + 1)) := by
  have n := Zc.zg (f := node D) rfl h (j := j + 1) (by simp only [lev]; omega) c
  refine ⟨?_, n⟩
  rw [pl_succ _ (by omega), node, Zc.zg (f := node D) rfl h (j := j) (by simp only [lev]; omega) (by omega)] at n
  exact val_mem n
/-- Lemma 22(1). -/
theorem thin_step {j : ℕ} (z : zeta C t ≤ 1 / 2) {φ : Ext W R C ℓ × Rc (R × C) → ℂ} (o : On (InvR str (lev str (j + 1)) (stepC str j) t) φ) :
    nm ((stepC str j).sw Fresh *ᵥ φ - φ) ≤ 2 * (√(Fintype.card (R × C)))⁻¹ * nm φ := by
  have := bk_near (M := fun a => swp (parH ((stepC str j).ad a))) (N := fun _ => pk fun b => some b)
    (c := 2 * (√(Fintype.card (R × C)))⁻¹) (by positivity) (fun a => by
    by_cases c : j + 1 < (str a.1.1).1.length
    · have e : (stepC str j).ad a = _ := if_pos c
      rw [e]
      exact (thin (y := zg a.2 (j + 1)) z).mono (fun D h => ⟨(e ▸ h.1.2 :), (cell_has h.2 c).1⟩) le_rfl
    · rw [show (stepC str j).ad a = _ from if_neg c]
      exact Near.mono (.of_eq fun v _ => (swp_none v).trans (pk_one v).symm) (fun _ h => h) (by positivity)) φ o
  rwa [bk_pk, pk_one] at this
theorem T_step {j : ℕ} {φ : Ext W R C ℓ × Rc (R × C) → ℂ} (o : On (Inv str (lev str (j + 1)) t) φ) :
    Tj str (lev str (j + 1)) *ᵥ (look (lkH (stepC str j) ℓ) *ᵥ φ) = Tj str (lev str (j + 1)) *ᵥ φ ∧
    On (InvR str (lev str j) (stepC str j) t) (look (lkH (stepC str j) ℓ) *ᵥ φ) := by
  have l : ∀ (a : Ext W R C ℓ) D, Inv str (lev str (j + 1)) t (a, D) → ∃ y, lkH (stepC str j) ℓ a D = some ((stepC str j).act a y) ∧
      if j + 1 < (str a.1.1).1.length then (unf ℓ D).2 ((str a.1.1).pre j) = some y else y = 0 := fun a D h => by
    by_cases c : j + 1 < (str a.1.1).1.length
    · exact ⟨_, by rw [lkH, show (stepC str j).ad a = _ from if_pos c, valH, val_of (b := false) h.1.1.1 (cell_has h.2 c).1]; rfl, by
        rw [if_pos c]; exact (cell_has h.2 c).2⟩
    · exact ⟨0, by rw [lkH, show (stepC str j).ad a = _ from if_neg c]; rfl, by rw [if_neg c]⟩
  refine ⟨?_, look_keeps (fun a D a' h e => ?_) φ o⟩
  · rw [mulVec_mulVec, Tj, look]
    refine mv_congr o fun ⟨a, D⟩ i h => ?_
    obtain ⟨y, e, -⟩ := l a D h
    rw [mul_pk]; simp only [e, mul_pk, Option.map_some, Option.elim]; rfl
  · obtain ⟨y, e', c⟩ := l a D h
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact ⟨⟨h.1.1, (rest_card _ _).1.trans h.1.2⟩, h.2.pop c⟩
theorem sw_sw {A : Type} [Fintype A] (Q : Call A (R × C)) (u : A × Rc (R × C) → ℂ) : Q.sw Fresh *ᵥ (Q.sw Fresh *ᵥ u) = u := by
  funext ⟨a, i⟩; simp only [Call.sw, bk_mv]; exact congrFun (swp_swp (parX_wf _ _) _) i
theorem Inv.r {x : Ext W R C ℓ × Rc (R × C)} (h : Inv str lv t x) : InvR str lv Q t x := ⟨⟨h.1.1, (rest_card _ _).1.trans h.1.2⟩, h.2⟩
theorem InvR.i {x : Ext W R C ℓ × Rc (R × C)} (h : InvR str lv Q t x) : Inv str lv (t + 1) x :=
  ⟨⟨h.1.1, (rest_card _ _).2.trans (Nat.succ_le_succ h.1.2)⟩, h.2⟩
theorem e₂_ge (i : ℕ) : 3 * √(zeta C i) ≤ e₂ C i := le_add_of_nonneg_left (by positivity)
theorem pm_mv {A : Type} [Fintype A] (σ τ : A → A) (v : A → ℂ) : pm σ *ᵥ (pm τ *ᵥ v) = pm (fun a => σ (τ a)) *ᵥ v := by
  rw [mulVec_mulVec, pm_pk, pm_pk, pm_pk, pk_mul]; rfl
theorem Call.fn_inj {A X : Type} (Q : Call A X) (π : Equiv.Perm X) : Function.Injective (Q.fn π) := fun a a' e => by
  have k : ∀ a, Q.ad (Q.fn π a) = Q.ad a := fun a => by unfold Call.fn; cases h : Q.ad a <;> simp [h, Q.fix]
  have d : Q.ad a = Q.ad a' := by rw [← k, e, k]
  unfold Call.fn at e
  rw [← d] at e
  cases h : Q.ad a <;> rw [h] at e
  exacts [e, Q.inj _ _ _ d e]
theorem proc_inj (π : Equiv.Perm (R × C)) : ∀ d j, Function.Injective (proc str sel π d j)
  | 0, _ => Call.fn_inj _ π
  | d + 1, j => fun _ _ e => Call.fn_inj _ π (proc_inj π d (j + 1) (Call.fn_inj _ π e))
theorem proc_step {s : ℕ} {α β : ℝ} (z : ∀ i < s, zeta C i ≤ 1 / 2) (h : 2 * s + 1 < Fintype.card (R × C)) : ∀ (d j t : ℕ) (ε : ℝ)
    (f : Equiv.Perm (R × C) → Ext W R C ℓ → ℂ) (ψ : Ext W R C ℓ × Rc (R × C) → ℂ), (∀ a, (str a).1.length ≤ j + d + 1) → t + (2 * d + 1) ≤ s →
    Rel t ε f ψ → Av α f → On (Inv str (lev str j) t) ψ → nm ψ ≤ β → ∃ χ,
      Rel (t + (2 * d + 1)) (ε + ∑ i ∈ Ico t (t + (2 * d + 1)), e₃ R C α β i) (fun π => pm (proc str sel π d j) *ᵥ f π) χ ∧
      On (Inv str (lev str j) (t + (2 * d + 1))) χ ∧ nm χ ≤ β ∧
      nm (XF str sel *ᵥ (Tj str (lev str j) *ᵥ ψ) - Tj str (lev str j) *ᵥ χ) ≤ (∑ i ∈ Ico t (t + (2 * d + 1)), e₂ C i) * β := by
  have cX := fun v => XF_con (C := C) str sel v fun _ _ => trivial
  have p0 : 0 ≤ 2 * (√(Fintype.card (R × C)))⁻¹ := by positivity
  have dn : ∀ {Q : Call (Ext W R C ℓ) (R × C)} {lv lv' t}, Asks str Q lv lv' → t < s → ∀ φ, On (InvR str lv Q t) φ → nm φ ≤ β →
      nm (Tj str lv' *ᵥ (Q.sw Fresh *ᵥ φ) - Tj str lv *ᵥ φ) ≤ 1.5 * √(zeta C t) * β := fun as l φ o n => by
    rw [mulVec_mulVec]; exact (down as (z _ l) φ o).trans (mul_le_mul_of_nonneg_left n (by positivity))
  intro d
  induction d with
  | zero =>
    intro j t ε f ψ l b r n o p
    have as := asks_mid (C := C) sel l
    have o1 := inv_sw as ψ (o.mono fun _ c => c.r)
    have o2 : On (InvR str (lev str j) (midC str sel) t) _ := look_keeps (lk := lkH (midC str sel) ℓ) (fun a D a' c e => by
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact c) _ o1
    have o3 := inv_sw as _ o2
    have n3 := (HX_con (ℓ := ℓ) (midC str sel) ψ fun _ _ => trivial).trans p
    simp only [Nat.mul_zero, Nat.zero_add, Nat.Ico_succ_singleton, sum_singleton]
    have r1 := rel_H (ℓ := ℓ) r n (by omega) (z t b) (midC str sel) fun a e => by simp [midC] at e
    refine ⟨HX (midC str sel) ℓ *ᵥ ψ, r1.mono le_rfl (by unfold e₃; linarith [mul_nonneg p0 ((nm0 _).trans p)]), ?_, n3, ?_⟩
    · simp only [HX, ← mulVec_mulVec]; exact o3.mono fun _ c => c.i
    simp only [HX, ← mulVec_mulVec] at n3 ⊢
    have a1 := (cX _).trans (dn as b ψ (o.mono fun _ c => c.r) p)
    have a2 := dn as b _ o3 n3
    rw [mulVec_sub, X_mid sel l o1, nm_rev] at a1
    rw [sw_sw] at a2
    linarith [nm_tri _ _ _ |>.trans (add_le_add a1 a2), mul_le_mul_of_nonneg_right (e₂_ge (C := C) t) ((nm0 _).trans p)]
  | succ d ih =>
    intro j t ε f ψ l b r n o p
    have as := asks_step (C := C) (str := str) j
    have z0 : ∀ a, (stepC (C := C) str j).ad a = none → (stepC str j).act a 0 = a := fun a _ => by simp [stepC]
    have un : ∀ {f : Equiv.Perm (R × C) → Ext W R C ℓ → ℂ}, Av α f → Av α fun π => (stepC str j).real π *ᵥ f π := fun n =>
      n.con fun π => (uni_gram (Call.real_uni _ π)).con _ fun _ _ => trivial
    have o1 := inv_sw as ψ (o.mono fun _ c => c.r)
    have n1 := (((lkH_con (ℓ := ℓ) (stepC str j)).mul' (sw_con (stepC str j))) ψ fun _ _ => trivial).trans p
    rw [← mulVec_mulVec] at n1
    have o2 : On (InvR str (lev str (j + 1)) (stepC str j) t) _ :=
      look_keeps (lk := lkH (stepC str j) ℓ) (fun a D a' c e => by
        obtain ⟨y, rfl, k⟩ := lk_step c e; exact ⟨by rw [(stepC str j).fix]; exact c.1, c.2.push k⟩) _ o1
    have o3 : On (Inv str (lev str (j + 1)) (t + 1)) _ := o2.mono fun _ c => InvR.i c
    have r1 := rel_H (ℓ := ℓ) r n (by omega) (z t (by omega)) _ z0
    simp only [HX, ← mulVec_mulVec] at r1
    have th := thin_step (z t (by omega)) o2
    obtain ⟨χ, r2, o4, n4, c4⟩ := ih (j + 1) (t + 1) _ _ _ (fun a => by have := l a; omega) (by omega)
      (r1.near (th.trans (mul_le_mul_of_nonneg_left n1 p0))) (un n) o3 n1
    obtain ⟨x1, x2⟩ := T_step o4
    have n5 := (lkH_con (ℓ := ℓ) (stepC str j) χ fun _ _ => trivial).trans n4
    have n6 := (sw_con (stepC str j) _ fun _ _ => trivial).trans n5
    have o6 := inv_sw as _ x2
    have n7 : Av α fun π => pm (proc str sel π d (j + 1)) *ᵥ ((stepC str j).real π *ᵥ f π) := (un n).con fun π => by
      rw [pm_pk]
      exact (pk_gram (S := fun _ => True) fun a a' _ _ e => proc_inj sel π d (j + 1) e).con _ fun _ _ => trivial
    have r3 := rel_H (ℓ := ℓ) r2 n7 (by omega) (z _ (by omega)) _ z0
    have t4 := (((sw_con (stepC str j)).mul' (lkH_con (ℓ := ℓ) (stepC str j))) _ fun _ _ => trivial).trans
      ((thin_step (z _ (by omega)) (o4.mono fun _ c => c.r)).trans (mul_le_mul_of_nonneg_left n4 p0))
    simp only [HX, ← mulVec_mulVec, mulVec_sub] at r3 t4
    have r4 := r3.near t4
    have e : t + (2 * (d + 1) + 1) = t + 1 + (2 * d + 1) + 1 := by omega
    rw [e, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (f := e₂ C) (by omega)]
    refine ⟨_, ?_, o6.mono fun _ c => c.i, n6, ?_⟩
    · convert r4 using 1
      · unfold e₃; ring
      · funext π; simp only [Call.real, pm_mv]; rfl
    have a1 := (cX _).trans (dn as (by omega) ψ (o.mono fun _ c => c.r) p)
    have a2 := dn as (by omega) _ o6 n6
    rw [mulVec_sub, ← X_step sel o1, nm_rev] at a1
    rw [sw_sw, x1] at a2
    have b0 := (nm0 _).trans p
    have := mul_le_mul_of_nonneg_right (e₂_ge (C := C) t) b0
    have := mul_le_mul_of_nonneg_right (e₂_ge (C := C) (t + 1 + (2 * d + 1))) b0
    linarith [(nm_tri _ _ _).trans (add_le_add a1 ((nm_tri _ _ _).trans (add_le_add c4 a2))), mul_nonneg (Real.sqrt_nonneg (zeta C t)) b0,
      mul_nonneg (Real.sqrt_nonneg (zeta C (t + 1 + (2 * d + 1)))) b0]
variable (str)
theorem cons_step {k t s : ℕ} {ε α β : ℝ} (k1 : 1 ≤ k) (short : ∀ a, (str a).1.length ≤ k) (l : t + (2 * k - 1) ≤ s) (z : ∀ i < s, zeta C i ≤ 1 / 2)
    (h : 2 * s + 1 < Fintype.card (R × C)) {f : Equiv.Perm (R × C) → Ext W R C ℓ → ℂ} {ψ : Ext W R C ℓ × Rc (R × C) → ℂ}
    (r : Rel t ε f ψ) (n : Av α f) (f0 : ∀ π, On (·.2 = 0) (f π)) (o : On (fun x => x.1.2 = 0 ∧ CF ℓ x.2 ∧ x.2.card ≤ t) ψ)
    (p : nm ψ ≤ β) : ∃ χ, Rel (t + (2 * k - 1)) (ε + ∑ i ∈ Ico t (t + (2 * k - 1)), e₃ R C α β i)
      (fun π => pm (fun a => (addF (sponge π) str sel a.1, a.2)) *ᵥ f π) χ ∧
      On (fun x => x.1.2 = 0 ∧ CF ℓ x.2 ∧ x.2.card ≤ t + (2 * k - 1)) χ ∧ nm χ ≤ β ∧
      nm (XF str sel *ᵥ (TA *ᵥ ψ) - TA *ᵥ χ) ≤ (∑ i ∈ Ico t (t + (2 * k - 1)), e₂ C i) * β := by
  have e : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have i0 : ∀ t (x : Ext W R C ℓ × Rc (R × C)), Inv str (lev str 0) t x ↔ x.1.2 = 0 ∧ CF ℓ x.2 ∧ x.2.card ≤ t := fun t x =>
    ⟨fun c => ⟨funext fun i => (c.2 i).2 (by simp [lev]), c.1⟩, fun c => ⟨c.2, fun i => ⟨by simp [lev], fun _ => congrFun c.1 i⟩⟩⟩
  have tj : ∀ t (φ : Ext W R C ℓ × Rc (R × C) → ℂ), On (Inv str (lev str 0) t) φ → Tj str (lev str 0) *ᵥ φ = TA *ᵥ φ := fun t φ o => mv_congr o fun ⟨⟨a, z⟩, D⟩ i c => by
    obtain rfl : z = 0 := ((i0 _ _).1 c).1
    rw [Tj, mul_pk, TA, KZ, T]
    simp only [Option.elim, bk, of_apply, mul_pk, show ∀ w : Str R ℓ, ovP (lev str 0 a.1) w = fun _ => none from fun w => funext fun u =>
      if_neg (by simp [lev])]
  rw [e] at l ⊢
  obtain ⟨χ, a, b, c, d⟩ := proc_step sel z h (k - 1) 0 t ε f ψ (fun a => by have := short a; omega) l r n (o.mono fun x => (i0 _ x).2) p
  rw [tj _ _ b, tj _ _ (o.mono fun x => (i0 _ x).2)] at d
  refine ⟨χ, ?_, b.mono fun x => (i0 _ x).1, c, d⟩
  convert a using 2 with π
  refine mv_congr (f0 π) fun x _ c => ?_
  rw [pm, pm, of_apply, of_apply, proc_eq sel π _ 0 x (by have := short x.1.1; omega) fun i => ⟨by simp [lev], fun _ => congrFun c i⟩]

end SpongeIndiff
