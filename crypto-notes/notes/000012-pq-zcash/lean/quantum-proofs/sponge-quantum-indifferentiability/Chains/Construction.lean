import Chains.Primitive
import Indifferentiability.Construction
/-! One construction query, as primitive queries with work registers. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {M X R C : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {c : Chain M X C}
variable {W : Type} [Fintype W] {J j : ℕ}
/-- A bound on the lengths of the strings, and the work registers. -/
def Chain.cap (c : Chain M X C) : ℕ := c.S.sup List.length
abbrev Ext (c : Chain M X C) (W R : Type) (J : ℕ) := Regs W R C J × (Fin c.cap → R × C)
theorem len_le (w : c.Str) : w.1.length ≤ c.cap := le_sup (f := List.length) w.2
theorem len_pos (w : c.Str) : 0 < w.1.length := List.length_pos_iff.2 fun e => c.ne (e ▸ w.2)
theorem drop_mem : ∀ (n : ℕ) (w : List M), w ∈ c.S → n < w.length → w.drop n ∈ c.S
  | 0, _, h, _ => h
  | n + 1, m :: v, h, l => drop_mem n v (c.closed m v h fun e => by simp [e] at l) (by simpa using l)
/-- The prefix of i blocks, and of i + 1 blocks as a string. -/
def pl (w : c.Str) (i : ℕ) : List M := w.1.drop (w.1.length - i)
def pre (w : c.Str) (i : ℕ) : c.Str := ⟨pl w (i + 1), drop_mem _ _ w.2 (by have := len_pos w; omega)⟩
theorem pre_tail (w : c.Str) {i : ℕ} (h : i < w.1.length) : (pre w i).1.tail = pl w i := by
  show (pl w (i + 1)).tail = _
  rw [pl, List.tail_drop, pl]; congr 1; omega
theorem pl_len (w : c.Str) {i : ℕ} (h : i ≤ w.1.length) : (pl w i).length = i := by rw [pl, List.length_drop]; omega
theorem pl_zero (w : c.Str) : pl w 0 = [] := by simp [pl]
theorem pl_top (w : c.Str) : pl w (w.1.length - 1) = w.1.tail := by
  have := len_pos w; rw [pl, show w.1.length - (w.1.length - 1) = 1 by omega, List.drop_one]
theorem u_eq (h : X → R × C) (w : c.Str) : c.u h w.1 = h (c.x w.1 (c.u h w.1.tail).2) := by
  obtain ⟨_ | ⟨m, v⟩, a⟩ := w
  exacts [absurd a c.ne, rfl]
variable (on : W → Bool) (str : W → Fin (j + 1) → c.Inp)
/-- Add f k to z_k for k < m. -/
def addM (m : ℕ) (f : Fin (j + 1) → R × C) (a : Regs W R C J) : Regs W R C J :=
  (a.1, a.2.1, fun i => a.2.2 i + if h : on a.1 ∧ i < j + 1 then (if i < m then f ⟨i, h.2⟩ else 0) else 0)
theorem addM_top (f : c.Inp → R × C) (a : Regs W R C J) : addM on (j + 1) (fun k => f (str a.1 k)) a = addF f on str a := by
  simp only [addM, addF]; congr 2; funext i; congr 1; exact dite_congr rfl (fun h => if_pos h.2) fun _ => rfl
theorem addM_zero (f : Fin (j + 1) → R × C) (a : Regs W R C J) : addM on 0 f a = a := by simp [addM]
/-- The first m additions of the construction query, when F is held in the cells. -/
def XP (m : ℕ) : Matrix (Ext c W R J × Ideal c R) (Ext c W R J × Ideal c R) ℂ := look fun a i =>
  if on a.1.1 → (∀ k, k + 1 < (str a.1.1 0).1.1.length → i.2 (pre (str a.1.1 0).1 k) ≠ none) ∧ ∀ k : Fin (j + 1), k < m → i.2 (str a.1.1 k).1 ≠ none then
    some (addM on m (fun k => (i.2 (str a.1.1 k).1).join.getD 0) a.1, a.2) else none
def XF : Matrix (Ext c W R J × Ideal c R) (Ext c W R J × Ideal c R) ℂ := XP on str (j + 1)
/-- Add y to z_k. -/
def addAt (k : ℕ) (y : R × C) (a : Regs W R C J) : Regs W R C J := (a.1, a.2.1, fun i => a.2.2 i + if i = k then y else 0)
def XI (k : Fin (j + 1)) : Matrix (Ext c W R J × Ideal c R) (Ext c W R J × Ideal c R) ℂ := look fun a i =>
  if on a.1.1 then (i.2 (str a.1.1 k).1).map fun y => (addAt k (y.getD 0) a.1, a.2) else some a
def e₁ (C : Type) [Fintype C] (i : ℕ) : ℝ := 3 * √(zeta C i) + 2 * (√(Fintype.card C))⁻¹
theorem reg_inj {a a' : Regs W R C J} {g : W → Fin J → R × C} (h : (a.1, a.2.1, fun i => a.2.2 i + g a.1 i) = (a'.1, a'.2.1, fun i => a'.2.2 i + g a'.1 i)) :
    a = a' := by
  obtain ⟨a, z, y⟩ := a
  obtain ⟨a', z', y'⟩ := a'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  exact congrArg _ (congrArg _ (funext fun i => add_right_cancel (congrFun h i)))
theorem XF_con : Con (fun _ => True) (XF on str : Matrix (Ext c W R J × Ideal c R) _ ℂ) := look_con fun a a₁ a' i h k => by
  have := (Option.some.inj ((if_pos (by_contra fun n => by rw [if_neg n] at h; cases h)).symm.trans h)).trans
    (Option.some.inj ((if_pos (by_contra fun n => by rw [if_neg n] at k; cases k)).symm.trans k)).symm
  exact Prod.ext (reg_inj (g := fun w r => if h : on w ∧ r < j + 1 then (if r < j + 1 then (i.2 (str w ⟨r, h.2⟩).1).join.getD 0 else 0) else 0)
    (Prod.mk.inj this).1) (Prod.mk.inj this).2
theorem XI_con (k : Fin (j + 1)) : Con (fun _ => True) (XI on str k : Matrix (Ext c W R J × Ideal c R) _ ℂ) := look_con fun a a₁ a' i h h₁ => by
  have e : ∀ {a : Ext c W R J}, (if on a.1.1 then (i.2 (str a.1.1 k).1).map fun y => (addAt k (y.getD 0) a.1, a.2) else some a) = some a' →
      a' = ((a.1.1, a.1.2.1, fun r => a.1.2.2 r + if on a.1.1 ∧ r = k.1 then (i.2 (str a.1.1 k).1).join.getD 0 else 0), a.2) := fun {a} h => by
    split_ifs at h with o
    · obtain ⟨y, b, rfl⟩ := Option.map_eq_some_iff.1 h; simp [addAt, o, b]
    · simp [← Option.some.inj h, o]
  have := (e h).symm.trans (e h₁)
  exact Prod.ext (reg_inj (g := fun w r => if on w ∧ r = k.1 then (i.2 (str w k).1).join.getD 0 else 0) (Prod.mk.inj this).1) (Prod.mk.inj this).2
theorem addAt_addM (k : Fin (j + 1)) (f : Fin (j + 1) → R × C) {a : Regs W R C J} (o : on a.1) : addAt k (f k) (addM on k f a) = addM on (k + 1) f a := by
  simp only [addAt, addM]; congr 2; funext i
  have := k.2
  by_cases e : i.1 = k.1
  · simp [e, o, this]
  · rw [if_neg e, add_zero]; congr 1; exact dite_congr rfl (fun _ => if_congr (by omega) rfl rfl) fun _ => rfl
theorem XP_succ (k : Fin (j + 1)) : (XP on str (k + 1) : Matrix (Ext c W R J × Ideal c R) _ ℂ) = XI on str k * XP on str k := by
  rw [XP, XI, XP, look, look, look, pk_mul]
  congr 1; funext ⟨a, i⟩
  by_cases o : on a.1.1
  swap; · simp [o, addM]
  have s : (∀ r : Fin (j + 1), r.1 < k + 1 → i.2 (str a.1.1 r).1 ≠ none) ↔ (∀ r : Fin (j + 1), r.1 < k → i.2 (str a.1.1 r).1 ≠ none) ∧ i.2 (str a.1.1 k).1 ≠ none :=
    ⟨fun h => ⟨fun r l => h r (by omega), h k (by omega)⟩, fun h r l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (h.1 r) fun e => Fin.ext e ▸ h.2⟩
  simp only [o, true_imp_iff, s, ← and_assoc]
  by_cases b : (∀ r, r + 1 < (str a.1.1 0).1.1.length → i.2 (pre (str a.1.1 0).1 r) ≠ none) ∧ ∀ r : Fin (j + 1), r.1 < k → i.2 (str a.1.1 r).1 ≠ none
  swap; · rw [if_neg b, if_neg fun n => b n.1]; rfl
  rw [if_pos b, Option.map_some, Option.bind_some]
  show _ = Option.map _ (if on a.1.1 then Option.map _ (i.2 (str a.1.1 k).1) else _)
  rw [if_pos o]
  rcases e : i.2 (str a.1.1 k).1 with _ | y
  · rw [if_neg fun n => n.2 rfl]; rfl
  · rw [if_pos ⟨b, by simp⟩, ← addAt_addM on k _ o, e]; rfl
def zg (z : Fin c.cap → R × C) : ℕ → R × C
  | 0 => 0
  | i + 1 => if h : i < c.cap then z ⟨i, h⟩ else 0
theorem zg_congr {z z' : Fin c.cap → R × C} {i : ℕ} (h : ∀ r : Fin c.cap, r < i → z r = z' r) : zg z i = zg z' i := by
  cases i
  · rfl
  · simp only [zg]; split_ifs; exacts [h _ (Nat.lt_succ_self _), rfl]
def Act (i : ℕ) (a : W) : Prop := on a ∧ i + 1 < (str a 0).1.1.length
def stepC (i : ℕ) : Call (Ext c W R J) X (R × C) where
  ad a := if Act on str i a.1.1 then some (c.x (pre (str a.1.1 0).1 i).1 (zg a.2 i).2) else none
  act a y := (a.1, fun r => if r = i then a.2 r + y else a.2 r)
  inj a a' y _ h := Prod.ext (Prod.mk.inj h).1 (funext fun r => by
    have := congrFun (Prod.mk.inj h).2 r
    split_ifs at this; exacts [add_right_cancel this, this])
  fix a y := by simp only; rw [zg_congr fun r h => if_neg h.ne]
def midC (k : Fin (j + 1)) : Call (Ext c W R J) X (R × C) where
  ad a := if on a.1.1 then some (c.x (str a.1.1 k).1.1 (zg a.2 ((str a.1.1 0).1.1.length - 1)).2) else none
  act a y := (addAt k y a.1, a.2)
  inj a a' y _ h := Prod.ext (reg_inj (g := fun _ r => if r = k.1 then y else 0) (Prod.mk.inj h).1) (Prod.mk.inj h).2
  fix _ _ := rfl
def mids (h : X → R × C) : (m : ℕ) → m ≤ j + 1 → Ext c W R J → Ext c W R J
  | 0, _, a => a
  | m + 1, l, a => (midC on str ⟨m, l⟩).fn h (mids h m (Nat.le_of_succ_le l) a)
def proc (h : X → R × C) : ℕ → ℕ → Ext c W R J → Ext c W R J
  | 0, _, a => mids on str h (j + 1) le_rfl a
  | d + 1, i, a => (stepC on str i).fn h (proc h d (i + 1) ((stepC on str i).fn h a))
def Zc (lv : W → ℕ) (a : Ext c W R J) (g : GTab c R) : Prop :=
  ∀ r : Fin c.cap, (r < lv a.1.1 → g (pre (str a.1.1 0).1 r) = some (a.2 r)) ∧ (lv a.1.1 ≤ r → a.2 r = 0)
def lev (i : ℕ) (a : W) : ℕ := if on a then min i ((str a 0).1.1.length - 1) else 0
variable {on str}
theorem lev_act {i : ℕ} {a : W} (h : Act on str i a) : lev on str i a = i ∧ lev on str (i + 1) a = i + 1 := by
  have := h.2; simp only [lev, if_pos h.1]; omega
theorem lev_off {i : ℕ} {a : W} (h : ¬ Act on str i a) : lev on str (i + 1) a = lev on str i a ∧ lev on str i a ≤ i := by
  simp only [lev, Act, not_and] at h ⊢; split_ifs with o
  · have := h o; omega
  · omega
theorem lev_lt (i : ℕ) (a : W) : lev on str i a < (str a 0).1.1.length := by
  have := len_pos (str a 0).1; simp only [lev]; split_ifs <;> omega
theorem Zc.zg {lv : W → ℕ} {a : Ext c W R J} {f : List M → Option (R × C)} (f0 : f [] = some 0) (h : Zc str lv a fun w => f w.1) {i : ℕ}
    (l : i ≤ lv a.1.1) (n : i < (str a.1.1 0).1.1.length) : f (pl (str a.1.1 0).1 i) = some (zg a.2 i) := by
  cases i
  · rw [pl_zero]; exact f0
  · have := len_le (str a.1.1 0).1
    rw [ChainIndiff.zg, dif_pos (by omega)]; exact (h ⟨_, by omega⟩).1 l
theorem Zc.push {i : ℕ} {a : Ext c W R J} {g : GTab c R} (h : Zc str (lev on str i) a g) {y : R × C}
    (k : if Act on str i a.1.1 then g (pre (str a.1.1 0).1 i) = some y else y = 0) : Zc str (lev on str (i + 1)) ((stepC on str i).act a y) g := fun r => by
  have t := h r
  simp only [stepC] at t ⊢
  by_cases b : Act on str i a.1.1 <;> by_cases d : r.1 = i <;> simp only [b, if_true, if_false] at k <;> first | rw [if_pos d] | rw [if_neg d]
  · have := lev_act b; exact ⟨fun _ => by rw [t.2 (by omega), zero_add, d, k], fun _ => by omega⟩
  · have := lev_act b; exact ⟨fun _ => t.1 (by omega), fun _ => t.2 (by omega)⟩
  · have := lev_off b; exact ⟨fun _ => by omega, fun _ => by rw [t.2 (by omega), k, add_zero]⟩
  · have := lev_off b; exact ⟨fun _ => t.1 (by omega), fun _ => t.2 (by omega)⟩
theorem Zc.pop {i : ℕ} {a : Ext c W R J} {g : GTab c R} (h : Zc str (lev on str (i + 1)) a g) {y : R × C}
    (k : if Act on str i a.1.1 then g (pre (str a.1.1 0).1 i) = some y else y = 0) : Zc str (lev on str i) ((stepC on str i).act a y) g := fun r => by
  have t := h r
  simp only [stepC] at t ⊢
  by_cases b : Act on str i a.1.1 <;> by_cases d : r.1 = i <;> simp only [b, if_true, if_false] at k <;> first | rw [if_pos d] | rw [if_neg d]
  · have := lev_act b
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    rw [Option.some.inj ((t.1 (by omega)).symm.trans (d ▸ k))]
    exact Prod.ext (ZModModule.add_self _) (ZModModule.add_self _)
  · have := lev_act b; exact ⟨fun _ => t.1 (by omega), fun _ => t.2 (by omega)⟩
  · have := lev_off b; exact ⟨fun _ => by omega, fun _ => by rw [t.2 (by omega), k, add_zero]⟩
  · have := lev_off b; exact ⟨fun _ => t.1 (by omega), fun _ => t.2 (by omega)⟩
theorem Zc.uniq {lv : W → ℕ} {a a' : Ext c W R J} {g : GTab c R} (h : Zc str lv a g) (k : Zc str lv a' g) (e : a.1 = a'.1) : a = a' :=
  Prod.ext e (funext fun i => by
    have k := k i
    rw [← e] at k
    exact (lt_or_ge i.1 (lv a.1.1)).elim (fun l => Option.some.inj (((h i).1 l).symm.trans (k.1 l))) fun l => ((h i).2 l).trans (k.2 l).symm)
theorem step_fn (h : X → R × C) {i i' : ℕ} {a : Ext c W R J} (z : Zc str (lev on str i') a fun w => some (c.u h w.1)) (l : i ≤ i') :
    ∃ y, (stepC on str i).fn h a = (stepC on str i).act a y ∧
      if Act on str i a.1.1 then some (c.u h (pre (str a.1.1 0).1 i).1) = some y else y = 0 := by
  by_cases b : Act on str i a.1.1
  · have := b.2
    refine ⟨_, by simp only [Call.fn, stepC, if_pos b]; rfl, ?_⟩
    rw [if_pos b, u_eq, pre_tail _ (by omega),
      Option.some.inj (z.zg (f := fun w => some (c.u h w)) rfl (i := i) (by simp only [lev, if_pos b.1]; omega) (by omega))]
  · exact ⟨0, by simp [Call.fn, stepC, b], by rw [if_neg b]⟩
variable (same : ∀ a i, (str a i).1.1.tail = (str a 0).1.1.tail)
include same
theorem mids_eq (h : X → R × C) {i : ℕ} {a : Ext c W R J} (l : (str a.1.1 0).1.1.length ≤ i + 1) (z : Zc str (lev on str i) a fun w => some (c.u h w.1)) :
    ∀ m lm, mids on str h m lm a = (addM on m (fun k => c.hash h (str a.1.1 k)) a.1, a.2)
  | 0, _ => by rw [addM_zero]; rfl
  | m + 1, lm => by
    rw [mids, mids_eq h l z m]
    by_cases o : on a.1.1
    · have p := len_pos (str a.1.1 0).1
      have := z.zg (f := fun w => some (c.u h w)) rfl (i := (str a.1.1 0).1.1.length - 1) (by simp only [lev, if_pos o]; omega) (by omega)
      rw [pl_top, ← same _ ⟨m, lm⟩] at this
      rw [← addAt_addM on ⟨m, lm⟩ _ o, Chain.hash, u_eq, Option.some.inj this]
      simp only [Call.fn, midC, addM, if_pos o]; rfl
    · simp [Call.fn, midC, addM, o]
theorem proc_eq (h : X → R × C) : ∀ d i (a : Ext c W R J), (str a.1.1 0).1.1.length ≤ i + d + 1 →
    (Zc str (lev on str i) a fun w => some (c.u h w.1)) → proc on str h d i a = (addF (c.hash h) on str a.1, a.2)
  | 0, i, a, l, z => by rw [proc, mids_eq same h l z, addM_top]
  | d + 1, i, a, l, z => by
    obtain ⟨y, e, k⟩ := step_fn h z le_rfl
    have z' := z.push k
    rw [proc, e, proc_eq h d (i + 1) _ (by simp only [stepC]; omega) z']
    have z'' : Zc str (lev on str (i + 1)) (addF (c.hash h) on str a.1, ((stepC on str i).act a y).2) fun w => some (c.u h w.1) := z'
    obtain ⟨y', e', k'⟩ := step_fn h z'' i.le_succ
    exact e'.trans ((z''.pop k').uniq (a' := (addF (c.hash h) on str a.1, a.2)) z rfl)
omit same
def ovP (i : ℕ) (w u : c.Str) : Option Bool := if ∃ r < i, u = pre w r then some false else none
theorem ovP_succ (i : ℕ) (w : c.Str) : ovP (i + 1) w = Function.update (ovP i w) (pre w i) (some false) := funext fun u => by
  by_cases e : u = pre w i
  · rw [e, Function.update_self, ovP, if_pos ⟨i, i.lt_succ_self, rfl⟩]
  · rw [Function.update_of_ne e]
    exact if_congr ⟨fun ⟨r, a, b⟩ => ⟨r, by_contra fun n => e (by rw [b]; congr 1; omega), b⟩, fun ⟨r, a, b⟩ => ⟨r, by omega, b⟩⟩ rfl rfl
theorem tg_ne {w u : c.Str} {r i : ℕ} (a : r < i) (h : i < w.1.length) (e : u.1.tail = pl w i) : u ≠ pre w r := fun k => by
  have := congrArg List.length e
  rw [k, pre_tail _ (by omega), pl_len _ (by omega), pl_len _ (by omega)] at this; omega
theorem tg_up {w u : c.Str} {i : ℕ} (e : pl w i = u.1) : ∃ r, i = r + 1 ∧ u = pre w r := by
  cases i
  · exact absurd (by rw [← pl_zero w, e]; exact u.2) c.ne
  · exact ⟨_, rfl, Subtype.ext e.symm⟩
def rz {B : Type} (x : Ext c W R J × B) : Option (Ext c W R J × B) := some ((x.1.1, 0), x.2)
def KZ (ov : W → c.Str → Option Bool) : Matrix (Ext c W R J × Ideal c R) (Ext c W R J × DB X R C × GTab c R) ℂ := bk fun a => TG (ov a.1.1)
def Tj (ov : W → c.Str → Option Bool) : Matrix (Ext c W R J × Ideal c R) (Ext c W R J × DB X R C) ℂ :=
  KZ ov * pk fun x => some ((x.1.1, 0), unf c x.2)
variable (str)
def ovL (lv : W → ℕ) (a : W) : c.Str → Option Bool := ovP (lv a) (str a 0).1
def ovN (lv : W → ℕ) (tg : W → Option c.Str) (a : W) : c.Str → Option Bool :=
  (tg a).elim (ovL str lv a) fun w => Function.update (ovL str lv a) w (some false)
def InvR (lv : W → ℕ) (Q : Call (Ext c W R J) X (R × C)) (t : ℕ) (x : Ext c W R J × DB X R C) : Prop :=
  (CF c x.2 ∧ size (rest (Q.ad x.1) x.2) ≤ t) ∧ Zc str lv x.1 (unf c x.2).2
def Inv (lv : W → ℕ) (t : ℕ) (x : Ext c W R J × DB X R C) : Prop := (CF c x.2 ∧ size x.2 ≤ t) ∧ Zc str lv x.1 (unf c x.2).2
/-- Q asks, or not, at the point of the string tg, whose parent is the prefix of lv blocks. -/
def Asks (Q : Call (Ext c W R J) X (R × C)) (lv : W → ℕ) (tg : W → Option c.Str) : Prop := ∀ a,
  (∃ w, tg a.1.1 = some w ∧ Q.ad a = some (c.x w.1 (zg a.2 (lv a.1.1)).2) ∧ w.1.tail = pl (str a.1.1 0).1 (lv a.1.1) ∧
    lv a.1.1 < (str a.1.1 0).1.1.length) ∨ (tg a.1.1 = none ∧ Q.ad a = none)
variable {str}
theorem rz_bk {B B' : Type} [Fintype B] [Fintype B'] (N : W → Matrix B' B ℂ) :
    pk rz * bk (fun a : Ext c W R J => N a.1.1) = bk (fun a => N a.1.1) * pk rz := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  rw [mul_pk, Matrix.mul_apply, sum_eq_single (a, b') (fun x _ n => by
    by_cases h : x.1 = a
    · exact mul_eq_zero_of_left (by_contra fun z => n (Prod.ext h (Prod.mk.inj (Option.some.inj (pk_nz z))).2)) _
    · rw [bk, of_apply, if_neg h, mul_zero]) (by simp)]
  by_cases h : a' = (a.1, 0) <;> simp [bk, pk, rz, h, eq_comm (a := (a.1, _))]
variable {Q : Call (Ext c W R J) X (R × C)} {lv : W → ℕ} {tg : W → Option c.Str} {t : ℕ} (as : Asks str Q lv tg)
theorem InvR.node {x : Ext c W R J × DB X R C} (h : InvR str lv Q t x) (l : lv x.1.1.1 < (str x.1.1.1 0).1.1.length) :
    node c x.2 (pl (str x.1.1.1 0).1 (lv x.1.1.1)) = some (zg x.1.2 (lv x.1.1.1)) := Zc.zg (f := ChainIndiff.node c x.2) rfl h.2 le_rfl l
include as
theorem inv_cl (a : Ext c W R J) : Cl (parH c (Q.ad a)) fun D => InvR str lv Q t (a, D) := fun D E h => by
  simp only [InvR]
  rw [← show _ ∧ _ ↔ _ ∧ _ from cl_rest _ D E h]
  refine and_congr_right fun b => ?_
  rcases as a with ⟨w, -, e, f, l⟩ | ⟨-, e⟩
  swap; · simp [e, parH, parX] at h
  rw [e] at h
  have k : node c D (pl (str a.1.1 0).1 (lv a.1.1)) = some (zg a.2 (lv a.1.1)) ∨ node c E (pl (str a.1.1 0).1 (lv a.1.1)) = some (zg a.2 (lv a.1.1)) →
      ∀ i < lv a.1.1, node c D (pre (str a.1.1 0).1 i).1 = node c E (pre (str a.1.1 0).1 i).1 := fun n i g =>
    node_keep b.1 h (f ▸ n) (Or.inr (pre _ i).2) fun e => tg_ne g l f (Subtype.ext e.symm)
  exact ⟨fun z i => ⟨fun b => (k (Or.inl (Zc.zg (f := node c D) rfl z le_rfl l)) i b).symm.trans ((z i).1 b), (z i).2⟩,
    fun z i => ⟨fun b => (k (Or.inr (Zc.zg (f := node c E) rfl z le_rfl l)) i b).trans ((z i).1 b), (z i).2⟩⟩
theorem inv_sw : Keeps (InvR str lv Q t) (InvR str lv Q t) (Q.sw (Fresh c)) := bk_keeps fun a => swp_keeps (parX_wf _ _) (inv_cl as a)
/-- Decompressing the next cell. -/
theorem down (z : zeta C t ≤ 1 / 2) : Near (InvR str lv Q t) (Tj (ovN str lv tg) * Q.sw (Fresh c)) (Tj (ovL str lv)) (1.5 * √(zeta C t)) := by
  let G : W → Matrix (DB X R C × GTab c R) (DB X R C × GTab c R) ℂ := fun a => bk fun _ => swp ((tg a).elim (fun _ => none) parG)
  let S : Ext c W R J × DB X R C × GTab c R → Prop := fun x => (PC x.2.2 ∧ ∀ w, tg x.1.1.1 = some w → ∀ u : c.Str, w.1.tail = u.1 → x.2.2 u ≠ none) ∧
    Zc str lv x.1 x.2.2
  have k : ∀ a, Keeps (fun D => InvR str lv Q t (a, D)) (fun x => S (a, x)) (pk fun D => some (unf c D)) := fun a => keeps_of fun D _ b z =>
    Option.some.inj (pk_nz z) ▸ ⟨⟨unf_pc D, fun w g u f => by
      rcases as a with ⟨w', g', -, f', l⟩ | ⟨g', -⟩
      · obtain rfl := Option.some.inj (g.symm.trans g')
        show node c D u.1 ≠ none
        rw [← f, f', b.node l]; simp
      · exact nomatch g.symm.trans g'⟩, b.2⟩
  have n : Near (InvR str lv Q t) (bk fun a => pk (fun D => some (unf c D)) * swp (parH c (Q.ad a)))
      (bk fun a => G a.1.1 * pk fun D => some (unf c D)) (1.5 * √(zeta C t)) := bk_near (by positivity) fun a => by
    rcases as a with ⟨w, g, e, f, l⟩ | ⟨g, e⟩
    · simp only [G, g, Option.elim]
      rw [e]
      exact (file_node z).mono (fun D b => ⟨b.1.1, (e ▸ b.1.2 :), f ▸ b.node l⟩) le_rfl
    · simp only [G, g, Option.elim]
      rw [e]
      refine Near.mono (.of_eq fun v _ => ?_) (fun _ h => h) (by positivity)
      rw [← mulVec_mulVec, ← mulVec_mulVec, show parH c none = fun _ => none from rfl, swp_none, ← swp_bk]
      exact (swp_none _).symm
  have g : ∀ a, Keeps (fun x => S (a, x)) (fun x => S (a, x)) (G a.1.1) := fun a => bk_keeps fun o => by
    rcases as a with ⟨w, g, -, f, l⟩ | ⟨g, -⟩
    · rw [g]
      refine swp_keeps (parG_wf _) fun u u' h => and_congr (by simpa only [g, Option.some.injEq, forall_eq'] using cl_G _ u u' h) ?_
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact forall_congr' fun i => and_congr_left' (imp_congr_right fun b => by simp only [Function.update_of_ne (tg_ne b l f).symm])
    · rw [g]; exact fun v o => by rwa [Option.elim, swp_none]
  have b : Con S (KZ (ovN str lv tg) * pk rz) := SpongeIndiff.Con.mul (S' := fun x => PC x.2.2) (bk_con fun _ => TG_con _)
    (keeps_of fun x _ b z => Option.some.inj (pk_nz z) ▸ b.1.1) (pk_con fun x x' _ b b' d d' => by
      obtain ⟨e, e'⟩ := Prod.mk.inj (Option.some.inj (d.trans d'.symm))
      exact Prod.ext (b.2.uniq (e' ▸ b'.2) (Prod.mk.inj e).1) e')
  have := n.left b (bk_keeps fun a => (k a).mul (swp_keeps (parX_wf _ _) (inv_cl as a))) (bk_keeps fun a => (g a).mul (k a))
  rw [← bk_mul, ← bk_mul, bk_pk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (pk rz), Matrix.mul_assoc _ (pk rz), rz_bk, pk_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (pk rz), pk_mul] at this
  refine Eq.mp (congrArg (Near _ _ · _) ?_) this
  rw [Tj, KZ, KZ, bk_mul]
  congr 2; funext a
  rcases as a with ⟨w, g, -, f, l⟩ | ⟨g, -⟩
  · simp only [G, TG, ovN, g, Option.elim]
    rw [bk_mul, TT_G (if_neg fun ⟨i, b, d⟩ => tg_ne b l f d) fun u b => by
      obtain ⟨i, e, rfl⟩ := tg_up (f.symm.trans b)
      rw [ovL, ovP, if_pos ⟨i, by omega, rfl⟩]; simp]
  · simp only [G, TG, ovN, g, Option.elim]
    rw [bk_mul]
    exact congrArg bk (funext fun _ => Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, swp_none])
theorem lk_cell {a : Ext c W R J} {D : DB X R C} (h : InvR str lv Q t (a, D)) :
    lkH Q c a D = ((tg a.1.1).elim (some 0) fun w => node c D w.1).map (Q.act a) := by
  rcases as a with ⟨w, g, e, f, l⟩ | ⟨g, e⟩
  · have n := h.node l
    rw [← f] at n
    rw [lkH, e, g, Option.elim, node_eq, n, Option.bind_some, valH, if_pos ⟨_, w.2, _, n, rfl⟩]
    cases D _ <;> rfl
  · rw [lkH, e, g]; rfl
omit as
variable (on str)
def tgS (i : ℕ) (a : W) : Option c.Str := if Act on str i a then some (pre (str a 0).1 i) else none
def tgM (k : Fin (j + 1)) (a : W) : Option c.Str := if on a then some (str a k).1 else none
variable {on str}
theorem asks_step (i : ℕ) : Asks (R := R) (J := J) str (stepC on str i) (lev on str i) (tgS on str i) := fun a => by
  by_cases b : Act on str i a.1.1
  · have := b.2
    refine Or.inl ⟨_, if_pos b, ?_, ?_, lev_lt _ _⟩ <;> rw [(lev_act b).1]
    exacts [if_pos b, pre_tail _ (by omega)]
  · exact Or.inr ⟨if_neg b, if_neg b⟩
theorem ovN_step (i : ℕ) : ovN str (lev on str i) (tgS on str i) = ovL str (lev on str (i + 1)) := funext fun a => by
  by_cases b : Act on str i a
  · simp only [ovN, ovL, tgS, if_pos b, Option.elim, (lev_act b).1, (lev_act b).2, ovP_succ]
  · simp only [ovN, ovL, tgS, if_neg b, Option.elim, (lev_off b).1]
theorem asks_mid (same : ∀ a i, (str a i).1.1.tail = (str a 0).1.1.tail) {i : ℕ} (l : ∀ a, (str a 0).1.1.length ≤ i + 1) (k : Fin (j + 1)) :
    Asks (R := R) (J := J) str (midC on str k) (lev on str i) (tgM on str k) := fun a => by
  by_cases o : on a.1.1
  · have e : lev on str i a.1.1 = (str a.1.1 0).1.1.length - 1 := by have := l a.1.1; simp only [lev, if_pos o]; omega
    refine Or.inl ⟨_, if_pos o, ?_, ?_, lev_lt _ _⟩ <;> rw [e]
    exacts [if_pos o, by rw [pl_top, same]]
  · exact Or.inr ⟨if_neg o, if_neg o⟩
theorem lk_step {i : ℕ} {a a' : Ext c W R J} {D : DB X R C} (h : InvR str (lev on str i) (stepC on str i) t (a, D))
    (e : lkH (stepC on str i) c a D = some a') : ∃ y, a' = (stepC on str i).act a y ∧
      if Act on str i a.1.1 then (unf c D).2 (pre (str a.1.1 0).1 i) = some y else y = 0 := by
  rw [lk_cell (asks_step i) h] at e
  obtain ⟨y, k, rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨y, rfl, ?_⟩
  split_ifs with b
  · rwa [tgS, if_pos b] at k
  · rw [tgS, if_neg b] at k; exact (Option.some.inj k).symm
theorem X_kill {a : Ext c W R J} {g : DB X R C × GTab c R} {i : ℕ} (b : Act on str i a.1.1) (l : i < lv a.1.1) (h : g.2 (pre (str a.1.1 0).1 i) = none) (x) :
    (XF on str * KZ (ovL str lv) : Matrix _ _ ℂ) x (a, g) = 0 := sum_eq_zero fun i' _ => by
  by_contra z
  obtain ⟨e, z2⟩ := bk_nz (right_ne_zero_of_mul z)
  have := (TT_star (w := pre (str a.1.1 0).1 i) (if_pos ⟨i, l, rfl⟩) (bk_nz z2).2).2 h
  obtain ⟨_, k, -⟩ := Option.map_eq_some_iff.1 (pk_nz (left_ne_zero_of_mul z))
  beta_reduce at k
  rw [e, if_neg fun n => (n b.1).1 i b.2 this] at k
  exact nomatch k
theorem X_mid {k : Fin (j + 1)} (as : Asks (R := R) (J := J) str (midC on str k) lv (tgM on str k)) {φ : Ext c W R J × DB X R C → ℂ} (o : On (InvR str lv (midC on str k) t) φ) :
    XI on str k *ᵥ (Tj (ovN str lv (tgM on str k)) *ᵥ φ) = Tj (ovN str lv (tgM on str k)) *ᵥ (look (lkH (midC on str k) c) *ᵥ φ) := by
  rw [Tj, ← mulVec_mulVec, XI, KZ, look_bk (T := fun _ => True) (lk := fun a g => if on a.1.1 then
    (g.2 (str a.1.1 k).1).map fun y => (addAt k y a.1, a.2) else some a) (fun _ _ => trivial) (fun a g i _ z => by
      refine if_ctx_congr Iff.rfl (fun b => ?_) fun _ => rfl
      rw [TT_iota (Or.inr ⟨by simp [ovN, tgM, b], (str a.1.1 k).2⟩) (bk_nz z).2, io, Option.map_map]; rfl) fun a g a' _ h => by
      split_ifs at h
      · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
      · rw [← Option.some.inj h], ← mulVec_mulVec]
  refine congrArg _ ?_
  rw [mulVec_mulVec, mulVec_mulVec, look, look, pk_mul, pk_mul]
  refine (mv_congr o fun ⟨a, D⟩ x h => ?_)
  simp only [pk, of_apply]
  congr 2
  rw [lk_cell as h, Option.bind_some, tgM]
  by_cases b : on a.1.1
  · erw [if_pos b, if_pos b]
    show Option.map _ (Option.map _ (node c D (str a.1.1 k).1.1)) = Option.bind (Option.map _ (Option.map _ (node c D (str a.1.1 k).1.1))) _
    cases node c D (str a.1.1 k).1.1 <;> rfl
  · erw [if_neg b, if_neg b]; simp [midC, addAt]
theorem X_zero {i : ℕ} (l : ∀ a, (str a 0).1.1.length ≤ i + 1) {φ : Ext c W R J × DB X R C → ℂ} (o : On (Inv str (lev on str i) t) φ) :
    XP on str 0 *ᵥ (Tj (ovL str (lev on str i)) *ᵥ φ) = Tj (ovL str (lev on str i)) *ᵥ φ := by
  have k : Keeps (Inv str (lev on str i) t) (fun x : Ext c W R J × Ideal c R => on x.1.1.1 → ∀ k, k + 1 < (str x.1.1.1 0).1.1.length →
      x.2.2 (pre (str x.1.1.1 0).1 k) ≠ none) (Tj (ovL str (lev on str i))) := keeps_of fun ⟨a, D⟩ x h z b r g => by
    rw [Tj, mul_pk] at z
    obtain ⟨e, z2⟩ := bk_nz (show KZ _ x ((a.1, 0), unf c D) ≠ 0 from z)
    have := l a.1.1
    have := len_le (str a.1.1 0).1
    rw [show x.1.1 = a.1 by rw [e]] at b g ⊢
    have lv : r < lev on str i a.1.1 := by simp only [lev, if_pos b]; omega
    rw [Ne, TT_star (if_pos ⟨r, lv, rfl⟩) (bk_nz z2).2, (h.2 ⟨r, by omega⟩).1 lv]; simp
  rw [XP, look]
  refine (mv_congr (N := pk some) (k φ o) fun x y h => ?_).trans (pk_one _)
  rw [pk, pk, of_apply, of_apply, if_pos (c := _ → _) fun b => ⟨h b, fun _ n => absurd n (Nat.not_lt_zero _)⟩, addM_zero]; rfl
theorem X_step {i : ℕ} {φ : Ext c W R J × DB X R C → ℂ} (o : On (InvR str (lev on str i) (stepC on str i) t) φ) :
    XF on str *ᵥ (Tj (ovL str (lev on str (i + 1))) *ᵥ (look (lkH (stepC on str i) c) *ᵥ φ)) = XF on str *ᵥ (Tj (ovL str (lev on str (i + 1))) *ᵥ φ) := by
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Tj, ← Matrix.mul_assoc, look]
  refine mv_congr o fun ⟨a, D⟩ x h => ?_
  rw [mul_pk]
  rcases e : lkH (stepC on str i) c a D with _ | a'
  · rw [lk_cell (asks_step i) h, Option.map_eq_none_iff, tgS] at e
    split_ifs at e with b
    swap; · exact nomatch e
    rw [mul_pk]
    exact (X_kill (a := (a.1, 0)) b (by rw [(lev_act b).2]; omega) e x).symm
  · obtain ⟨y, rfl, -⟩ := lk_step h e
    simp only [mul_pk, Option.map_some, Option.elim]; rfl
theorem cell_has {i : ℕ} {a : Ext c W R J} {D : DB X R C} (h : Zc str (lev on str (i + 1)) a (unf c D).2) (b : Act on str i a.1.1) :
    D (c.x (pre (str a.1.1 0).1 i).1 (zg a.2 i).2) = some (zg a.2 (i + 1)) ∧ node c D (pre (str a.1.1 0).1 i).1 = some (zg a.2 (i + 1)) := by
  have l := b.2
  have n : node c D (pre (str a.1.1 0).1 i).1 = _ := Zc.zg (f := node c D) rfl h (i := i + 1) (lev_act b).2.ge l
  refine ⟨?_, n⟩
  rwa [node_eq, pre_tail _ (by omega), Zc.zg (f := node c D) rfl h (i := i) (by rw [(lev_act b).2]; omega) (by omega)] at n
theorem thin_step {i : ℕ} (z : zeta C t ≤ 1 / 2) {φ : Ext c W R J × DB X R C → ℂ} (o : On (InvR str (lev on str (i + 1)) (stepC on str i) t) φ) :
    nm ((stepC on str i).sw (Fresh c) *ᵥ φ - φ) ≤ 2 * (√(Fintype.card C))⁻¹ * nm φ := by
  have := bk_near (M := fun a => swp (parH c ((stepC on str i).ad a))) (N := fun _ => pk fun b => some b)
    (c := 2 * (√(Fintype.card C))⁻¹) (by positivity) (fun a => by
    by_cases b : Act on str i a.1.1
    · have e : (stepC on str i).ad a = _ := if_pos b
      rw [e]
      exact (thin (y := zg a.2 (i + 1)) z).mono (fun D h => ⟨(e ▸ h.1.2 :), (cell_has h.2 b).1⟩) le_rfl
    · rw [show (stepC on str i).ad a = _ from if_neg b]
      exact Near.mono (.of_eq fun v _ => (swp_none v).trans (pk_one v).symm) (fun _ h => h) (by positivity)) φ o
  rwa [bk_pk, pk_one] at this
theorem T_step {i : ℕ} {φ : Ext c W R J × DB X R C → ℂ} (o : On (Inv str (lev on str (i + 1)) t) φ) :
    Tj (ovL str (lev on str (i + 1))) *ᵥ (look (lkH (stepC on str i) c) *ᵥ φ) = Tj (ovL str (lev on str (i + 1))) *ᵥ φ ∧
    On (InvR str (lev on str i) (stepC on str i) t) (look (lkH (stepC on str i) c) *ᵥ φ) := by
  have l : ∀ (a : Ext c W R J) D, Inv str (lev on str (i + 1)) t (a, D) → ∃ y, lkH (stepC on str i) c a D = some ((stepC on str i).act a y) ∧
      if Act on str i a.1.1 then (unf c D).2 (pre (str a.1.1 0).1 i) = some y else y = 0 := fun a D h => by
    by_cases b : Act on str i a.1.1
    · exact ⟨_, by rw [lkH, show (stepC on str i).ad a = _ from if_pos b, valH, (cell_has (a := a) (D := D) h.2 b).1]; rfl, by
        rw [if_pos b]; exact (cell_has h.2 b).2⟩
    · exact ⟨0, by rw [lkH, show (stepC on str i).ad a = _ from if_neg b]; rfl, by rw [if_neg b]⟩
  refine ⟨?_, look_keeps (fun a D a' h e => ?_) φ o⟩
  · rw [mulVec_mulVec, Tj, look]
    refine mv_congr o fun ⟨a, D⟩ x h => ?_
    obtain ⟨y, e, -⟩ := l a D h
    rw [mul_pk]; simp only [e, mul_pk, Option.map_some, Option.elim]; rfl
  · obtain ⟨y, e', b⟩ := l a D h
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact ⟨⟨h.1.1, (rest_size _ _).1.trans h.1.2⟩, h.2.pop b⟩
theorem sw_sw {A : Type} [Fintype A] (Q : Call A X (R × C)) (u : A × DB X R C → ℂ) : Q.sw (Fresh c) *ᵥ (Q.sw (Fresh c) *ᵥ u) = u := by
  funext ⟨a, i⟩; simp only [Call.sw, bk_mv]; exact congrFun (swp_swp (parX_wf _ _) _) i
theorem Inv.r {x : Ext c W R J × DB X R C} (h : Inv str lv t x) : InvR str lv Q t x := ⟨⟨h.1.1, (rest_size _ _).1.trans h.1.2⟩, h.2⟩
theorem InvR.i {x : Ext c W R J × DB X R C} (h : InvR str lv Q t x) : Inv str lv (t + 1) x :=
  ⟨⟨h.1.1, (rest_size _ _).2.trans (Nat.succ_le_succ h.1.2)⟩, h.2⟩
theorem rel_H {A : Type} [Fintype A] {ε β : ℝ} {f : (X → R × C) → A → ℂ} {ψ : A × DB X R C → ℂ} (r : Rel ε f ψ) (n : nm ψ ≤ β)
    (o : On (fun z => size z.2 ≤ t) ψ) (z : zeta C t ≤ 1 / 2) (Q : Call A X (R × C)) (a : ∀ a, Q.ad a = none → Q.act a 0 = a) :
    Rel (ε + 3 * √(zeta C t) * β) (fun h => pm (Q.fn h) *ᵥ f h) (HX Q c *ᵥ ψ) :=
  r.call n o Q (lkH_reads Q a) zeta0 z fun _ l => fresh_many l
variable {s : ℕ} {β : ℝ} (z : ∀ i < s, zeta C i ≤ 1 / 2)
include z
theorem down' (as : Asks str Q lv tg) (l : t < s) (φ) (o : On (InvR str lv Q t) φ) (n : nm φ ≤ β) :
    nm (Tj (ovN str lv tg) *ᵥ (Q.sw (Fresh c) *ᵥ φ) - Tj (ovL str lv) *ᵥ φ) ≤ 1.5 * √(zeta C t) * β := by
  rw [mulVec_mulVec]; exact (down as (z _ l) φ o).trans (mul_le_mul_of_nonneg_left n (by positivity))
include same
theorem mids_step {i : ℕ} (l : ∀ a, (str a 0).1.1.length ≤ i + 1) {ε : ℝ} {f : (X → R × C) → Ext c W R J → ℂ} {ψ : Ext c W R J × DB X R C → ℂ}
    (r : Rel ε f ψ) (o : On (Inv str (lev on str i) t) ψ) (p : nm ψ ≤ β) : ∀ m lm, t + m ≤ s → ∃ χ,
      Rel (ε + (∑ i ∈ Ico t (t + m), e₁ C i) * β) (fun h => pm (mids on str h m lm) *ᵥ f h) χ ∧ On (Inv str (lev on str i) (t + m)) χ ∧ nm χ ≤ β ∧
      nm (XP on str m *ᵥ (Tj (ovL str (lev on str i)) *ᵥ ψ) - Tj (ovL str (lev on str i)) *ᵥ χ) ≤ (∑ i ∈ Ico t (t + m), e₂ C i) * β
  | 0, _, _ => ⟨ψ, by
      simp only [Nat.add_zero, Ico_self, sum_empty, zero_mul, add_zero]
      convert r using 2 with h; rw [pm_pk]; exact pk_one _, o, p, by rw [X_zero l o, sub_self, nm_zero]; simp⟩
  | m + 1, lm, b => by
    obtain ⟨χ, r1, o1, n1, c1⟩ := mids_step l r o p m (Nat.le_of_succ_le lm) (by omega)
    have as := asks_mid (on := on) (R := R) (J := J) same l ⟨m, lm⟩
    have o2 := inv_sw as χ (o1.mono fun _ h => h.r)
    have o3 : On (InvR str (lev on str i) (midC on str ⟨m, lm⟩) (t + m)) _ := look_keeps (lk := lkH (midC on str ⟨m, lm⟩) c) (fun a D a' h e => by
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact h) _ o2
    have o4 := inv_sw as _ o3
    have n4 := (HX_con (c := c) (midC on str ⟨m, lm⟩) χ fun _ _ => trivial).trans n1
    have r2 := rel_H (c := c) r1 n1 (o1.mono fun _ h => h.1.2) (z _ (by omega)) (midC on str ⟨m, lm⟩) fun a _ => by simp [midC, addAt]
    rw [← Nat.add_assoc, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), XP_succ on str ⟨m, lm⟩]
    refine ⟨HX (midC on str ⟨m, lm⟩) c *ᵥ χ, ?_, ?_, n4, ?_⟩
    · convert r2.mono (ε' := ε + (∑ i ∈ Ico t (t + m), e₁ C i + e₁ C (t + m)) * β) (by
        have := mul_nonneg (show 0 ≤ 2 * (√(Fintype.card C))⁻¹ by positivity) ((nm0 _).trans p)
        unfold e₁ at *; linarith) using 2 with h
      rw [pm_mv]; rfl
    · simp only [HX, ← mulVec_mulVec]; exact o4.mono fun _ h => h.i
    simp only [HX, ← mulVec_mulVec] at n4 ⊢
    have cX := fun v => XI_con (J := J) (R := R) on str ⟨m, lm⟩ v fun _ _ => trivial
    have a0 := (cX _).trans c1
    have a1 := (cX _).trans (down' z as (by omega) χ (o1.mono fun _ h => h.r) n1)
    have a2 := down' z as (by omega) _ o4 n4
    rw [mulVec_sub] at a0
    rw [mulVec_sub, X_mid as o2, nm_rev] at a1
    rw [sw_sw] at a2
    linarith [(nm_tri _ _ _).trans (add_le_add a0 ((nm_tri _ _ _).trans (add_le_add a1 a2))), mul_le_mul_of_nonneg_right (e₂_ge (C := C) (t + m)) ((nm0 _).trans p)]
theorem proc_step : ∀ (d i t : ℕ) (ε : ℝ) (f : (X → R × C) → Ext c W R J → ℂ) (ψ : Ext c W R J × DB X R C → ℂ),
    (∀ a, (str a 0).1.1.length ≤ i + d + 1) → t + (2 * d + (j + 1)) ≤ s → Rel ε f ψ → On (Inv str (lev on str i) t) ψ → nm ψ ≤ β → ∃ χ,
      Rel (ε + (∑ i ∈ Ico t (t + (2 * d + (j + 1))), e₁ C i) * β) (fun h => pm (proc on str h d i) *ᵥ f h) χ ∧
      On (Inv str (lev on str i) (t + (2 * d + (j + 1)))) χ ∧ nm χ ≤ β ∧
      nm (XF on str *ᵥ (Tj (ovL str (lev on str i)) *ᵥ ψ) - Tj (ovL str (lev on str i)) *ᵥ χ) ≤ (∑ i ∈ Ico t (t + (2 * d + (j + 1))), e₂ C i) * β := by
  have cX := fun v => XF_con (J := J) (R := R) on str v fun _ _ => trivial
  have p0 : 0 ≤ 2 * (√(Fintype.card C))⁻¹ := by positivity
  intro d
  induction d with
  | zero => intro i t ε f ψ l b r o p; rw [Nat.mul_zero, Nat.zero_add] at *; exact mids_step same z l r o p _ le_rfl b
  | succ d ih =>
    intro i t ε f ψ l b r o p
    have as := asks_step (R := R) (J := J) (on := on) (str := str) i
    have z0 : ∀ a, (stepC (R := R) (J := J) on str i).ad a = none → (stepC on str i).act a 0 = a := fun a _ => by simp [stepC]
    have o1 := inv_sw as ψ (o.mono fun _ h => h.r)
    have n1 := (((lkH_con (c := c) (stepC on str i)).mul' (sw_con (c := c) (stepC on str i))) ψ fun _ _ => trivial).trans p
    rw [← mulVec_mulVec] at n1
    have o2 : On (InvR str (lev on str (i + 1)) (stepC on str i) t) _ := look_keeps (lk := lkH (stepC on str i) c) (fun a D a' h e => by
      obtain ⟨y, rfl, k⟩ := lk_step h e; exact ⟨by rw [(stepC on str i).fix]; exact h.1, h.2.push k⟩) _ o1
    have o3 : On (Inv str (lev on str (i + 1)) (t + 1)) _ := o2.mono fun _ h => InvR.i h
    have r1 := rel_H (c := c) r p (o.mono fun _ h => h.1.2) (z t (by omega)) _ z0
    simp only [HX, ← mulVec_mulVec] at r1
    have th := thin_step (z t (by omega)) o2
    obtain ⟨χ, r2, o4, n4, c4⟩ := ih (i + 1) (t + 1) _ _ _ (fun a => by have := l a; omega) (by omega)
      (r1.near (th.trans (mul_le_mul_of_nonneg_left n1 p0))) o3 n1
    obtain ⟨x1, x2⟩ := T_step o4
    have n5 := (lkH_con (c := c) (stepC on str i) χ fun _ _ => trivial).trans n4
    have n6 := (sw_con (c := c) (stepC on str i) _ fun _ _ => trivial).trans n5
    have o6 := inv_sw as _ x2
    have r3 := rel_H (c := c) r2 n4 (o4.mono fun _ h => h.1.2) (z _ (by omega)) _ z0
    have t4 := (((sw_con (c := c) (stepC on str i)).mul' (lkH_con (c := c) (stepC on str i))) _ fun _ _ => trivial).trans
      ((thin_step (z _ (by omega)) (o4.mono fun _ h => h.r)).trans (mul_le_mul_of_nonneg_left n4 p0))
    simp only [HX, ← mulVec_mulVec, mulVec_sub] at r3 t4
    have r4 := r3.near t4
    have e : t + (2 * (d + 1) + (j + 1)) = t + 1 + (2 * d + (j + 1)) + 1 := by omega
    rw [e, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (f := e₂ C) (by omega)]
    refine ⟨_, ?_, o6.mono fun _ h => h.i, n6, ?_⟩
    · convert r4 using 1
      · unfold e₁; ring
      · funext h; simp only [pm_mv]; rfl
    have a1 := (cX _).trans (down' z as (by omega) ψ (o.mono fun _ h => h.r) p)
    have a2 := down' z as (by omega) _ o6 n6
    rw [ovN_step] at a1 a2
    rw [mulVec_sub, ← X_step o1, nm_rev] at a1
    rw [sw_sw, x1] at a2
    have b0 := (nm0 _).trans p
    have := mul_le_mul_of_nonneg_right (e₂_ge (C := C) t) b0
    have := mul_le_mul_of_nonneg_right (e₂_ge (C := C) (t + 1 + (2 * d + (j + 1)))) b0
    linarith [(nm_tri _ _ _).trans (add_le_add a1 ((nm_tri _ _ _).trans (add_le_add c4 a2))), mul_nonneg (Real.sqrt_nonneg (zeta C t)) b0,
      mul_nonneg (Real.sqrt_nonneg (zeta C (t + 1 + (2 * d + (j + 1))))) b0]
omit z same
variable (on str)
theorem cons_step {k t s : ℕ} {ε : ℝ} (short : ∀ a i, (str a i).1.1.length ≤ k) (same : ∀ a i, (str a i).1.1.tail = (str a 0).1.1.tail)
    (l : t + (2 * (k - 1) + (j + 1)) ≤ s) (z : ∀ i < s, zeta C i ≤ 1 / 2) {f : (X → R × C) → Ext c W R J → ℂ} {ψ : Ext c W R J × DB X R C → ℂ}
    (r : Rel ε f ψ) (f0 : ∀ h, On (·.2 = 0) (f h)) (o : On (fun x => x.1.2 = 0 ∧ CF c x.2 ∧ size x.2 ≤ t) ψ) (p : nm ψ ≤ β) :
    ∃ χ, Rel (ε + (∑ i ∈ Ico t (t + (2 * (k - 1) + (j + 1))), e₁ C i) * β) (fun h => pm (fun a => (addF (c.hash h) on str a.1, a.2)) *ᵥ f h) χ ∧
      On (fun x => x.1.2 = 0 ∧ CF c x.2 ∧ size x.2 ≤ t + (2 * (k - 1) + (j + 1))) χ ∧ nm χ ≤ β ∧
      nm (XF on str *ᵥ (TA *ᵥ ψ) - TA *ᵥ χ) ≤ (∑ i ∈ Ico t (t + (2 * (k - 1) + (j + 1))), e₂ C i) * β := by
  have l0 : ∀ a, lev on str 0 a = 0 := fun a => by simp [lev]
  have i0 : ∀ t (x : Ext c W R J × DB X R C), Inv str (lev on str 0) t x ↔ x.1.2 = 0 ∧ CF c x.2 ∧ size x.2 ≤ t := fun t x =>
    ⟨fun h => ⟨funext fun i => (h.2 i).2 (by simp [l0]), h.1⟩, fun h => ⟨h.2, fun i => ⟨by simp [l0], fun _ => congrFun h.1 i⟩⟩⟩
  have tj : ∀ t (φ : Ext c W R J × DB X R C → ℂ), On (Inv str (lev on str 0) t) φ → Tj (ovL str (lev on str 0)) *ᵥ φ = TA *ᵥ φ :=
    fun t φ o => mv_congr o fun ⟨⟨a, z⟩, D⟩ i h => by
    obtain rfl : z = 0 := ((i0 _ _).1 h).1
    rw [Tj, mul_pk, TA, KZ, T]
    simp only [Option.elim, bk, of_apply, mul_pk, show ∀ a, ovL str (lev on str 0) a = fun _ => none from fun a => funext fun u =>
      if_neg (by simp [l0])]
  have k1 : ∀ a, (str a 0).1.1.length ≤ 0 + (k - 1) + 1 := fun a => by have := short a 0; have := len_pos (str a 0).1; omega
  obtain ⟨χ, a, b, d, e⟩ := proc_step same z (k - 1) 0 t ε f ψ k1 l r (o.mono fun x => (i0 _ x).2) p
  rw [tj _ _ b, tj _ _ (o.mono fun x => (i0 _ x).2)] at e
  refine ⟨χ, ?_, b.mono fun x => (i0 _ x).1, d, e⟩
  convert a using 2 with h
  refine mv_congr (f0 h) fun x _ g => ?_
  rw [pm, pm, of_apply, of_apply, proc_eq same h _ 0 x (k1 _) fun i => ⟨by simp [l0], fun _ => congrFun g i⟩]

end ChainIndiff
