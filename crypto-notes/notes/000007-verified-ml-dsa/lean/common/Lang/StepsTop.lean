import Lang.Steps
import Lang.Cost
import Lang.ArraysMore
/-! The bounds on values hold. -/
namespace MlDsa.Lang

structure Capped (A : Caps) (Γ : List Nat) (s : St) : Prop where
  var : ∀ x, s.var x ≤ Γ.getD x 0
  len : ∀ a, (s.arr a).size ≤ A.lens.getD a 0
  ent : ∀ a i, rd (s.arr a) i ≤ A.ents.getD a 0

variable {A : Caps} {Γ Δ : List Nat} {s : St}

theorem atOnce_eq {α : Type} (n : Nat) (k : Nat → α) : atOnce n k = k n := by cases n <;> rfl
theorem allAtOnce_eq {α : Type} (l : List Nat) (k : List Nat → α) : allAtOnce l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [allAtOnce, atOnce_eq, ih]

theorem given_both {p : Prop} [Decidable p] {x v : Nat} (hv : given p x = some v) : p ∧ v = x := by
  unfold given at hv; split at hv
  · cases hv; exact ⟨‹_›, rfl⟩
  · cases hv
theorem lim_gt_zero (w : W) : 0 < w.lim := by cases w <;> decide
theorem bits_le_64 (w : W) : w.bits ≤ 64 := by cases w <;> decide
theorem lt_ones {a n : Nat} (h : a ≤ n) : a < 2 ^ (n.log2 + 1) := Nat.lt_of_le_of_lt h Nat.lt_log2_self
theorem or_le_ones {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : a ||| b ≤ allOnes n :=
  Nat.le_sub_one_of_lt (Nat.or_lt_two_pow (lt_ones ha) (lt_ones hb))
theorem xor_le_ones {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : a ^^^ b ≤ allOnes n :=
  Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow (lt_ones ha) (lt_ones hb))
theorem mod_lim_le (a : Nat) (w : W) : a % w.lim ≤ w.lim - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (lim_gt_zero w))

theorem Op.le_top {op : Op} {w : W} {x y v a b lo : Nat} (hv : op.eval w x y = some v) (hx : x ≤ a) (hy : y ≤ b) (hl : lo ≤ y) :
    v ≤ op.top w a b lo := by
  have hb := bits_le_64 w
  cases op <;> simp only [Op.eval, Option.some.injEq] at hv <;> simp only [Op.top]
  case add => obtain ⟨h, rfl⟩ := given_both hv; omega
  case sub => obtain ⟨h, rfl⟩ := given_both hv; omega
  case mul => obtain ⟨h, rfl⟩ := given_both hv; have := Nat.mul_le_mul hx hy; omega
  case shl =>
    obtain ⟨h, rfl⟩ := given_both hv
    have : x <<< y ≤ a * 2 ^ min b 64 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mul_le_mul hx (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  case wadd => exact hv ▸ mod_lim_le ..
  case wsub => exact hv ▸ mod_lim_le ..
  case wmul => exact hv ▸ mod_lim_le ..
  case wshl => obtain ⟨h, rfl⟩ := given_both hv; exact mod_lim_le ..
  case mulhi => exact hv ▸ Nat.div_le_div_right (Nat.mul_le_mul hx hy)
  case and => have := @Nat.and_le_left x y; have := @Nat.and_le_right x y; omega
  case or => exact hv ▸ or_le_ones (by omega) (by omega)
  case xor => exact hv ▸ xor_le_ones (by omega) (by omega)
  case shr =>
    obtain ⟨h, rfl⟩ := given_both hv
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div hx (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.ne_of_gt (Nat.two_pow_pos _))
  case rotl =>
    obtain ⟨h, rfl⟩ := given_both hv
    have := mod_lim_le (x <<< y) w
    have := Nat.shiftRight_le x (w.bits - y)
    exact or_le_ones (by omega) (by omega)
  case div => obtain ⟨h, rfl⟩ := given_both hv; exact Nat.div_le_div hx (by omega) (by omega)
  case mod =>
    obtain ⟨h, rfl⟩ := given_both hv
    have := Nat.mod_le x y; have := Nat.mod_lt x (Nat.pos_of_ne_zero h); omega
  all_goals exact hv ▸ bit_le

theorem le_foldl_max (l : List Nat) (z : Nat) : z ≤ l.foldl max z ∧ ∀ j, l.getD j 0 ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => exact ⟨Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | cons a l ih =>
    have := ih (max z a)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) this.1, fun j => ?_⟩
    cases j with
    | zero => exact Nat.le_trans (Nat.le_max_right ..) this.1
    | succ j => exact this.2 j

theorem Expr.val_eq {e : Expr} {v : Nat} (h : e.eval s = some v) : e.val s = v := by simp [Expr.val, h]
theorem Expr.bot_le (e : Expr) : e.bot ≤ e.val s := by cases e <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem Expr.le_top (hs : Capped A Γ s) : ∀ {e : Expr} {v : Nat}, e.eval s = some v → v ≤ e.top A Γ := by
  intro e
  induction e with
  | lit n => intro v h; cases h; exact Nat.le_refl _
  | var x => intro v h; cases h; exact hs.var x
  | len a => intro v h; cases h; exact hs.len a
  | get a i _ =>
    intro v h
    obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact (given_both h).2 ▸ hs.ent a j
  | tab T i _ =>
    intro v h
    obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [(given_both h).2, ← getD_toList]; exact (le_foldl_max _ 0).2 j
  | bin op w a b iha ihb =>
    intro v h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    exact Op.le_top h (iha hx) (ihb hy) (Expr.val_eq hy ▸ b.bot_le)
  | sel c a b _ iha ihb =>
    intro v h
    obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    have := iha hx; have := ihb hy
    rw [(given_both h).2, Expr.top]; split <;> omega
  | low w e ih =>
    intro v h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have := ih hx; have := mod_lim_le x w; have := Nat.mod_le x w.lim
    rw [Expr.top]; omega
  | fit w e ih =>
    intro v h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    have := ih hx; have := given_both h
    rw [Expr.top]; omega

theorem Expr.val_le (hs : Capped A Γ s) (e : Expr) : e.val s ≤ e.top A Γ := by
  unfold Expr.val
  cases h : e.eval s with
  | none => exact Nat.zero_le _
  | some v => exact Expr.le_top hs h

theorem le_gap (hs : Capped A Γ s) (lo hi : Expr) : hi.val s - lo.val s ≤ loopGap A Γ lo hi := by
  have h1 := hi.val_le hs
  have h2 := lo.bot_le (s := s)
  unfold loopGap
  split
  · next x w y e =>
    split
    · next c =>
      subst c
      have h3 := e.val_le hs
      show (Expr.eval s (.bin .add w (.var x) e)).getD 0 - s.var x ≤ _
      cases h : Expr.eval s (.bin .add w (.var x) e) with
      | none => simp
      | some v =>
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
        have := (given_both h).2
        rw [Expr.val_eq hy] at h3
        show v - _ ≤ _
        omega
    · omega
  · omega

theorem Slice.size_le (hs : Capped A Γ s) (x : Slice) : (x.words s).size ≤ x.top A Γ := by
  have := x.len.val_le hs
  have := hs.len x.a
  simp only [Slice.words, St.read, size_slice_eq, Slice.top]; omega
theorem Slice.work_le (hs : Capped A Γ s) (x : Slice) : x.work s ≤ x.steps A Γ := Nat.add_le_add_left (x.size_le hs) _
theorem Slice.ent_le (hs : Capped A Γ s) (x : Slice) (i : Nat) : rd (x.words s) i ≤ A.ents.getD x.a 0 := by
  simp only [Slice.words, St.read, rd_slice]; split
  · exact hs.ent ..
  · exact Nat.zero_le _
theorem sum_map_mono {α : Type} {f g : α → Nat} (h : ∀ a, f a ≤ g a) (l : List α) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih

theorem underTop_le : ∀ {l k : List Nat}, underTop l k = true → ∀ x, l.getD x 0 ≤ k.getD x 0
  | [], _, _, _ => Nat.zero_le _
  | _ :: _, [], h, _ => by simp [underTop] at h
  | a :: l, b :: k, h, x => by
    simp only [underTop, Bool.and_eq_true, decide_eq_true_eq] at h
    cases x with
    | zero => exact h.1
    | succ x => exact underTop_le h.2 x
theorem le_joinTop : ∀ (l k : List Nat) (x : Nat), l.getD x 0 ≤ (joinTop l k).getD x 0 ∧ k.getD x 0 ≤ (joinTop l k).getD x 0
  | [], [], _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | [], _ :: _, _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
  | _ :: _, [], _ => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | a :: l, b :: k, 0 => ⟨Nat.le_max_left .., Nat.le_max_right ..⟩
  | _ :: l, _ :: k, x + 1 => le_joinTop l k x

theorem Capped.mono (hs : Capped A Γ s) (h : ∀ x, Γ.getD x 0 ≤ Δ.getD x 0) : Capped A Δ s :=
  ⟨fun x => Nat.le_trans (hs.var x) (h x), hs.len, hs.ent⟩
theorem Capped.bindVar (hs : Capped A Γ s) {x v u n : Nat} {z : Nat × List Nat} (h : bindVar Γ x u n = some z) (hv : v ≤ u) :
    z.1 = n ∧ Capped A z.2 (s.set x v) := by
  simp only [Lang.bindVar, atOnce_eq, allAtOnce_eq] at h
  split at h
  · next c =>
    cases h
    refine ⟨rfl, fun y => ?_, hs.len, hs.ent⟩
    have := hs.var y
    simp only [St.var, St.set, rd_wr, List.getD_eq_getElem?_getD, List.getElem?_set] at this ⊢
    by_cases e : x = y
    · subst e; simp only [true_and, if_true, c, Option.getD_some]
      split
      · exact hv
      · next d => rw [rd_of_le (by omega)]; exact Nat.zero_le _
    · rw [if_neg (fun d => e d.1.symm), if_neg e]; exact this
  · cases h
theorem bin_val {op : Op} {w : W} {a b : Expr} (h : (Expr.bin op w a b).val s ≠ 0) :
    ∃ v, v ≠ 0 ∧ op.eval w (a.val s) (b.val s) = some v := by
  cases e : Expr.eval s (.bin op w a b) with
  | none => exact absurd (by rw [Expr.val, e]; rfl) h
  | some v =>
    have e' : (a.eval s).bind (fun x => (b.eval s).bind fun y => op.eval w x y) = some v := e
    obtain ⟨x, hx, e'⟩ := Option.bind_eq_some_iff.1 e'
    obtain ⟨y, hy, e'⟩ := Option.bind_eq_some_iff.1 e'
    exact ⟨v, Expr.val_eq e ▸ h, by rw [Expr.val_eq hx, Expr.val_eq hy]; exact e'⟩
theorem Capped.granted (c : Expr) {Γ : List Nat} (hs : Capped A Γ s) (hc : c.val s ≠ 0) : Capped A (c.granted A Γ) s := by
  fun_induction Expr.granted A c Γ with
  | case1 w a b Γ iha ihb =>
    obtain ⟨v, h0, hv⟩ := bin_val hc
    cases hv
    exact ihb (iha hs fun e => h0 (by rw [e, Nat.zero_and])) fun e => h0 (by rw [e, Nat.and_zero])
  | case2 w x e Γ =>
    obtain ⟨v, h0, hv⟩ := bin_val hc
    cases hv
    have h1 : s.var x < e.val s := Decidable.not_not.1 (mt bit_eq_zero.2 h0)
    have h2 := e.val_le hs
    refine ⟨fun y => ?_, hs.len, hs.ent⟩
    have h3 := hs.var y
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at h3 ⊢
    split
    · next d =>
      subst d
      split
      · show _ ≤ min _ _; omega
      · rwa [List.getElem?_eq_none (by omega)] at h3
    · exact h3
  | case3 => exact hs
theorem Capped.change (hs : Capped A Γ s) {a : Nat} {f : Array Nat → Array Nat} (hf : ∀ x, (f x).size = x.size)
    (hb : ∀ i, rd (f (s.arr a)) i ≤ A.ents.getD a 0) : Capped A Γ (s.change a f) := by
  refine ⟨hs.var, fun b => by rw [size_arr_change s a b f hf]; exact hs.len b, fun b i => ?_⟩
  have := hb i
  have := hs.ent b i
  simp only [St.change, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_modify] at *
  split
  · next e => subst e; cases h : s.arrs[a]? <;> simp_all
  · assumption
theorem Capped.write (hs : Capped A Γ s) {r : Region} {b : Array Nat} (hb : ∀ i, rd b i ≤ A.ents.getD r.a 0) : Capped A Γ (s.write r b) :=
  hs.change (fun _ => size_splice) fun i => by
    rw [rd_splice]; split
    · exact hb _
    · exact hs.ent ..
theorem Capped.back {t : St} : ∀ (j : Nat) (ps : List Arr) (rs : List Region) {s : St}, Capped A Γ s →
    (∀ k r, rs[k]? = some r → ∀ i, rd (t.arr (j + k)) i ≤ A.ents.getD r.a 0) → Capped A Γ (back t j ps rs s)
  | _, [], _, _, hs, _ => hs
  | _, _ :: _, [], _, hs, _ => hs
  | j, p :: ps, r :: rs, s, hs, h => by
    refine Capped.back (j + 1) ps rs ?_ fun k q hq i => by have := h (k + 1) q hq i; rwa [Nat.add_assoc, Nat.add_comm 1 k]
    split
    · exact hs.write (h 0 r rfl)
    · exact hs

end MlDsa.Lang
