import Lang.Arrays
import Lang.Types
/-! States that agree on public data, and what keeps them so. -/
namespace Threshold.Lang

structure Low (Γ : Levels) (s t : St) : Prop where
  nv : s.vars.size = t.vars.size
  na : s.arrs.size = t.arrs.size
  sz : ∀ a, (s.arr a).size = (t.arr a).size
  var : ∀ x, Γ.var x = false → s.var x = t.var x
  arr : ∀ a, Γ.arr a = false → s.arr a = t.arr a

variable {Γ Δ : Levels} {s t : St}

theorem Low.eval (h : Low Γ s t) : ∀ e : Expr, e.hi Γ = false → e.eval s = e.eval t := by
  intro e
  induction e with
  | lit n => intro _; rfl
  | var x => intro hx; simp only [Expr.eval, h.var x hx]
  | len a => intro _; simp only [Expr.eval, h.sz a]
  | get a i ih =>
    intro hx; simp only [Expr.hi, Bool.or_eq_false_iff] at hx
    simp only [Expr.eval, ih hx.2, h.arr a hx.1]
  | tab T i ih => intro hx; simp only [Expr.eval, ih hx]
  | bin op w a b iha ihb =>
    intro hx; simp only [Expr.hi, Bool.or_eq_false_iff] at hx
    simp only [Expr.eval, iha hx.1, ihb hx.2]
  | sel c a b ihc iha ihb =>
    intro hx; simp only [Expr.hi, Bool.or_eq_false_iff] at hx
    simp only [Expr.eval, ihc hx.1.1, iha hx.1.2, ihb hx.2]
  | low w e ih => intro hx; simp only [Expr.eval, ih hx]
  | fit w e ih => intro hx; simp only [Expr.eval, ih hx]

theorem given_some {p : Prop} [Decidable p] {x v : Nat} (h : given p x = some v) : p ∧ v = x := by
  unfold given at h; split at h <;> simp_all
theorem lim_le {w : W} (h : (w != .u64) = true) : 0 < w.lim ∧ w.lim ≤ 2 ^ 32 := by cases w <;> simp_all [W.lim]

theorem Expr.narrow_lt (s : St) : ∀ (e : Expr) {v : Nat}, e.narrow = true → e.eval s = some v → v < 2 ^ 32 := by
  intro e
  induction e with
  | lit n => intro v h e; cases e; exact Nat.blt_eq.mp h
  | var _ | len _ | get _ _ _ | tab _ _ _ => intro _ h; cases h
  | low w e _ =>
    intro v h hv; simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨x, _, rfl⟩ := hv
    have := lim_le h; have := Nat.mod_lt x this.1; omega
  | fit w e _ =>
    intro v h hv; simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, _, hx⟩ := hv
    have := lim_le h; have := given_some hx; omega
  | sel c a b _ iha ihb =>
    intro v h hv; simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, _, x, hx, y, hy, hv⟩ := hv
    simp only [Expr.narrow, Bool.and_eq_true] at h
    have := iha h.1 hx; have := ihb h.2 hy; rw [(given_some hv).2]; split <;> assumption
  | bin op w a b iha ihb =>
    intro v h hv; simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    have hb : ∀ (p : Prop) [Decidable p], some (bit p) = some v → v < 2 ^ 32 := fun p _ e => by
      cases e; have := bit_le (p := p); omega
    have hm : ∀ z, (w != .u64) = true → z % w.lim = v → v < 2 ^ 32 := fun z h e => by
      have := lim_le h; have := Nat.mod_lt z this.1; omega
    cases op <;> simp only [Expr.narrow, Bool.false_eq_true, Bool.or_eq_true] at h <;> simp only [Op.eval] at hv
    case add | mul | shl => have := lim_le h; have := given_some hv; omega
    case wadd | wsub | wmul => exact hm _ h (Option.some.inj hv)
    case wshl => exact hm _ h (given_some hv).2.symm
    case and =>
      cases hv
      rcases h with h | h
      · exact Nat.lt_of_le_of_lt Nat.and_le_left (iha h hx)
      · exact Nat.lt_of_le_of_lt Nat.and_le_right (ihb h hy)
    all_goals exact hb _ hv

theorem Low.upper (h : Low Γ s t) {e : Expr} (he : (e.narrow || !e.hi Γ) = true) :
    (e.eval s).getD 0 / 2 ^ 32 = (e.eval t).getD 0 / 2 ^ 32 := by
  have z : ∀ s, e.narrow = true → (e.eval s).getD 0 / 2 ^ 32 = 0 := fun s hn => by
    cases hv : e.eval s with
    | none => rfl
    | some v => exact Nat.div_eq_of_lt (e.narrow_lt s hn hv)
  rcases Bool.or_eq_true _ _ ▸ he with hn | hp
  · rw [z s hn, z t hn]
  · rw [h.eval e (by simpa using hp)]

theorem Op.leak_congr (op : Op) (w : W) {a a' b b' : Nat} (ha : op.first = true → a = a') (hb : op.second = true → b = b')
    (hw : op.wide w = true → a / 2 ^ 32 = a' / 2 ^ 32 ∧ b / 2 ^ 32 = b' / 2 ^ 32) : op.leak w a b = op.leak w a' b' := by
  cases op <;> simp_all [Op.leak, Op.first, Op.second, Op.wide] <;> split <;> simp_all

theorem Low.leak (h : Low Γ s t) : ∀ e : Expr, e.ok Γ = true → e.leak s = e.leak t := by
  intro e
  induction e with
  | lit n => intro _; rfl
  | var x => intro _; rfl
  | len a => intro _; rfl
  | get a i ih =>
    intro hx; simp only [Expr.ok, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [Expr.leak, ih hx.1, h.eval i hx.2]
  | tab T i ih =>
    intro hx; simp only [Expr.ok, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [Expr.leak, ih hx.1, h.eval i hx.2]
  | bin op w a b iha ihb =>
    intro hx; rw [Expr.ok, Bool.and_eq_true] at hx
    obtain ⟨hx, hw⟩ := hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at hx
    simp only [Expr.leak, iha hx.1.1.1, ihb hx.1.1.2]
    rw [op.leak_congr w (fun e => by rw [h.eval a (hx.1.2 e)]) (fun e => by rw [h.eval b (hx.2 e)]) fun e => by
      rw [e, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hw
      exact ⟨h.upper hw.1, h.upper hw.2⟩]
  | sel c a b ihc iha ihb =>
    intro hx; simp only [Expr.ok, Bool.and_eq_true] at hx
    simp only [Expr.leak, ihc hx.1.1, iha hx.1.2, ihb hx.2]
  | low w e ih => intro hx; simp only [Expr.leak, ih hx]
  | fit w e ih => intro hx; simp only [Expr.leak, ih hx]

theorem St.var_set (s : St) (x v y : Nat) : (s.set x v).var y = if x = y ∧ x < s.vars.size then v else s.var y := by
  simp only [St.var, St.set, rd, wr, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : x = y
  · subst h1
    by_cases h2 : x < s.vars.size
    · simp [h2]
    · simp [h2, Array.getElem?_eq_none (Nat.le_of_not_lt h2)]
  · simp [h1]

theorem St.arr_change (s : St) (a b : Nat) (f : Array Nat → Array Nat) :
    (s.change a f).arr b = if a = b ∧ a < s.arrs.size then f (s.arr b) else s.arr b := by
  simp only [St.arr, St.change, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a < s.arrs.size
    · simp [h2, Array.getElem?_eq_getElem h2]
    · simp [h2, Array.getElem?_eq_none (Nat.le_of_not_lt h2)]
  · simp [h1]

theorem Low.set (h : Low Γ s t) (x : Nat) {v w : Nat} (hv : Γ.var x = false → v = w) : Low Γ (s.set x v) (t.set x w) where
  nv := by simp [St.set, wr, h.nv]
  na := h.na
  sz := h.sz
  arr := h.arr
  var y hy := by
    rw [St.var_set, St.var_set, h.nv, h.var y hy]
    split
    · rename_i e; exact hv (e.1 ▸ hy)
    · rfl

theorem Low.change (h : Low Γ s t) (a : Nat) {f g : Array Nat → Array Nat} (hf : ∀ b, (f b).size = b.size)
    (hg : ∀ b, (g b).size = b.size) (hv : Γ.arr a = false → a < s.arrs.size → f (s.arr a) = g (t.arr a)) : Low Γ (s.change a f) (t.change a g) where
  nv := h.nv
  na := by simp [St.change, h.na]
  var := h.var
  sz b := by rw [St.arr_change, St.arr_change, h.na]; split <;> simp [hf, hg, h.sz]
  arr b hb := by
    rw [St.arr_change, St.arr_change, ← h.na]
    split
    · rename_i e; obtain ⟨rfl, e⟩ := e; exact hv hb e
    · exact h.arr b hb

theorem Low.write (h : Low Γ s t) (r : Region) {b b' : Array Nat} (hv : Γ.arr r.a = false → b = b') :
    Low Γ (s.write r b) (t.write r b') :=
  h.change r.a (fun _ => size_splice) (fun _ => size_splice) fun e _ => by rw [hv e, h.arr _ e]

/-- The whole array turns public. -/
theorem Low.publish (h : Low Γ s t) (r : Region) (b : Array Nat) :
    Low Γ (s.write r b) (t.write { r with off := 0 } ((s.write r b).arr r.a)) :=
  h.change r.a (fun _ => size_splice) (fun _ => size_splice) fun _ ha => by
    simp only [St.write, St.arr_change, ha, and_self, if_true]
    exact (splice_all (h.sz _).symm size_splice).symm

theorem Low.read (h : Low Γ s t) (r : Region) (hv : Γ.arr r.a = false) : s.read r = t.read r := by
  simp only [St.read, h.arr r.a hv]
theorem Low.read_size (h : Low Γ s t) (r : Region) : (s.read r).size = (t.read r).size := by
  simp only [St.read, slice, Array.size_extract, h.sz r.a]

/-- Lists of equal length that agree at the public places j, j + 1, ... -/
def SameLow {α : Type} (lev : Nat → Bool) (j : Nat) (l l' : List α) : Prop :=
  l.length = l'.length ∧ ∀ i, lev (j + i) = false → l[i]? = l'[i]?

theorem SameLow.nil {α : Type} (lev : Nat → Bool) (j : Nat) : SameLow lev j ([] : List α) [] := ⟨rfl, fun _ _ => rfl⟩
theorem SameLow.cons {α : Type} {lev : Nat → Bool} {j : Nat} {a a' : α} {l l' : List α} (ha : lev j = false → a = a')
    (h : SameLow lev (j + 1) l l') : SameLow lev j (a :: l) (a' :: l') := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  cases i with
  | zero => simp [ha hi]
  | succ i => simpa using h.2 i (by rwa [Nat.add_assoc, Nat.add_comm 1])
theorem SameLow.append {α : Type} {lev : Nat → Bool} {l l' : List α} (h : SameLow lev 0 l l') (r : List α) :
    SameLow lev 0 (l ++ r) (l' ++ r) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  simp only [List.getElem?_append, h.1, h.2 i hi]

theorem Low.frame (h : Head) {vs vs' : List Nat} {as as' : List (Array Nat)} (hv : SameLow Δ.var 0 vs vs')
    (ha : SameLow Δ.arr 0 as as') (hs : as.map (·.size) = as'.map (·.size)) : Low Δ (h.frame vs as) (h.frame vs' as') where
  nv := by simp [Head.frame, hv.1]
  na := by simp [Head.frame, ha.1]
  var x hx := by
    simp only [Head.frame, St.var, rd, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    rw [(hv.append _).2 x (by simpa using hx)]
  arr a hx := by
    simp only [Head.frame, St.arr, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    rw [(ha.append _).2 a (by simpa using hx)]
  sz a := by
    simp only [Head.frame, St.arr, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_append, ha.1]
    split
    · have := congrArg (·[a]?) hs
      simp only [List.getElem?_map] at this
      cases h1 : as[a]? <;> cases h2 : as'[a]? <;> simp_all
    · rfl

theorem Low.reads (h : Low Γ s t) : ∀ (j : Nat) (xs : List Slice) (rs : List Region), arrsIn Γ Δ j xs = true →
    rs.map (·.a) = xs.map (·.a) → SameLow Δ.arr j (rs.map s.read) (rs.map t.read)
  | j, [], [], _, _ => SameLow.nil _ _
  | _, [], _ :: _, _, e => by simp at e
  | _, _ :: _, [], _, e => by simp at e
  | j, x :: xs, r :: rs, hx, e => by
    simp only [arrsIn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hx
    simp only [List.map_cons, List.cons.injEq] at e
    refine SameLow.cons (fun hj => h.read r ?_) (h.reads (j + 1) xs rs hx.2 e.2)
    rcases hx.1.2 with h1 | h1
    · rw [e.1, h1]
    · rw [hj] at h1; cases h1

theorem Low.back {u v : St} (hu : Low Δ u v) : ∀ (j : Nat) (ps : List Arr) (xs : List Slice) (rs : List Region) {s t : St},
    Low Γ s t → arrsOut Γ Δ j ps xs = true → rs.map (·.a) = xs.map (·.a) → Low Γ (back u j ps rs s) (back v j ps rs t)
  | _, [], _, _, _, _, h, _, _ => by simpa [Lang.back] using h
  | _, _ :: _, _, [], _, _, h, _, _ => by simpa [Lang.back] using h
  | _, _ :: _, [], _ :: _, _, _, _, _, e => by simp at e
  | j, p :: ps, x :: xs, r :: rs, s, t, h, hx, e => by
    simp only [arrsOut, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hx
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [Lang.back]
    refine hu.back (j + 1) ps xs rs ?_ hx.2 e.2
    split
    · rename_i hp
      refine h.write r fun hr => hu.arr j ?_
      rcases hx.1 with (h1 | h1) | h1
      · rw [hp] at h1; cases h1
      · exact h1
      · rw [← e.1, hr] at h1; cases h1
    · exact h

theorem Low.parts (h : Low Γ s t) : ∀ (xs : List Slice) (rs : List Region), xs.all (!Γ.arr ·.a) = true →
    rs.map (·.a) = xs.map (·.a) → (rs.flatMap fun r => (s.read r).toList) = rs.flatMap fun r => (t.read r).toList
  | [], [], _, _ => rfl
  | [], _ :: _, _, e => by simp at e
  | _ :: _, [], _, e => by simp at e
  | x :: xs, r :: rs, hx, e => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [List.flatMap_cons, h.read r (e.1 ▸ hx.1), h.parts xs rs hx.2 e.2]

end Threshold.Lang
