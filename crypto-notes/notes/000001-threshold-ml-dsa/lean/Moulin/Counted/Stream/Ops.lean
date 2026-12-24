import Moulin.Counted.Stream.Code
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit
open Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit.Ab'
variable {L : Lent} {a g : ℕ} {X Y B : Ab'} {i j n p q s s' k k' r r' : ℕ} {o : Op} {x y : Shape} {v v' : Val}

theorem gt_op' (known : ∀ x y v v', X.Has x → Y.Has y → x.value = some v → y.value = some v' →
      B.Has (.known (o.run v v').1) ∧ (o.run v v').2 + 1 ≤ n)
    (wire : ∀ x y, X.Has x → Y.Has y → x.value = none ∨ y.value = none →
      ∃ z, wired a o x y = some z ∧ B.Has z.out ∧ ∀ d, z.pre + (z.back d).1 ≤ n) : Gt' L a g (.op o) (node X Y) B n := ⟨fun t p => by
  obtain ⟨h1, h2, c⟩ := node_parts p
  unfold lay
  split
  · exact absurd rfl (c _ _ _)
  · rename_i _ e e'
    exact gt_laid' (known _ _ _ _ h1 h2 e e').1 fun _ => (known _ _ _ _ h1 h2 e e').2
  · refine wire _ _ h1 h2 (by_contra fun n => ?_)
    obtain ⟨v, e1⟩ := Option.ne_none_iff_exists'.1 (not_or.1 n).1
    obtain ⟨v', e2⟩ := Option.ne_none_iff_exists'.1 (not_or.1 n).2
    exact ‹∀ x y, _ = some x → _ = some y → False› _ _ e1 e2⟩
theorem gt_rule' {w m N : ℕ} (F : ℕ → ℕ × Need × Need) (hu : B.Has (Shape.bits w)) (h : ∀ n ≤ w + 1, m + 1 + (F n).1 ≤ N) :
    ∃ z, laid (Shape.bits w) m (fun d => let n := d.cut (w + 1)
      if n ≤ 1 then (0, .none) else ((F n).1, .part 0 (F n).2.1 (F n).2.2)) = some z ∧ B.Has z.out ∧ ∀ d, z.pre + (z.back d).1 ≤ N :=
  gt_laid' hu fun d => by have := h _ (d.cut_le' (w + 1)); dsimp only; split <;> omega
theorem value_width' (e : x.value = some v) : x.width = v.nat.size := by cases x <;> cases e <;> rfl
theorem op_two' (o : Op) (v v' : Val) : Gt' L a g (.op o) (node (kn v) (kn v')) (kn (o.run v v').1) ((o.run v v').2 + 1) :=
  gt_op' (fun _ _ _ _ h h' e e' => by subst h h'; cases e; cases e'; exact ⟨rfl, le_rfl⟩) fun _ _ h h' e => by
    subst h h'; rcases e with e | e <;> cases e
instance gt_add₂ : Gt' L a g (.op .add) (node (kn (num i)) (kn (num j))) (kn (num (i + j))) (i.size + j.size + 2) := op_two' .add _ _
instance gt_sub₂ : Gt' L a g (.op .sub) (node (kn (num i)) (kn (num j))) (kn (num (i - j))) (i.size + j.size + 2) := op_two' .sub _ _
instance gt_low₂ : Gt' L a g (.op .low) (node (kn (num i)) (kn (num j))) (kn (num (i % 2 ^ j))) (i.size + j.size + 2) := op_two' .low _ _
class Apart (b : Bool) : Prop where out : b = false
instance (priority := 1100) gt_eq_same {v : Val} : Gt' L a g (.op .eq) (node (kn v) (kn v)) (kn (num 1)) (v.size + v.size + 1) := by
  simpa [Op.run] using op_two' (L := L) (a := a) (g := g) .eq v v
instance gt_eq₂ [h : Apart (Nat.beq i j)] : Gt' L a g (.op .eq) (node (kn (num i)) (kn (num j))) (kn (num 0)) (i.size + j.size + 3) := by
  have : i ≠ j := Nat.ne_of_beq_eq_false h.out
  have e := op_two' (L := L) (a := a) (g := g) .eq (num i) (num j)
  simp only [Op.run, num.injEq, this, if_false, Val.size] at e
  exact e.le (by omega)
theorem Wid'.of [h : Wid' X p s] (c : X.Has x) : x.width ≤ p ∧ ∀ v, x.value = some v → v.nat.size ≤ s ∧ v.nat.size ≤ p :=
  ⟨c.width.trans h.out.1, fun v e => ⟨(c.lit e).trans h.out.2, value_width' e ▸ c.width.trans h.out.1⟩⟩
theorem sum_size' {m m' : ℕ} (h : m.size ≤ i) (h' : m'.size ≤ j) : (m + m').size ≤ max i j + 1 := Nat.size_le.2 (by
  have := (Nat.size_le.1 h).trans_le (Nat.pow_le_pow_right two_pos (le_max_left i j))
  have := (Nat.size_le.1 h').trans_le (Nat.pow_le_pow_right two_pos (le_max_right i j))
  rw [pow_succ]; omega)
theorem shl_size' {m e : ℕ} (h : m.size ≤ i) (h' : e ≤ j) : (m * 2 ^ e).size ≤ i + j := Nat.size_le.2 (by
  rw [pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.size_le.1 h) (Nat.two_pow_pos _)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h')))
theorem shr_size' {m : ℕ} (h : m.size ≤ i) : (m / 2 ^ j).size ≤ i - j := Nat.size_le.2 (by
  refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ((Nat.size_le.1 h).trans_le ?_)
  rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
theorem low_size' {m : ℕ} (h : m.size ≤ i) : (m % 2 ^ j).size ≤ min i j :=
  le_min ((Nat.size_le_size (Nat.mod_le ..)).trans h) (Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _)))
theorem less_size' {m m' : ℕ} (e : m' ≤ m) (h : m.size ≤ i) : m'.size ≤ i := (Nat.size_le_size e).trans h
theorem size_self' (m : ℕ) : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
theorem gt_eager' [hx : Wid' X p s] [hy : Wid' Y q s'] {w c : ℕ → ℕ → ℕ} {W S N : ℕ}
    (e : ∀ x y, wired a o x y = laid (Shape.bits (w x.width y.width)) (0 + (x.width + y.width + w x.width y.width) / 2 ^ 64) fun d =>
      let n := d.cut (w x.width y.width + 1)
      if n ≤ 1 then (0, .none) else (c x.width y.width, .part 0 (.low (x.width + 1)) (.low (y.width + 1))))
    (known : ∀ v v' : Val, v.nat.size ≤ s → v.nat.size ≤ p → v'.nat.size ≤ s' → v'.nat.size ≤ q →
      ∃ m, (o.run v v').1 = num m ∧ m.size ≤ S ∧ m.size ≤ W ∧ (o.run v v').2 + 1 ≤ N)
    (wire : ∀ p' ≤ p, ∀ q' ≤ q, w p' q' ≤ W ∧ (p' + q' + w p' q') / 2 ^ 64 + 1 + c p' q' ≤ N) : Gt' L a g (.op o) (node X Y) (Ab'.nat W S) N :=
  gt_op' (fun x y v v' h h' e e' => by
      obtain ⟨m, h1, h2, h3, h4⟩ := known v v' ((Wid'.of h).2 v e).1 ((Wid'.of h).2 v e).2 ((Wid'.of h').2 v' e').1 ((Wid'.of h').2 v' e').2
      exact ⟨h1 ▸ ⟨h2, h3⟩, h4⟩) fun x y h h' _ => by
    have := wire _ (Wid'.of h).1 _ (Wid'.of h').1
    rw [e]; exact gt_rule' (fun _ => (c x.width y.width, .low (x.width + 1), .low (y.width + 1))) (nat_bits this.1) fun _ _ => by omega
theorem wired_add (hu : B.Has (Shape.bits (max x.width y.width + 1))) (h : (x.width + y.width + (max x.width y.width + 1)) / 2 ^ 64 + 1 + x.width + y.width ≤ n) :
    ∃ z, wired a .add x y = some z ∧ B.Has z.out ∧ ∀ d, z.pre + (z.back d).1 ≤ n := by
  unfold wired
  cases y.value <;> exact gt_rule' (fun n => (min n x.width + min n y.width, .low n, .low n)) hu fun _ _ => by dsimp only; omega
theorem wired_sub' (x y : Shape) : wired a .sub x y = laid (Shape.bits x.width) (0 + (x.width + y.width + x.width) / 2 ^ 64) fun d =>
    let n := d.cut (x.width + 1)
    if n ≤ 1 then (0, .none) else (x.width + y.width, .part 0 (.low (x.width + 1)) (.low (y.width + 1))) := by
  unfold wired; cases y.value <;> rfl
section
variable [hx : Wid' X p s] [hy : Wid' Y q s']
instance (priority := 600) gt_add : Gt' L a g (.op .add) (node X Y) (Ab'.nat (max p q + 1) (max s s' + 1))
    (p + q + s + s' + 2 + (2 * p + 2 * q + 1) / 2 ^ 64) :=
  gt_op' (fun x y v v' h h' e e' => by
      have b := (Wid'.of h).2 v e; have b' := (Wid'.of h').2 v' e'
      exact ⟨⟨sum_size' b.1 b'.1, sum_size' b.2 b'.2⟩, by simp only [Op.run]; omega⟩) fun x y h h' _ => by
    have := (Wid'.of h).1; have := (Wid'.of h').1
    exact wired_add (nat_bits (by omega)) (by omega)
instance (priority := 600) gt_sub' : Gt' L a g (.op .sub) (node X Y) (Ab'.nat p s) (p + q + s + s' + 2 + (2 * p + q) / 2 ^ 64) :=
  gt_eager' (w := fun i _ => i) (c := (· + ·)) wired_sub'
    (fun _ _ h1 h2 h3 h4 => ⟨_, rfl, less_size' (Nat.sub_le ..) h1, less_size' (Nat.sub_le ..) h2, by simp only [Op.run]; omega⟩)
    fun _ _ _ _ => by omega
instance (priority := 600) gt_bits' : Gt' L a g (.op .bits) (node X Y) (Ab'.nat p.size s.size) (p + q + s + s' + 2 + (2 * p + q) / 2 ^ 64) :=
  gt_eager' (w := fun i _ => i.size) (c := (· + ·)) (fun x y => by unfold wired; cases y.value <;> rfl)
    (fun _ _ h1 h2 h3 h4 => ⟨_, rfl, Nat.size_le_size h1, Nat.size_le_size h2, by simp only [Op.run]; omega⟩)
    fun i h _ _ => by have := size_self' i; exact ⟨Nat.size_le_size h, by omega⟩
instance (priority := 600) gt_eq' [t : Txt' X k] [t' : Txt' Y k'] [u : Wire' X r] [u' : Wire' Y r'] : Gt' L a g (.op .eq) (node X Y) (Ab'.nat 1 1)
    (k + k' + r + r' + 2 + (p + q + 1) / 2 ^ 64) :=
  gt_op' (fun x y v v' h h' e e' => by
      have := (h.known_size e).trans t.out; have := (h'.known_size e').trans t'.out
      exact ⟨by simp only [Op.run]; split <;> exact ⟨by decide, by decide⟩, by simp only [Op.run]; omega⟩) fun x y h h' _ => by
    have := (Wid'.of h).1; have := (Wid'.of h').1; have := h.whole; have := h'.whole
    have := t.out; have := t'.out; have := u.out; have := u'.out
    unfold wired
    cases y.value <;> exact gt_rule' (fun _ => (x.whole + y.whole, .all, .all)) (nat_bits le_rfl) fun _ _ => by dsimp only; omega
end
section
variable {w N : ℕ}
theorem wired_shl' (e : y.value = some v) (hu : B.Has (Shape.bits (x.width + v.nat)))
    (h : y.width + (x.width + y.width + (x.width + v.nat)) / 2 ^ 64 + 1 ≤ N) :
    ∃ z, wired a .shl x y = some z ∧ B.Has z.out ∧ ∀ d, z.pre + (z.back d).1 ≤ N := by
  unfold wired; rw [e]; exact gt_rule' (fun n => (0, .low (n - v.nat), .none)) hu fun _ _ => h
theorem wired_shr' (e : y.value = some v) (hu : B.Has (Shape.bits (x.width - v.nat)))
    (h : y.width + (x.width + y.width + (x.width - v.nat)) / 2 ^ 64 + 1 ≤ N) :
    ∃ z, wired a .shr x y = some z ∧ B.Has z.out ∧ ∀ d, z.pre + (z.back d).1 ≤ N := by
  unfold wired; rw [e]; exact gt_rule' (fun n => (0, .low (n + v.nat), .none)) hu fun _ _ => h
theorem wired_low' (e : y.value = some v) (hu : B.Has (Shape.bits (min x.width v.nat)))
    (h : y.width + (x.width + y.width + min x.width v.nat) / 2 ^ 64 + 1 ≤ N) :
    ∃ z, wired a .low x y = some z ∧ B.Has z.out ∧ ∀ d, z.pre + (z.back d).1 ≤ N := by
  unfold wired; rw [e]; exact gt_rule' (fun n => (0, .low n, .none)) hu fun _ _ => h
end
section
variable [hx : Wid' X p s] [hy : Wid' Y q s']
theorem gt_cutBy' (o : Op) (ho : o = .shr ∨ o = .low) : Gt' L a g (.op o) (node X Y) (Ab'.nat p s)
    (p * (q + 1) + q + s + s' + 2 + (2 * p + q) / 2 ^ 64) :=
  gt_op' (fun x y v v' h h' e e' => by
      have b := (Wid'.of h).2 v e; have b' := (Wid'.of h').2 v' e'
      rcases ho with rfl | rfl
      · exact ⟨⟨less_size' (Nat.div_le_self ..) b.1, less_size' (Nat.div_le_self ..) b.2⟩, by simp only [Op.run]; omega⟩
      · exact ⟨⟨less_size' (Nat.mod_le ..) b.1, less_size' (Nat.mod_le ..) b.2⟩, by simp only [Op.run]; omega⟩) fun x y h h' _ => by
    have u := (Wid'.of h).1; have w := (Wid'.of h').1
    have := Nat.mul_le_mul u (Nat.succ_le_succ w)
    simp only [Nat.succ_eq_add_one] at this
    cases e : y.value with
    | some v => rcases ho with rfl | rfl; exacts [wired_shr' e (nat_bits (by omega)) (by omega), wired_low' e (nat_bits (by omega)) (by omega)]
    | none =>
      rcases ho with rfl | rfl <;> unfold wired <;> rw [e] <;>
        exact gt_rule' (fun _ => (x.width * (y.width + 1), .low (x.width + 1), .low (y.width + 1))) (nat_bits u) fun _ _ => by dsimp only; omega
instance (priority := 600) gt_shr' : Gt' L a g (.op .shr) (node X Y) (Ab'.nat p s) (p * (q + 1) + q + s + s' + 2 + (2 * p + q) / 2 ^ 64) :=
  gt_cutBy' _ (.inl rfl)
end
theorem gt_by' {N : ℕ} (known : ∀ x v, X.Has x → x.value = some v → B.Has (.known (o.run v (num i)).1) ∧ (o.run v (num i)).2 + 1 ≤ N)
    (wire : ∀ x, X.Has x → ∃ z, wired a o x (.known (num i)) = some z ∧ B.Has z.out ∧ ∀ d, z.pre + (z.back d).1 ≤ N) :
    Gt' L a g (.op o) (node X (kn (num i))) B N :=
  gt_op' (fun x y v v' h h' e e' => by subst h'; cases e'; exact known x v h e) fun x y h h' _ => by subst h'; exact wire x h
section
variable [hx : Wid' X p s]
instance (priority := 700) gt_shrBy' : Gt' L a g (.op .shr) (node X (kn (num i))) (Ab'.nat (p - i) (s - i)) (s + i.size + 2 + (2 * p + i.size) / 2 ^ 64) :=
  gt_by' (fun x v h e => have b := (Wid'.of h).2 v e
      ⟨⟨shr_size' b.1, shr_size' b.2⟩, by simp only [Op.run, Val.nat] at *; omega⟩) fun x h => by
    have := (Wid'.of h).1
    exact wired_shr' rfl (nat_bits (by simp only [Val.nat]; omega)) (by rw [show (Shape.known (num i)).width = i.size from rfl]; simp only [Val.nat]; omega)
instance (priority := 700) gt_lowBy' : Gt' L a g (.op .low) (node X (kn (num i))) (Ab'.nat (min p i) (min s i))
    (s + i.size + 2 + (2 * p + i.size) / 2 ^ 64) :=
  gt_by' (fun x v h e => have b := (Wid'.of h).2 v e
      ⟨⟨low_size' b.1, low_size' b.2⟩, by simp only [Op.run, Val.nat] at *; omega⟩) fun x h => by
    have := (Wid'.of h).1
    exact wired_low' rfl (nat_bits (by simp only [Val.nat]; omega)) (by rw [show (Shape.known (num i)).width = i.size from rfl]; simp only [Val.nat]; omega)
include hx in
theorem gt_dead (h : p ≤ i) : Gt' L a g (.op .shr) (node X (kn (num i))) (kn (num 0)) (min s p + i.size + 2 + (2 * p + i.size) / 2 ^ 64) :=
  gt_by' (fun x v c e => have b := (Wid'.of c).2 v e
      ⟨congrArg (fun m => Shape.known (num m)) (Nat.size_eq_zero.1 (Nat.le_zero.1 ((shr_size' b.2).trans (by simp only [Val.nat]; omega)))),
        by simp only [Op.run, Val.nat] at *; omega⟩) fun x c => by
    have := (Wid'.of c).1
    exact wired_shr' rfl (by rw [show x.width - (num i).nat = 0 by simp only [Val.nat]; omega]; rfl) (by rw [show (Shape.known (num i)).width = i.size from rfl]; simp only [Val.nat]; omega)
end
theorem reg_facts' (h : (reg p).Has x) : x.value = none ∧ 1 ≤ x.width ∧ x.width ≤ p := by obtain ⟨_, h, h', rfl⟩ := h; exact ⟨rfl, h, h'⟩
theorem no_value {P : Prop} (h : (reg p).Has x) (e : x.value = some v) : P := by rw [(reg_facts' h).1] at e; cases e
instance (priority := 800) gt_shlReg : Gt' L a g (.op .shl) (node (reg p) (kn (num i))) (reg (p + i)) (i.size + 2 + (2 * p + 2 * i) / 2 ^ 64) :=
  gt_by' (fun x v h e => no_value h e) fun x h => by
    have := reg_facts' h; have := size_self' i
    exact wired_shl' rfl (reg_bits (by omega) (by simp only [Val.nat]; omega)) (by rw [show (Shape.known (num i)).width = i.size from rfl]; simp only [Val.nat]; omega)
instance (priority := 800) gt_shrReg : Gt' L a g (.op .shr) (node (reg p) (kn (num i))) (Ab'.nat (p - i) 0) (i.size + 2 + (2 * p + i.size) / 2 ^ 64) :=
  gt_by' (fun x v h e => no_value h e) fun x h => by
    have := reg_facts' h
    exact wired_shr' rfl (nat_bits (by simp only [Val.nat]; omega)) (by rw [show (Shape.known (num i)).width = i.size from rfl]; simp only [Val.nat]; omega)
instance (priority := 800) gt_lowReg [e : NeZero i] : Gt' L a g (.op .low) (node (reg p) (kn (num i))) (reg (min p i))
    (i.size + 2 + (2 * p + i.size) / 2 ^ 64) :=
  gt_by' (fun x v h e => no_value h e) fun x h => by
    have := reg_facts' h; have := e.pos
    exact wired_low' rfl (reg_bits (by simp only [Val.nat]; omega) (by simp only [Val.nat]; omega)) (by rw [show (Shape.known (num i)).width = i.size from rfl]; simp only [Val.nat]; omega)
instance (priority := 800) gt_addReg [Wid' Y q s'] : Gt' L a g (.op .add) (node (reg p) Y) (reg (max p q + 1)) (p + q + 2 + (2 * p + 2 * q + 1) / 2 ^ 64) :=
  gt_op' (fun x y v v' h _ e _ => no_value h e) fun x y h h' _ => by
    have := reg_facts' h; have := (Wid'.of h').1
    exact wired_add (reg_bits (by omega) (by omega)) (by omega)
instance (priority := 790) gt_addReg' [Wid' Y q s'] : Gt' L a g (.op .add) (node Y (reg p)) (reg (max q p + 1)) (q + p + 2 + (2 * p + 2 * q + 1) / 2 ^ 64) :=
  gt_op' (fun x y v v' _ h _ e => no_value h e) fun x y h' h _ => by
    have := reg_facts' h; have := (Wid'.of h').1
    exact wired_add (reg_bits (by omega) (by omega)) (by omega)
instance (priority := 800) gt_subReg [Wid' Y q s'] : Gt' L a g (.op .sub) (node (reg p) Y) (reg p) (p + q + 2 + (2 * p + q) / 2 ^ 64) :=
  gt_op' (fun x y v v' h _ e _ => no_value h e) fun x y h h' _ => by
    have := reg_facts' h; have := (Wid'.of h').1
    rw [wired_sub']
    exact gt_rule' (fun _ => (x.width + y.width, .low (x.width + 1), .low (y.width + 1))) (reg_bits (by omega) (by omega)) fun _ _ => by dsimp only; omega
end Cost.Circuit
