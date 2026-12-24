import Small.WalkMem
/-! Moves, and instructions without code. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {E E' : Num} {s s' : Ir.St} {m : State}

theorem guard_eq {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  unfold guard; split <;> simp [*]
theorem ite_some {α : Type} {p : Prop} [Decidable p] {a b : α} : (if p then some a else none) = some b ↔ p ∧ a = b := by
  split <;> simp [*]
theorem low_fits {d y : Nat} (h : y < 2 ^ 64) : y < 2 ^ (if d < 32 then 64 else 128) := by split <;> omega
theorem mod_lt64 {n y : Nat} (h : n ≤ 8) : y % 2 ^ (8 * n) < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
theorem Scope.Ok.wide (ok : x.Ok) {d y : Nat} (hd : x.F.okd d true = true) (h : y < 2 ^ 128) : y < 2 ^ (if d < 32 then 64 else 128) := by
  rw [if_neg (Nat.not_lt.2 ((ok.okd hd).2.2.2.2.2.1 rfl))]; exact h
theorem lanes_xor (w k a : Nat) : lanes (Alu.xor.eval w) w k a a = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [lanes, ih]; simp [Alu.eval]
theorem reg_lt (h : Sized m) {r : Nat} (k : r < 32) : m.reg r < 2 ^ 64 := by have := h.2 r; rwa [if_pos k] at this
theorem free_sound (ok : x.Ok) (h : Inv x E s m) {pc : Nat} (ip : m.ip = x.c.P.code + pc) {o : Mop} {offs : List Nat}
    (e : E.free x.F pc o = some (E', offs)) (f : Option (Nat × Nat)) :
    ∃ m', o.run x.c.rights m f = some (m', offs.map (x.fp + ·)) ∧ Inv x E' s m' ∧ m'.ip = m.ip := by
  obtain ⟨b, val, v⟩ := h
  have wk := ok.work
  have fr := ok.frame
  have put : ∀ {d w k y}, x.F.okd d w = true → E.Has k → (k ≠ 0 → y = x.den val k) → y < 2 ^ (if d < 32 then 64 else 128) →
      Inv x (E.setB d k) s (m.set d y) :=
    fun hd hk hy hl => ⟨b.set ok hd hl, val, v.setB b.regs.1.1 (ok.okd hd).2.2.2.2.1 hk hy⟩
  have lit : ∀ {d w y}, x.F.okd d w = true → y < 2 ^ 64 → Inv x (E.setB d (4 * y + 1)) s (m.set d y) := fun hd hy =>
    put hd (has_tag (by omega) (by omega)) (fun _ => (x.den_lit val _).symm) (low_fits hy)
  unfold Num.free at e
  split at e
  · split at e <;> cases e
    rename_i k
    exact ⟨_, rfl, lit k.1 (mod_lt64 k.2), rfl⟩
  · split at e <;> cases e
    rename_i n d r k
    have sz := b.regs.1.2 r
    rcases k with ⟨k1, rfl, k3⟩ | ⟨rfl, k3⟩
    · replace sz : m.reg r < 2 ^ 64 := by
        rcases k1 with k1 | k1
        · rwa [if_pos k1] at sz
        · simp only [Num.stored, List.any_eq_true, List.mem_range'_1, same, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at k1
          obtain ⟨l, ⟨h1, -⟩, h2, h3⟩ := k1
          have h3 : E.reg x.F r ≠ 0 := fun h => by rw [h] at h3; cases h3
          have g := (v.loc l (h2 ▸ h3)).1
          rw [Scope.loc, if_neg (by omega), h2, ← v.reg b h3] at g
          exact g ▸ load_lt
      obtain ⟨w, k3⟩ : ∃ w, x.F.okd d w = true := k3.elim (⟨_, ·⟩) (⟨_, ·⟩)
      exact ⟨_, rfl, put k3 v.has_reg (fun g => by rw [← v.reg b g]; exact Nat.mod_eq_of_lt sz) (low_fits (mod_lt64 (Nat.le_refl _))), rfl⟩
    · have g : m.reg r < 2 ^ (8 * 16) := by split at sz <;> omega
      exact ⟨_, rfl, put k3 v.has_reg (fun j => by rw [← v.reg b j]; exact Nat.mod_eq_of_lt g) (ok.wide k3 (Nat.mod_lt _ (by decide))), rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq] at e
    obtain ⟨l, hl, _, ⟨rfl, k⟩, e⟩ := e
    cases e
    rename_i d _ _
    obtain ⟨a1, a2, a3, -, a5⟩ := v.slot ok b hl
    obtain ⟨w, k⟩ : ∃ w, x.F.okd d w = true := k.elim (⟨_, ·⟩) (⟨_, ·⟩)
    refine ⟨_, by simp only [Mop.run, Src.val, a1, inside_right (a2 ▸ a5), if_true]; rfl, put k (v.hasB l) (fun g => ?_) (low_fits load_lt), rfl⟩
    rw [← (v.loc l g).1, Scope.loc, if_neg (by omega), a2]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq] at e
    obtain ⟨l, hl, _, ⟨rfl, k⟩, e⟩ := e
    cases e
    obtain ⟨a1, a2, a3, a4, a5⟩ := v.slot ok b hl
    have sz := reg_lt b.regs.1 k
    exact ⟨_, by simp only [Mop.run, a1, ← a2, a5, if_true]; rw [a2]; rfl,
      ⟨b.spill ok a3 a4, val, v.spill b ok a3 a4 v.has_reg (v.reg b) sz⟩, rfl⟩
  · dsimp only at e
    split at e <;> cases e
    rename_i d _ _ k
    have g := v.reg b (r := d) (by omega)
    rw [Scope.den, if_pos k.2.1] at g
    exact ⟨_, by simp only [Mop.run, g]; rfl, lit k.1 k.2.2, rfl⟩
  · dsimp only at e
    split at e <;> cases e
    rename_i d a k
    have t := tagged_iff.1 k.2.1
    have g := v.reg b (r := a.base) (by omega)
    have u : x.den val (E.reg x.F a.base) + a.disp < 2 ^ 64 := by unfold Scope.den; (repeat' split) <;> omega
    have p : a.at m = x.den val (E.reg x.F a.base + 4 * a.disp) := by
      rw [x.den_add val t, Adr.at, k.2.2.1, g]; simp only [Option.elim, Nat.zero_shiftLeft]; omega
    exact ⟨_, rfl, put k.1 (has_tag (by omega) (by omega)) (fun _ => p) (low_fits (Nat.mod_lt _ (by decide))), rfl⟩
  · split at e <;> cases e
    rename_i k
    refine ⟨_, rfl, put k.1 (has_tag (by omega) (by omega)) (fun _ => ?_) (low_fits (Nat.mod_lt _ (by decide))), rfl⟩
    rw [Scope.den, if_neg (by omega), if_neg (by omega), if_pos (by omega), ip]; omega
  · split at e <;> cases e
    rename_i k
    obtain ⟨k1, rfl, k3⟩ := k
    refine ⟨_, ?_, (lit k1 (y := 0) (by decide)).ip m.ip none, rfl⟩
    rcases k3 with rfl | rfl <;> simp [Mop.run, Src.val, Alu.eval, Alu.leak, State.set]
  · split at e <;> cases e
    rename_i k
    obtain ⟨k1, rfl⟩ := k
    exact ⟨_, by simp only [Mop.run, lanes_xor]; rfl, lit k1 (y := 0) (by decide), rfl⟩
  · cases e
theorem moves_chain {F : Fr} {c : Call} {m0 : Array Nat} {k pc pc' : Nat} {l l' : List (Mop × Nat)} {f : Frag} (hc : Chain c m0 pc l)
    (e : moves F k E pc l = some (E', pc', l', f)) : Chain c m0 pc' l' := by
  induction k generalizing E pc l f with
  | zero => cases e; exact hc
  | succ k ih =>
    match l, hc with
    | [], _ => cases e
    | (o, n) :: l, hc =>
      simp only [moves, force_eq, now_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨E1, w⟩, -, ⟨E2, q, l2, f2⟩, e2, e3⟩ := e
      cases e3; exact ih hc.2 e2
theorem moves_sim (ok : x.Ok) {k pc pc' H : Nat} {l l' : List (Mop × Nat)} {f : Frag} (hc : Chain x.c x.m0 pc l) (h : At x E pc s m)
    (e : moves x.F k E pc l = some (E', pc', l', f)) : Sim x m k [] f false s ⟨some E', pc', l', H⟩ := by
  induction k generalizing E pc l f m with
  | zero => cases e; exact .nil rfl h
  | succ k ih =>
    match l, hc with
    | [], _ => cases e
    | (o, n) :: l, hc =>
      simp only [moves, force_eq, now_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨E1, w⟩, e1, ⟨E2, q, l2, f2⟩, e2, e3⟩ := e
      cases e3
      obtain ⟨m', a, b, c⟩ := free_sound ok (h.1.ip _ m.flag) (pc := pc + n) rfl e1 m.flag
      exact (Sim.before (ls := [_]) (hc.1.go ok h.1.1 h.2 a b.1) (fun _ _ => .put_one _ _) (ih hc.2 ⟨b, c⟩ e2)).mono (by omega)
theorem pre_eq {F : Fr} {p q : Pos} {rest : Bool → Num → Pos → Step} {g : Frag} {c : Nat} (e : p.pre F E rest = some (q, g, c)) :
    ∃ k b E1 pc l H f g' c', moves F k E p.pc p.L = some (E1, pc, l, f) ∧ rest b E1 ⟨some E1, pc, l, H⟩ = some (q, g', c') ∧
      g = f.seq g' ∧ c = k + c' := by
  simp only [Pos.pre, Pos.hint, force_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨E1, pc, l, f⟩, e1, ⟨q', g', c'⟩, e2, e3⟩ := e
  cases e3
  exact ⟨_, _, E1, pc, l, _, f, g', c', e1, e2, rfl, rfl⟩
theorem pre_chain {F : Fr} {c : Call} {m0 : Array Nat} {p q : Pos} {rest : Bool → Num → Pos → Step} {g : Frag} {k : Nat}
    (hc : Chain c m0 p.pc p.L) (e : p.pre F E rest = some (q, g, k))
    (h : ∀ b E1 p1 g' k', Chain c m0 p1.pc p1.L → rest b E1 p1 = some (q, g', k') → Chain c m0 q.pc q.L) : Chain c m0 q.pc q.L := by
  obtain ⟨_, b, E1, pc, l, H, f, g', c', e1, e2, -⟩ := pre_eq e
  exact h b E1 _ g' c' (moves_chain hc e1) e2
/-- Moves, then the rest. -/
theorem pre_sim (ok : x.Ok) {p q : Pos} {rest : Bool → Num → Pos → Step} {g : Frag} {c : Nat} {t : Events} {b : Bool}
    (hc : Chain x.c x.m0 p.pc p.L) (h : At x E p.pc s m) (e : p.pre x.F E rest = some (q, g, c))
    (k : ∀ b1 E1 p1 m1 g' c', Chain x.c x.m0 p1.pc p1.L → p1.E = some E1 → At x E1 p1.pc s m1 → rest b1 E1 p1 = some (q, g', c') →
      Sim x m1 c' t g' b s' q) : Sim x m c t g b s' q := by
  obtain ⟨n, b1, E1, pc, l, H, f, g', c', e1, e2, rfl, rfl⟩ := pre_eq e
  exact (moves_sim ok (H := H) hc h e1).seq fun E2 m1 a1 a2 => by
    cases a1; exact k b1 E1 _ m1 g' c' (moves_chain hc e1) rfl a2 e2
theorem tail_chain {F : Fr} {c : Call} {m0 : Array Nat} {p q : Pos} {g : Frag} {k : Nat} (hc : Chain c m0 p.pc p.L)
    (e : p.tail F = some (q, g, k)) : Chain c m0 q.pc q.L := by
  unfold Pos.tail at e
  split at e
  · exact pre_chain hc e fun _ _ _ _ _ a b => by cases b; exact a
  · cases e; exact hc
theorem tail_sim (ok : x.Ok) {p q : Pos} {g : Frag} {c : Nat} (hc : Chain x.c x.m0 p.pc p.L) (hE : p.E = some E) (h : At x E p.pc s m)
    (e : p.tail x.F = some (q, g, c)) : Sim x m c [] g false s q := by
  unfold Pos.tail at e
  rw [hE] at e
  exact pre_sim ok hc h e fun _ _ _ _ _ _ _ a b d => by cases d; exact .nil a b

theorem Alu.eval_lt (op : Alu) {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : op.eval w a b < 2 ^ w := by
  have p := Nat.two_pow_pos w
  cases op <;> simp only [Alu.eval]
  case and => exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  case or => exact Nat.or_lt_two_pow ha hb
  case xor => exact Nat.xor_lt_two_pow ha hb
  case shr => exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ha
  case rol => exact Nat.or_lt_two_pow (Nat.mod_lt _ p) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ha)
  case mulh => exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
  case div => exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  all_goals exact Nat.mod_lt _ p
/-- An instruction without code. -/
theorem fold_sound (h : Inv x E s m) {i : Ins} {d : Nat} {ws : List Nat} (hd : i.dst = some d)
    (e : i.run x.c.P.code x.fp s = some (s', ws)) : Inv x (E.setA d (E.fold i)) s' m := by
  obtain ⟨b, val, v⟩ := h
  have fin : ∀ {y}, E.Has (E.fold i) → (E.fold i ≠ 0 → y = x.den val (E.fold i)) → Inv x (E.setA d (E.fold i)) (s.set d y) m :=
    fun p q => ⟨b.var _ _, val, v.setA p q⟩
  have none : ∀ {y}, E.fold i = 0 → Inv x (E.setA d (E.fold i)) (s.set d y) m := fun p =>
    fin (p ▸ v.has_zero) fun q => absurd p q
  have cst : ∀ {k}, k % 4 = 1 → x.den val k = k / 4 := fun p => by rw [Scope.den, if_pos p]
  cases i with
  | mov _ a => cases hd; cases e; exact fin v.has_opd v.opd
  | tab _ off =>
    cases hd; cases e
    by_cases g : off < 2 ^ 32
    · have p : E.fold (.tab d off) = 4 * off + 3 := if_pos g
      refine fin (p ▸ has_tag (by omega) (by omega)) fun _ => ?_
      rw [p, Scope.den, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · exact none (if_neg g)
  | lea _ r =>
    cases hd
    simp only [Ins.run] at e
    split at e <;> cases e
    have base : r.base.elim 2 (fget E.A) ≠ 0 → r.base.elim x.fp s.var = x.den val (r.base.elim 2 (fget E.A)) := by
      cases r.base with
      | none => exact fun _ => (x.den_two val).symm
      | some z => exact v.var z
    have has : E.Has (r.base.elim 2 (fget E.A)) := by
      cases r.base with
      | none => exact has_tag (k := 2) (by decide) (by decide)
      | some z => exact v.hasA z
    by_cases g : r.index = .none ∧ r.disp = 0
    · have p : E.fold (.lea d r) = r.base.elim 2 (fget E.A) := if_pos g
      refine fin (p ▸ has) fun q => ?_
      rw [p] at q ⊢; rw [Ref.at, g.1, g.2, base q]; simp
    · by_cases g' : r.index = .none ∧ tagged (r.base.elim 2 (fget E.A)) = true ∧ r.base.elim 2 (fget E.A) / 4 + r.disp < 2 ^ 32
      · have p : E.fold (.lea d r) = r.base.elim 2 (fget E.A) + 4 * r.disp := (if_neg g).trans (if_pos g')
        have t := tagged_iff.1 g'.2.1
        refine fin (p ▸ has_tag (by omega) (by omega)) fun _ => ?_
        rw [p, x.den_add val t, Ref.at, g'.1, base (by omega)]; simp
      · exact none ((if_neg g).trans (if_neg g'))
  | alu op w _ a c =>
    cases hd
    simp only [Ins.run] at e
    split at e <;> cases e
    by_cases g : E.opd a % 4 = 1 ∧ E.opd c % 4 = 1 ∧ w ≤ 64
    · have p : E.fold (.alu op w d a c) = 4 * op.eval w (E.opd a / 4 % 2 ^ w) (E.opd c / 4 % 2 ^ w) + 1 := if_pos g
      have l := op.eval_lt (Nat.mod_lt (E.opd a / 4) (Nat.two_pow_pos w)) (Nat.mod_lt (E.opd c / 4) (Nat.two_pow_pos w))
      have l' : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) g.2.2
      refine fin (p ▸ has_tag (by omega) (by omega)) fun _ => ?_
      rw [p, x.den_lit, v.opd (o := a) (by omega), v.opd (o := c) (by omega), cst g.1, cst g.2.1]
    · exact none (if_neg g)
  | low n _ a =>
    cases hd; cases e
    by_cases g : fget E.A a % 4 = 1
    · have p : E.fold (.low n d a) = 4 * (fget E.A a / 4 % 2 ^ (8 * n)) + 1 := if_pos g
      have l := Nat.mod_le (fget E.A a / 4) (2 ^ (8 * n))
      have l' := fget_lt (m := E.A) (i := a)
      refine fin (p ▸ has_tag (by omega) (by omega)) fun _ => ?_
      rw [p, x.den_lit, v.var a (by omega), cst g]
    · exact none (if_neg g)
  | put => cases hd
  | vec op w _ a c => cases hd; cases c <;> cases e <;> exact none rfl
  | dup => cases hd; cases e; exact none rfl
  | set | sel | get => cases hd; simp only [Ins.run] at e; split at e <;> cases e; exact none rfl

end Small
