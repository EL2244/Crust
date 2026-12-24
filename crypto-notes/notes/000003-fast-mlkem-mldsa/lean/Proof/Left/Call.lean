import Proof.Left.Mem
import Proof.Left.Join
import Proof.Top.CheckSound
import Proof.Top.SoundCall
import Witness.Top.Witness
/-! # Calls of routines -/
namespace PQ.Left
open NistP.Edge
variable {Γ : Ctx}

namespace Call

theorem bit_span (o n i : Nat) : (span o n).testBit i = (decide (o ≤ i) && decide (i - o < n)) := by
  simp [span, Nat.testBit_shiftLeft, testBit_ones]

theorem obj_set {s : S} {r o} (h : s.obj r = some o) (w : o.out = true) (x : Obj) (r' : Ref) :
    (s.setObj r x).obj r' = if r' = r then some x else s.obj r' := by
  cases r with
  | glob => cases h; cases w
  | arg j =>
    have lt := (List.getElem?_eq_some_iff.1 h).1
    cases r' <;> simp [S.setObj, S.obj, List.getElem?_set, lt, eq_comm]
  | loc j =>
    have lt := (List.getElem?_eq_some_iff.1 h).1
    cases r' <;> simp [S.setObj, S.obj, List.getElem?_set, lt, eq_comm]

/-- What one run keeps: the bytes that are not written again and, if all that is written may differ (`Hi`), those that may not differ. -/
structure Keeps (Γ : Ctx) (Hi : Prop) (s : S) (m : View) (t : S) (n : View) : Prop where
  fixed : ∀ j o i, s.obj (.arg j) = some o → Γ.Real (.arg j) → o.fixed.testBit i = true →
    n.cell (Γ.blk j) i = m.cell (Γ.blk j) i ∧ ∃ o', t.obj (.arg j) = some o' ∧ o'.fixed.testBit i = true
  facts : ∀ x ∈ t.facts, x ∈ s.facts ∧ n.read (Γ.at x.r) x.off x.n = m.read (Γ.at x.r) x.off x.n
  low : Hi → ∀ r o' i, t.obj r = some o' → Γ.Real r → ¬o'.Differs i → (∃ j, r = .arg j ∧ o'.fixed.testBit i = true) ∨
    ∃ o, s.obj r = some o ∧ ¬o.Differs i ∧ n.cell (Γ.at r) i = m.cell (Γ.at r) i

variable {Hi : Prop} {s t u : S}

theorem Keeps.refl {m} : Keeps Γ Hi s m s m :=
  ⟨fun _ o _ h _ b => ⟨rfl, o, h, b⟩, fun _ h => ⟨h, rfl⟩, fun _ _ o _ h _ d => .inr ⟨o, h, d, rfl⟩⟩

theorem Keeps.trans {m n k} (a : Keeps Γ Hi s m t n) (b : Keeps Γ Hi t n u k) : Keeps Γ Hi s m u k := by
  refine ⟨fun j o i h r f => ?_, fun x h => ?_, fun hi r o i h real d => ?_⟩
  · obtain ⟨e, o1, h1, f1⟩ := a.fixed j o i h r f
    obtain ⟨e', z⟩ := b.fixed j o1 i h1 r f1
    exact ⟨e'.trans e, z⟩
  · exact ⟨(a.facts x (b.facts x h).1).1, (b.facts x h).2.trans (a.facts x (b.facts x h).1).2⟩
  · rcases b.low hi r o i h real d with z | ⟨o1, h1, d1, e1⟩
    · exact .inl z
    rcases a.low hi r o1 i h1 real d1 with ⟨j, rfl, f⟩ | ⟨o2, h2, d2, e2⟩
    · obtain ⟨-, o', h', f'⟩ := b.fixed j o1 i h1 real f
      cases h.symm.trans h'; exact .inl ⟨j, rfl, f'⟩
    · exact .inr ⟨o2, h2, d2, e1.trans e2⟩

theorem other {m n : View} {r r' o W i} (a : Holds Γ s m) (h : s.obj r = some o) (w : o.out = true) (real : Γ.Real r) (real' : Γ.Real r') (ne : r' ≠ r)
    (c : Changed m n (Γ.at r) W) : n.cell (Γ.at r') i = m.cell (Γ.at r') i :=
  (c.cell _ _).elim id fun z => (a.apart r r' o h w real real' ne.symm).elim (fun q => absurd z.1.symm q) fun q => by have := z.2.1; omega

theorem write_keeps {m n : View} {r off k h} (e : s.write r off k h = some t) (real : Γ.Real r) (a : Holds Γ s m)
    (c : Changed m n (Γ.at r) fun o => off ≤ o ∧ o < off + k) (hi : Hi → h = ones k) : Keeps Γ Hi s m t n := by
  unfold S.write at e
  split at e
  case h_2 => cases e
  rename_i o ho
  cases z : o.out && Nat.beq (o.fixed &&& span off k) 0 <;> simp only [z, Bool.cond_true, Bool.cond_false] at e
  · cases e
  simp only [Bool.and_eq_true, Nat.beq_eq] at z
  cases e
  have out : ∀ i, ¬(off ≤ i ∧ i < off + k) → n.cell (Γ.at r) i = m.cell (Γ.at r) i := fun i q => (c.cell _ _).elim id fun y => absurd y.2.2 q
  refine ⟨fun j x i hx rj f => ?_, fun x hx => ?_, fun y r' x i hx rr d => ?_⟩
  · by_cases q : Ref.arg j = r
    · subst q; cases ho.symm.trans hx
      refine ⟨out i fun y => ?_, _, (obj_set ho z.1 _ _).trans (ite_eq_left rfl), by simp [f]⟩
      have := congrArg (·.testBit i) z.2
      simp only [Nat.testBit_and, f, bit_span, Nat.zero_testBit] at this
      simp at this; omega
    · exact ⟨other a ho z.1 real rj q c, x, ((obj_set ho z.1 _ _).trans (ite_eq_right q)).trans hx, f⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    refine ⟨h1, List.map_congr_left fun i hi => ?_⟩
    have := List.mem_range.1 hi
    by_cases q : x.r = r
    · simp only [Fact.apart, q, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.ble_eq] at h2
      rw [q]; exact out _ (by omega)
    · exact other a ho z.1 real (a.facts x h1).1 q c
  · replace hx := (obj_set ho z.1 _ r').symm.trans hx
    by_cases q : r' = r
    · subst q
      rw [ite_eq_left rfl] at hx; cases hx
      simp only [Obj.Differs, not_or, hi y, testBit_without, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, testBit_ones, bit_span] at d
      cases r' with
      | arg j =>
        by_cases f : (o.after &&& span off k).testBit i = true
        · exact .inl ⟨j, rfl, by simp only [Nat.testBit_or, f, Bool.or_true]⟩
        · simp only [f] at d
          refine .inr ⟨o, ho, fun w => w.elim (fun w => ?_) d.2, out i fun w => ?_⟩
          · have := d.1; simp [w] at this; omega
          · have := d.1; simp at this; omega
      | _ =>
        refine .inr ⟨o, ho, fun w => w.elim (fun w => ?_) d.2, out i fun w => ?_⟩
        · have := d.1; simp [w] at this; omega
        · have := d.1; simp at this; omega
    · rw [ite_eq_right q] at hx; exact .inr ⟨x, hx, d, other a ho z.1 real rr q c⟩

theorem smear_keeps {m n : View} {r high} (e : s.smear r high = some t) (real : Γ.Real r) (a : Holds Γ s m)
    (c : Changed m n (Γ.at r) fun _ => True) (hi : Hi → high = true ∨ n.cell = m.cell) : Keeps Γ Hi s m t n := by
  unfold S.smear at e
  split at e
  case h_2 => cases e
  rename_i o ho
  cases z : o.out && Nat.beq o.fixed 0 <;> simp only [z, Bool.cond_true, Bool.cond_false] at e
  · cases e
  simp only [Bool.and_eq_true, Nat.beq_eq] at z
  cases e
  refine ⟨fun j x i hx rj f => ?_, fun x hx => ?_, fun y r' x i hx rr d => ?_⟩
  · by_cases q : Ref.arg j = r
    · subst q; cases ho.symm.trans hx; simp [z.2] at f
    · exact ⟨other a ho z.1 real rj q c, x, ((obj_set ho z.1 _ _).trans (ite_eq_right q)).trans hx, f⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    exact ⟨h1, List.map_congr_left fun i _ => other a ho z.1 real (a.facts x h1).1 (by simpa using h2) c⟩
  · replace hx := (obj_set ho z.1 _ r').symm.trans hx
    by_cases q : r' = r
    · subst q
      rw [ite_eq_left rfl] at hx; cases hx
      cases high
      · exact .inr ⟨o, ho, d, congrFun (congrFun ((hi y).resolve_left nofun) _) _⟩
      simp only [Obj.Differs, Bool.cond_true, not_or, Nat.testBit_or, testBit_ones, Bool.or_eq_true, decide_eq_true_eq, not_and] at d
      refine .inr ⟨o, ho, fun w => w.elim d.1.2 fun w => d.2 (.inl w.1) w.2, (c.cell _ _).elim id fun w => ?_⟩
      cases f : o.free
      · exact absurd (a.extent _ o ho rr z.1 f ▸ w.2.1) d.1.1
      · exact absurd (Nat.le_of_not_lt d.1.1) (d.2 (.inr f))
    · rw [ite_eq_right q] at hx; exact .inr ⟨x, hx, d, other a ho z.1 real rr q c⟩

theorem keeps_of (ha : Each Obj.Le s.args t.args) (hl : Each Obj.Le s.locs t.locs) (hf : ∀ x ∈ t.facts, x ∈ s.facts) {m} : Keeps Γ Hi s m t m := by
  refine ⟨fun j o i h _ f => ⟨rfl, (ha.get' h).imp fun _ k => ⟨k.1, k.2.fixed i f⟩⟩, fun x h => ⟨hf x h, rfl⟩, fun _ r o i h _ d => .inr ?_⟩
  cases r with
  | arg j => exact (ha.get h).imp fun _ k => ⟨k.1, mt (k.2.differs i) d, rfl⟩
  | glob g => exact ⟨o, h, d, rfl⟩
  | loc j => exact (hl.get h).imp fun _ k => ⟨k.1, mt (k.2.differs i) d, rfl⟩

/-- `y` covers `x`. -/
def Wider (Γ : Ctx) (x y : V × S) : Prop := V.Le Γ x.1 y.1 ∧ Le Γ x.2 y.2 ∧ Each (V.Le Γ) x.2.vars y.2.vars ∧ ∀ Hi m, Keeps Γ Hi x.2 m y.2 m

theorem Wider.trans {x y z} (a : Wider Γ x y) (b : Wider Γ y z) : Wider Γ x z :=
  ⟨⟨fun v h => b.1.1 v (a.1.1 v h), fun h => a.1.2 (b.1.2 h)⟩, a.2.1.trans b.2.1,
    ⟨a.2.2.1.1.trans b.2.2.1.1, fun i _ _ p q => let ⟨_, u, w⟩ := b.2.2.1.get q; have k := a.2.2.1.2 i _ _ p u; ⟨fun v h => w.1 v (k.1 v h), fun h => k.2 (w.2 h)⟩⟩,
    fun h m => (a.2.2.2 h m).trans (b.2.2.2 h m)⟩

theorem run_rows {a : List V} : ∀ {l y outs}, runRows a s l y = some outs →
    (∀ x, y = some x → ∃ z, outs = [(.ok [z.1], z.2)] ∧ Wider Γ x z) ∧
    ∀ g ∈ l, admits g.params a = true → ∃ x z, g.run a s = some x ∧ outs = [(.ok [z.1], z.2)] ∧ Wider Γ x z
  | [], y, outs, h => by
    cases h
    exact ⟨by rintro x rfl; exact ⟨x, rfl, ⟨fun _ => id, id⟩, Le.refl _, .refl (fun _ => ⟨fun _ => id, id⟩) _, fun _ _ => .refl⟩, nofun⟩
  | g :: l, y, outs, h => by
    rw [runRows] at h
    cases c : admits g.params a <;> simp only [c, Bool.cond_true, Bool.cond_false] at h
    · have := run_rows h
      exact ⟨this.1, fun g' hg ad => (List.mem_cons.1 hg).elim (fun e => by rw [e, c] at ad; cases ad) (this.2 g' · ad)⟩
    obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases y with
    | none =>
      have := run_rows h
      exact ⟨nofun, fun g' hg ad => (List.mem_cons.1 hg).elim (fun q => let ⟨z, k⟩ := this.1 x rfl; ⟨x, z, q ▸ e, k⟩) (this.2 g' · ad)⟩
    | some y =>
      cases al : x.2.alike y.2 <;> simp only [al, Bool.cond_true, Bool.cond_false] at h
      · cases h
      have := run_rows h
      obtain ⟨z, ez, w⟩ := this.1 _ rfl
      have ⟨ev, ea, el⟩ := alike_each al
      refine ⟨fun _ q => ?_, fun g' hg ad => (List.mem_cons.1 hg).elim (fun q => ⟨x, z, q ▸ e, ez, .trans ?_ w⟩) (this.2 g' · ad)⟩
      · cases q
        exact ⟨z, ez, .trans ⟨V.le_right .., join_right al, ev.zipWith.2 fun a b _ => a.le_right b, fun _ _ => keeps_of (ea.zipWith.2 fun _ _ => Obj.join_right)
          (el.zipWith.2 fun _ _ => Obj.join_right) fun _ hx => by simpa using (List.mem_filter.1 hx).2⟩ w⟩
      · exact ⟨V.le_left .., join_left al, ev.zipWith.1 fun a b _ => a.le_left b, fun _ _ => keeps_of (ea.zipWith (R := Obj.Le) (f := Obj.join) |>.1 fun _ _ _ => Obj.join_left)
          (el.zipWith (R := Obj.Le) (f := Obj.join) |>.1 fun _ _ _ => Obj.join_left) fun _ hx => (List.mem_filter.1 hx).1⟩

/-! ## The memory while the spans of a call are taken one by one -/

abbrev Done := List (Ptr × Span)
def Done.Has (D : Done) (b o : Nat) : Prop := ∃ e ∈ D, b = e.1.blk ∧ e.1.off + e.2.1 ≤ o ∧ o < e.1.off + e.2.2

open Classical in
/-- `n` in the spans that are done, and `m` elsewhere. -/
noncomputable def mix (m n : View) (D : Done) : View := ⟨m.size, m.extent, fun b o => if D.Has b o then n.cell b o else m.cell b o⟩

/-- A call changes only cells that exist. -/
def Inside (m n : View) : Prop := ∀ b o, n.cell b o = m.cell b o ∨ o < m.extent b

variable {m n m' n' : View} {D D' E E' : Done} {A : Prop}

theorem mix_new {q : Ptr} {x : Span} {o} (h : q.off + x.1 ≤ o ∧ o < q.off + x.2) : (mix m n ((q, x) :: D)).cell q.blk o = n.cell q.blk o :=
  ite_eq_left ⟨_, List.mem_cons_self .., rfl, h⟩

theorem mix_old {q : Ptr} {x : Span} {b o} (h : ¬(b = q.blk ∧ q.off + x.1 ≤ o ∧ o < q.off + x.2)) : (mix m n ((q, x) :: D)).cell b o = (mix m n D).cell b o := by
  have : Done.Has ((q, x) :: D) b o ↔ D.Has b o := by simp only [Done.Has, List.mem_cons, exists_eq_or_imp, h, false_or]
  by_cases c : D.Has b o <;> simp only [mix, this, c, ite_true, ite_false]

theorem mix_changed (i : Inside m n) {q : Ptr} {x : Span} {W : Nat → Prop} (h : ∀ o, q.off + x.1 ≤ o → o < q.off + x.2 → W o) :
    Changed (mix m n D) (mix m n ((q, x) :: D)) q.blk W := by
  refine ⟨rfl, rfl, fun c o => ?_⟩
  by_cases z : c = q.blk ∧ q.off + x.1 ≤ o ∧ o < q.off + x.2
  · obtain ⟨rfl, z⟩ := z
    rw [mix_new z]
    refine (i _ o).elim (fun e => .inl ?_) fun e => .inr ⟨rfl, e, h o z.1 z.2⟩
    simp only [mix]; split <;> simp [e]
  · exact .inl (mix_old z)

structure Adv (Γ : Ctx) (m n m' n' : View) (A Hi : Prop) (s : S) (D D' : Done) (t : S) (E E' : Done) : Prop where
  vars : t.vars = s.vars
  moves : Moves Γ s (mix m n D) (mix m' n' D') t (mix m n E) (mix m' n' E') A True
  keeps : Keeps Γ Hi s (mix m n D) t (mix m n E)
  sub : ∀ e ∈ D, e ∈ E
  sub' : ∀ e ∈ D', e ∈ E'
  same : A → D = D' → E = E'

theorem Adv.refl (a : Holds Γ s (mix m n D)) (a' : Holds Γ s (mix m' n' D')) : Adv Γ m n m' n' A Hi s D D' s D D' :=
  ⟨rfl, .refl a a', .refl, fun _ => id, fun _ => id, fun _ => id⟩

theorem Adv.trans {F F'} (a : Adv Γ m n m' n' A Hi s D D' t E E') (b : Adv Γ m n m' n' A Hi t E E' u F F') : Adv Γ m n m' n' A Hi s D D' u F F' :=
  ⟨b.vars.trans a.vars, (a.moves.trans b.moves fun x _ => x).mono id fun _ _ => trivial, a.keeps.trans b.keeps, fun e h => b.sub e (a.sub e h),
    fun e h => b.sub' e (a.sub' e h), fun x h => b.same x (a.same x h)⟩

theorem smear_adv {r off high q q'} {x : Span} (i : Inside m n) (i' : Inside m' n') (e : s.smear r high = some t)
    (hq : V.Is Γ (.ptr r off) (.ptr q)) (hq' : V.Is Γ (.ptr r off) (.ptr q')) (a : Holds Γ s (mix m n D)) (a' : Holds Γ s (mix m' n' D'))
    (eq : A → q = q') (hi : Hi → high = true ∨ x.2 ≤ x.1)
    (low : A → high = false → ∀ o, q.off + x.1 ≤ o → o < q.off + x.2 → n.cell q.blk o = n'.cell q.blk o ∨
      n.cell q.blk o = (mix m n D).cell q.blk o ∧ n'.cell q.blk o = (mix m' n' D').cell q.blk o) :
    Adv Γ m n m' n' A Hi s D D' t ((q, x) :: D) ((q', x) :: D') := by
  obtain ⟨real, _, ⟨⟩, b, -⟩ := hq
  obtain ⟨-, _, ⟨⟩, b', -⟩ := hq'
  have c := mix_changed (D := D) (q := q) (x := x) i (W := fun _ => True) fun _ _ _ => trivial
  have c' := mix_changed (D := D') (q := q') (x := x) i' (W := fun _ => True) fun _ _ _ => trivial
  have k := smear_sound e real a a' (b ▸ c) (b' ▸ c')
  refine ⟨k.1, k.2.mono (fun y z o => ?_) fun _ => id, smear_keeps e real a (b ▸ c) fun y => (hi y).imp_right fun z => ?_,
    fun _ => List.mem_cons_of_mem _, fun _ => List.mem_cons_of_mem _, fun y z => by rw [eq y, z]⟩
  · cases eq y
    rw [← b]
    by_cases w : q.off + x.1 ≤ o ∧ o < q.off + x.2
    · rw [mix_new w, mix_new w]; exact low y z o w.1 w.2
    · exact .inr ⟨mix_old fun v => w v.2, mix_old fun v => w v.2⟩
  · funext b o; exact mix_old (by omega)

theorem write_adv {r k h q q'} {x : Span} (i : Inside m n) (i' : Inside m' n') (e : s.write r (k + x.1) (x.2 - x.1) h = some t)
    (hq : V.Is Γ (.ptr r (some k)) (.ptr q)) (hq' : V.Is Γ (.ptr r (some k)) (.ptr q')) (a : Holds Γ s (mix m n D)) (a' : Holds Γ s (mix m' n' D'))
    (eq : A → q = q') (hi : Hi → h = ones (x.2 - x.1))
    (low : Equal Γ s (mix m n D) (mix m' n' D') → A → ∀ j < x.2 - x.1, h.testBit j = false → n.cell q.blk (q.off + x.1 + j) = n'.cell q.blk (q.off + x.1 + j)) :
    Adv Γ m n m' n' A Hi s D D' t ((q, x) :: D) ((q', x) :: D') := by
  obtain ⟨real, _, ⟨⟩, b, o⟩ := hq
  obtain ⟨-, _, ⟨⟩, b', o'⟩ := hq'
  have o := o k rfl
  have o' := o' k rfl
  have c := mix_changed (D := D) (q := q) (x := x) i (W := fun o => k + x.1 ≤ o ∧ o < k + x.1 + (x.2 - x.1)) fun _ _ _ => by omega
  have c' := mix_changed (D := D') (q := q') (x := x) i' (W := fun o => k + x.1 ≤ o ∧ o < k + x.1 + (x.2 - x.1)) fun _ _ _ => by omega
  have w := write_sound e real a a' (b ▸ c) (b' ▸ c')
  refine ⟨w.1, ⟨w.2.one, w.2.two, w.2.top, w.2.bad, fun z y => w.2.eq z fun j hj f => ?_⟩, write_keeps e real a (b ▸ c) hi,
    fun _ => List.mem_cons_of_mem _, fun _ => List.mem_cons_of_mem _, fun y z => by rw [eq y, z]⟩
  cases eq y
  rw [← b, mix_new (by omega), mix_new (by omega), ← o]
  exact low z y j hj f

theorem plus_is {p : V} {q : Ptr} (h : p.Is Γ (.ptr q)) (k : Nat) : (p.plus k).Is Γ (.ptr (plus q k)) := by
  cases p with
  | ptr r off =>
    obtain ⟨real, _, ⟨⟩, b, o⟩ := h
    cases off with
    | none => exact ⟨real, _, rfl, b, nofun⟩
    | some j => exact ⟨real, _, rfl, b, fun _ e => by cases e; rw [← o j rfl]; rfl⟩
  | k | fn => cases h
  | _ => trivial

/-- Each byte is equal after the call, or written in neither run. -/
def Evenly (m n m' n' : View) : Prop := ∀ b o, n.cell b o = n'.cell b o ∨ n.cell b o = m.cell b o ∧ n'.cell b o = m'.cell b o

theorem Evenly.mix (h : Evenly m n m' n') (b o) : n.cell b o = n'.cell b o ∨ n.cell b o = (mix m n D).cell b o ∧ n'.cell b o = (mix m' n' D).cell b o := by
  simp only [Call.mix]; split
  · exact .inr ⟨rfl, rfl⟩
  · exact h b o

theorem spoil_adv {p all q q'} (i : Inside m n) (i' : Inside m' n') (hq : V.Is Γ p (.ptr q)) (hq' : V.Is Γ p (.ptr q')) (eq : A → q = q')
    (hi : Hi → all = true) (even : A → all = false → Evenly m n m' n') : ∀ {l s t D D'}, spoil p all l s = some t →
    Holds Γ s (mix m n D) → Holds Γ s (mix m' n' D') → (A → D = D') →
    ∃ E E', Adv Γ m n m' n' A Hi s D D' t E E' ∧ ∀ x ∈ l, (q, x) ∈ E ∧ (q', x) ∈ E'
  | [], _, _, _, _, e, a, a', _ => by cases e; exact ⟨_, _, .refl a a', nofun⟩
  | x :: l, s, t, D, D', e, a, a', d => by
    obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
    have one : Adv Γ m n m' n' A Hi s D D' u ((q, x) :: D) ((q', x) :: D') := by
      match p, hq, hq', e1 with
      | .ptr r none, hq, hq', e1 => exact smear_adv i i' e1 hq hq' a a' eq (.inl ∘ hi) fun y z o _ _ => d y ▸ (even y z).mix _ o
      | .ptr r (some k), hq, hq', e1 =>
        refine write_adv i i' e1 hq hq' a a' eq (fun y => by rw [hi y]; rfl) fun z y j hj f => ?_
        cases all
        · have := mask_sound z (plus_is hq x.1) hj f
          exact ((even y rfl).mix (D := D) _ _).elim id fun w => w.1.trans (this.trans (d y ▸ w.2.symm))
        · simp [testBit_ones, hj] at f
      | .k _, _, _, e1 | .fn _, _, _, e1 | .low, _, _, e1 | .high, _, _, e1 => cases e1
    obtain ⟨E, E', k, h⟩ := spoil_adv i i' hq hq' eq hi even e one.moves.one one.moves.two fun y => one.same y (d y)
    exact ⟨E, E', one.trans k, List.forall_mem_cons.2 ⟨⟨k.sub _ (List.mem_cons_self ..), k.sub' _ (List.mem_cons_self ..)⟩, h⟩⟩

/-- The arguments have the kinds of the parameters. -/
def Fit (M : Mem) : List Param → List Val → Prop
  | [], [] => True
  | a :: l, y :: x => (a.areas M y).isSome = true ∧ Fit M l x
  | _, _ => False

theorem Vals.cons {a l y x} (h : Vals Γ (a :: l) (y :: x)) : a.Is Γ y ∧ Vals Γ l x :=
  ⟨h.2 0 a y rfl rfl, by simpa using h.1, fun i => h.2 (i + 1)⟩

theorem buffer_ptr {M : Mem} {k a i o j p y} (h : (Param.areas M (.buffer k a i o j p) y).isSome = true) : ∃ q, y = .ptr q := by
  cases y <;> simp [Param.areas] at h ⊢

/-- The spans `f` of the buffers are done. -/
def Covers (f : List Span → List Span → List Span) (l : List Param) (x : List Val) (E : Done) : Prop :=
  ∀ k a i o j p q, (Param.buffer k a i o j p, Val.ptr q) ∈ l.zip x → ∀ s ∈ f o j, (q, s) ∈ E

theorem Covers.cons {f l x k a i o j p q} (c : ∀ s ∈ f o j, (q, s) ∈ E) (h : Covers f l x E) : Covers f (.buffer k a i o j p :: l) (.ptr q :: x) E :=
  fun _ _ _ _ _ _ _ w => (List.mem_cons.1 w).elim (fun e => by cases e; exact c) (h _ _ _ _ _ _ _)

variable {M M' N N' : Mem}

theorem clobber_adv {all} (i : Inside m n) (i' : Inside m' n') (hi : Hi → all = true) (even : A → all = false → Evenly m n m' n') :
    ∀ {l a x x' s t D D'}, clobber all l a s = some t → Fit M l x → Fit M' l x' → Vals Γ a x → Vals Γ a x' → (A → Same a x x') →
    Holds Γ s (mix m n D) → Holds Γ s (mix m' n' D') → (A → D = D') →
    ∃ E E', Adv Γ m n m' n' A Hi s D D' t E E' ∧ Covers (fun _ j => j) l x E ∧ Covers (fun _ j => j) l x' E'
  | [], _, [], [], _, _, _, _, e, _, _, _, _, _, h, h', _ => by
    simp only [clobber, Option.some.injEq] at e; subst e; exact ⟨_, _, .refl h h', by simp [Covers], by simp [Covers]⟩
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, v, _, _, _, _, _ => by cases v.1
  | c :: l, p :: a, y :: x, y' :: x', s, t, D, D', e, f, f', v, v', same, h, h', d => by
    have tail : A → Same a x x' := fun z i => same z (i + 1)
    cases c with
    | buffer k al ins o j pub =>
      obtain ⟨q, rfl⟩ := buffer_ptr f.1
      obtain ⟨q', rfl⟩ := buffer_ptr f'.1
      obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
      have : ∃ E E', Adv Γ m n m' n' A Hi s D D' u E E' ∧ ∀ x ∈ j, (q, x) ∈ E ∧ (q', x) ∈ E' := by
        cases z : p.isHigh
        · exact spoil_adv i i' (Vals.cons v).1 (Vals.cons v').1 (fun y => by simpa using same y 0 p rfl z) hi even e1 h h' d
        · cases p <;> cases z
          cases j with
          | nil => cases e1; exact ⟨_, _, .refl h h', nofun⟩
          | cons => cases e1
      obtain ⟨E, E', one, c⟩ := this
      obtain ⟨F, F', k, c1, c2⟩ := clobber_adv i i' hi even e f.2 f'.2 (Vals.cons v).2 (Vals.cons v').2 tail one.moves.one one.moves.two fun y => one.same y (d y)
      exact ⟨F, F', one.trans k, .cons (fun z hz => k.sub _ (c z hz).1) c1, .cons (fun z hz => k.sub' _ (c z hz).2) c2⟩
    | _ =>
      obtain ⟨F, F', k, c1, c2⟩ := clobber_adv i i' hi even (l := l) (a := a) e f.2 f'.2 (Vals.cons v).2 (Vals.cons v').2 tail h h' d
      exact ⟨F, F', k, fun _ _ _ _ _ _ _ w => c1 _ _ _ _ _ _ _ (by simpa using w), fun _ _ _ _ _ _ _ w => c2 _ _ _ _ _ _ _ (by simpa using w)⟩

/-- The strings agree outside the masks `h` and, where these end, wholly unless `all`. -/
def Fine (all : Bool) : List Nat → List (List Cell) → List (List Cell) → Prop
  | a :: h, c :: C, c' :: C' => (∀ k : Nat, a.testBit k = false → c[k]? = c'[k]?) ∧ Fine all h C C'
  | [], c :: C, c' :: C' => (all = false → c = c') ∧ Fine all [] C C'
  | _, _, _ => True

theorem span_cell {q : Ptr} {x : Span} {j} (h : j < x.2 - x.1) : (spanCells N q x)[j]? = some ((view N).cell q.blk (q.off + x.1 + j)) := Top.read_get h

theorem writeAt_adv {p q q' h} {x : Span} (i : Inside m (view N)) (i' : Inside m' (view N')) (e : writeAt s p x h = some t)
    (hq : V.Is Γ p (.ptr q)) (hq' : V.Is Γ p (.ptr q')) (a : Holds Γ s (mix m (view N) D)) (a' : Holds Γ s (mix m' (view N') D')) (eq : A → q = q')
    (hi : Hi → h = ones (x.2 - x.1)) (low : A → ∀ j < x.2 - x.1, h.testBit j = false → (spanCells N q x)[j]? = (spanCells N' q' x)[j]?) :
    Adv Γ m (view N) m' (view N') A Hi s D D' t ((q, x) :: D) ((q', x) :: D') := by
  have low : A → ∀ j < x.2 - x.1, h.testBit j = false → (view N).cell q.blk (q.off + x.1 + j) = (view N').cell q.blk (q.off + x.1 + j) := fun y j hj f => by
    have := low y j hj f
    rwa [← eq y, span_cell hj, span_cell hj, Option.some.injEq] at this
  match p, hq, hq', e with
  | .ptr r none, hq, hq', e =>
    refine smear_adv i i' e hq hq' a a' eq (fun y => ?_) fun y z o o1 o2 => .inl ?_
    · refine (Nat.lt_or_ge x.1 x.2).imp (fun c => ?_) id
      have : (ones (x.2 - x.1)).testBit 0 = true := by rw [testBit_ones]; simp; omega
      cases z : Nat.beq h 0
      · rfl
      · rw [← hi y, Nat.eq_of_beq_eq_true z] at this; cases this
    · have := low y (o - (q.off + x.1)) (by omega) (by rw [Nat.eq_of_beq_eq_true (show Nat.beq h 0 = true by simpa using z)]; simp)
      rwa [show q.off + x.1 + (o - (q.off + x.1)) = o by omega] at this
  | .ptr r (some k), hq, hq', e => exact write_adv i i' e hq hq' a a' eq hi fun _ => low
  | .k _, _, _, e | .fn _, _, _, e | .low, _, _, e | .high, _, _, e => cases e

theorem spans_adv {p all q q' C C'} (i : Inside m (view N)) (i' : Inside m' (view N')) (hq : V.Is Γ p (.ptr q)) (hq' : V.Is Γ p (.ptr q')) (eq : A → q = q') :
    ∀ {l h s r D D'}, writeSpans p all l h s = some r → Holds Γ s (mix m (view N) D) → Holds Γ s (mix m' (view N') D') →
    (Hi → all = true ∧ h = []) → (A → Fine all h (l.map (spanCells N q) ++ C) (l.map (spanCells N' q') ++ C')) →
    ∃ E E', Adv Γ m (view N) m' (view N') A Hi s D D' r.2 E E' ∧ (∀ x ∈ l, (q, x) ∈ E ∧ (q', x) ∈ E') ∧ (Hi → r.1 = []) ∧ (A → Fine all r.1 C C')
  | [], _, _, _, _, _, e, a, a', hi, f => by cases e; exact ⟨_, _, .refl a a', nofun, fun y => (hi y).2, f⟩
  | x :: l, [], s, r, D, D', e, a, a', hi, f => by
    obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
    have one := writeAt_adv (Hi := Hi) i i' e1 hq hq' a a' eq (fun y => by rw [(hi y).1]; rfl) fun y j hj z => by
      cases all
      · rw [(f y).1 rfl]
      · simp [testBit_ones, hj] at z
    obtain ⟨E, E', k, c, w⟩ := spans_adv i i' hq hq' eq e one.moves.one one.moves.two hi fun y => (f y).2
    exact ⟨E, E', one.trans k, List.forall_mem_cons.2 ⟨⟨k.sub _ (List.mem_cons_self ..), k.sub' _ (List.mem_cons_self ..)⟩, c⟩, w⟩
  | x :: l, b :: h, s, r, D, D', e, a, a', hi, f => by
    obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
    have one := writeAt_adv (Hi := Hi) i i' e1 hq hq' a a' eq (fun y => nomatch (hi y).2) fun y j _ z => (f y).1 j z
    obtain ⟨E, E', k, c, w⟩ := spans_adv i i' hq hq' eq e one.moves.one one.moves.two (fun y => nomatch (hi y).2) fun y => (f y).2
    exact ⟨E, E', one.trans k, List.forall_mem_cons.2 ⟨⟨k.sub _ (List.mem_cons_self ..), k.sub' _ (List.mem_cons_self ..)⟩, c⟩, w⟩

theorem results_adv {all T T'} (i : Inside m (view N)) (i' : Inside m' (view N')) :
    ∀ {l a x x' h s t D D'}, results all l a h s = some t → Fit M l x → Fit M' l x' → Vals Γ a x → Vals Γ a x' → (A → Same a x x') →
    Holds Γ s (mix m (view N) D) → Holds Γ s (mix m' (view N') D') → (Hi → all = true ∧ h = []) →
    (A → Fine all h ((l.zip x).flatMap (Top.outOf N) ++ T) ((l.zip x').flatMap (Top.outOf N') ++ T')) →
    ∃ E E', Adv Γ m (view N) m' (view N') A Hi s D D' t E E' ∧ Covers (fun o _ => o) l x E ∧ Covers (fun o _ => o) l x' E'
  | [], _, [], [], _, _, _, _, _, e, _, _, _, _, _, h, h', _, _ => by
    simp only [results, Option.some.injEq] at e; subst e; exact ⟨_, _, .refl h h', by simp [Covers], by simp [Covers]⟩
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, _, v, _, _, _, _, _, _ => by cases v.1
  | c :: l, p :: a, y :: x, y' :: x', g, s, t, D, D', e, f, f', v, v', same, h, h', hi, fine => by
    have tail : A → Same a x x' := fun z i => same z (i + 1)
    cases c with
    | buffer k al ins o j pub =>
      obtain ⟨q, rfl⟩ := buffer_ptr f.1
      obtain ⟨q', rfl⟩ := buffer_ptr f'.1
      obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
      simp only [List.zip_cons_cons, List.flatMap_cons, Top.outOf, List.append_assoc] at fine
      have : ∃ E E', Adv Γ m (view N) m' (view N') A Hi s D D' u.2 E E' ∧ (∀ x ∈ o, (q, x) ∈ E ∧ (q', x) ∈ E') ∧ (Hi → u.1 = []) ∧
          (A → Fine all u.1 ((l.zip x).flatMap (Top.outOf N) ++ T) ((l.zip x').flatMap (Top.outOf N') ++ T')) := by
        cases z : p.isHigh
        · exact spans_adv i i' (Vals.cons v).1 (Vals.cons v').1 (fun y => by simpa using same y 0 p rfl z) e1 h h' hi fine
        · cases p <;> cases z
          cases o with
          | nil => cases e1; exact ⟨_, _, .refl h h', nofun, fun y => (hi y).2, fine⟩
          | cons => cases g <;> cases e1
      obtain ⟨E, E', one, c, w1, w2⟩ := this
      obtain ⟨F, F', k, c1, c2⟩ := results_adv i i' e f.2 f'.2 (Vals.cons v).2 (Vals.cons v').2 tail one.moves.one one.moves.two
        (fun y => ⟨(hi y).1, w1 y⟩) w2
      exact ⟨F, F', one.trans k, .cons (fun z hz => k.sub _ (c z hz).1) c1, .cons (fun z hz => k.sub' _ (c z hz).2) c2⟩
    | _ =>
      obtain ⟨F, F', k, c1, c2⟩ := results_adv i i' (l := l) (a := a) e f.2 f'.2 (Vals.cons v).2 (Vals.cons v').2 tail h h' hi fine
      exact ⟨F, F', k, fun _ _ _ _ _ _ _ w => c1 _ _ _ _ _ _ _ (by simpa using w), fun _ _ _ _ _ _ _ w => c2 _ _ _ _ _ _ _ (by simpa using w)⟩

/-! ## The inputs -/

theorem fit_of : ∀ {l x A}, x.length = l.length → (l.zip x).mapM (fun x : Param × Val => x.1.areas M x.2) = some A → Fit M l x
  | [], [], _, _, _ => trivial
  | a :: l, y :: x, _, h, e => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, -⟩ := e
    exact ⟨by simp [e1], fit_of (by simpa using h) e2⟩

theorem admits_of : ∀ {l a x}, Fit M l x → Vals Γ a x → admits l a = true
  | [], [], [], _, _ => rfl
  | [], _ :: _, [], _, v | _ :: _, [], _ :: _, _, v => by cases v.1
  | c :: l, p :: a, y :: x, f, v => by
    have ih := admits_of f.2 (Vals.cons v).2
    have is := (Vals.cons v).1
    have f := f.1
    cases p with
    | k n => cases is; cases c <;> simp_all [admits, Param.areas]
    | _ => cases c <;> exact ih

theorem core_cases (a : Param) : a.core = a ∨ ∃ n al i i' pub, a = .buffer n al i [] [] pub ∧ a.core = .buffer n al i' [] [] pub := by
  unfold Param.core; split
  · split
    · exact .inr ⟨_, _, _, _, _, rfl, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem fit_core : ∀ {l x}, Fit M l x → Fit M (l.map Param.core) x
  | [], [], _ => trivial
  | a :: l, y :: x, h => ⟨by
      rcases core_cases a with e | ⟨_, _, _, _, _, rfl, e⟩ <;> rw [e]
      · exact h.1
      · obtain ⟨_, rfl⟩ := buffer_ptr h.1; rfl, fit_core h.2⟩

theorem lists_core : ∀ {l a}, sameLists s (l.map Param.core) a = sameLists s l a
  | [], _ => rfl
  | c :: l, [] => by simp [sameLists]
  | c :: l, p :: a => by
    rcases core_cases c with e | ⟨_, _, _, _, _, rfl, e⟩ <;> rw [List.map_cons, e]
    · cases c <;> simp only [sameLists, lists_core]
    · simp only [sameLists, lists_core]

/-- The strings agree outside the masks, and hold the known words. -/
def Near : List (Nat × Option Nat) → List (List Cell) → List (List Cell) → Prop
  | [], [], [] => True
  | a :: h, c :: C, c' :: C' => ((∀ k : Nat, a.1.testBit k = false → c[k]? = c'[k]?) ∧ ∀ n, a.2 = some n → n < 2 ^ 64 ∧ c = cells (Top.word n)) ∧ Near h C C'
  | _, _, _ => False

theorem Near.append : ∀ {h C C' g B B'}, Near h C C' → Near g B B' → Near (h ++ g) (C ++ B) (C' ++ B')
  | [], [], [], _, _, _, _, b => b
  | _ :: _, _ :: _, _ :: _, _, _, _, a, b => ⟨a.1, a.2.append b⟩

theorem Near.map {α : Type} {f : α → Nat} {c c' : α → List Cell} : ∀ {l : List α}, (∀ x ∈ l, ∀ k : Nat, (f x).testBit k = false → (c x)[k]? = (c' x)[k]?) →
    Near (l.map fun x => (f x, none)) (l.map c) (l.map c')
  | [], _ => trivial
  | x :: _, h => ⟨⟨h x (List.mem_cons_self ..), nofun⟩, Near.map fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem Near.eq : ∀ {h C C'}, Near h C C' → h.all (Nat.beq ·.1 0) = true → C = C'
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, a, z => by
    simp only [List.all_cons, Bool.and_eq_true] at z
    rw [a.2.eq z.2, List.ext_getElem? fun k => a.1.1 k (beq_zero_bit z.1 k)]

theorem read_near {q q' : Ptr} {k j : Nat} (h : j < k → M.cell q.blk (q.off + j) = M'.cell q'.blk (q'.off + j)) : (M.read q k)[j]? = (M'.read q' k)[j]? := by
  by_cases c : j < k
  · rw [Top.read_get c, Top.read_get c, h c]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem span_near (e : Equal Γ s (view M) (view M')) {p q} (hq : V.Is Γ p (.ptr q)) (x : Span) (k : Nat)
    (z : (s.mask (p.plus x.1) (x.2 - x.1)).testBit k = false) : (spanCells M q x)[k]? = (spanCells M' q x)[k]? :=
  read_near fun c => mask_sound e (plus_is hq x.1) c z

theorem inputs_near (e : Equal Γ s (view M) (view M')) (h : Holds Γ s (view M)) (h' : Holds Γ s (view M')) :
    ∀ {l a x}, Fit M l x → Vals Γ a x → sameLists s l a = true →
    Near (inputs s l a) ((l.zip x).flatMap (Top.inOf M)) ((l.zip x).flatMap (Top.inOf M')) ∧
      (l.zip x).mapM (fun x : Param × Val => x.1.areas M x.2) = (l.zip x).mapM fun x : Param × Val => x.1.areas M' x.2
  | [], _, [], _, _, _ => by simp [inputs, Near]
  | _ :: _, [], _ :: _, _, v, _ => by cases v.1
  | c :: l, p :: a, y :: x, f, v, z => by
    have is := (Vals.cons v).1
    simp only [List.zip_cons_cons, List.flatMap_cons, List.mapM_cons]
    cases c with
    | word pub =>
      obtain ⟨i1, i2⟩ := inputs_near e h h' f.2 (Vals.cons v).2 z
      refine ⟨⟨⟨fun _ _ => rfl, fun n w => ?_⟩, i1⟩, by rw [i2]; cases y <;> rfl⟩
      cases p <;> cases w
      cases is
      exact ⟨by simpa [Param.areas] using f.1, Top.encode_word n⟩
    | const =>
      obtain ⟨i1, i2⟩ := inputs_near e h h' f.2 (Vals.cons v).2 z
      exact ⟨i1, by rw [i2]; cases y <;> rfl⟩
    | buffer =>
      obtain ⟨q, rfl⟩ := buffer_ptr f.1
      obtain ⟨i1, i2⟩ := inputs_near e h h' f.2 (Vals.cons v).2 z
      exact ⟨.append (.map fun x _ => span_near e is x) i1, by rw [i2]; rfl⟩
    | pointers size al ins pub first k sp =>
      simp only [sameLists, Bool.and_eq_true] at z
      obtain ⟨i1, i2⟩ := inputs_near e h h' f.2 (Vals.cons v).2 z.2
      obtain ⟨q, rfl⟩ : ∃ q, y = .ptr q := by have := f.1; cases y <;> simp [Param.areas] at this ⊢
      have rd : ∀ j < k, M.read (plus (plus q first) (8 * j)) 8 = M'.read (plus (plus q first) (8 * j)) 8 := fun j hj =>
        List.ext_getElem? fun i => read_near fun c => by
          have := mask_sound e (plus_is is first) (i := 8 * j + i) (k := 8 * k) (by omega) (beq_zero_bit z.1 _)
          simpa only [plus, view, Nat.add_assoc] using this
      have sz : M.size = M'.size := h.size.trans h'.size.symm
      have pt : ∀ j < k, pointerAt M (plus q first) j = pointerAt M' (plus q first) j := fun j hj => by simp only [pointerAt, rd j hj, sz]
      refine ⟨?_, ?_⟩
      · simp only [inputs, Top.inOf, List.append_assoc]
        refine .append (.map fun x _ => span_near e is x) (.append (.map fun j hj i w => ?_) i1)
        rw [← pt j (List.mem_range.1 hj)]
        refine read_near fun c => ?_
        cases u : s.calm (load s 8 (p.plus (first + 8 * j))) <;> simp only [u, Bool.cond_true, Bool.cond_false] at w
        · simp [testBit_ones, c] at w
        have none : ∀ o, M.cell M.size o = M'.cell M.size o := fun o => by simp [Mem.cell, sz]
        unfold pointerAt
        split
        · rename_i r d
          have := load_is (k := 8) h (plus_is is (first + 8 * j)) (y := .ptr r) (by rw [← d]; simp only [plus, Nat.add_assoc]; rfl)
          exact congrFun (calm_sound e this u) _
        · exact none _
      · rw [i2]
        simp only [Param.areas]
        rw [List.map_congr_left fun j hj => by rw [pt j (List.mem_range.1 hj)]]

/-! ## From cells to bytes -/

def byte : Cell → Spec.Byte
  | .byte b => b.toBitVec
  | _ => 0

theorem filled_fill {u C ins} (h : Fills C ins) :
    filled u C = ((filled u C).map (·.map byte)).map cells ∧ Fills C ((filled u C).map (·.map byte)) := by
  have plain : ∀ i (lt : i < C.length) j (lj : j < C[i].length), C[i][j] = .unset ∨ ∃ b, C[i][j] = .byte b := fun i lt j lj => by
    have := h.2 i (h.1 ▸ lt)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some] at this
    rcases this.2 j (this.1 ▸ lj) with e | e <;> rw [List.getElem?_eq_getElem lj, Option.some.injEq] at e
    · exact .inr ⟨_, e⟩
    · exact .inl e
  refine ⟨List.ext_getElem (by simp) fun i lt _ => List.ext_getElem (by simp [cells]) fun j lj _ => ?_, by simp [filled], fun i lt => ?_⟩
  · have lt' : i < C.length := by simpa [filled] using lt
    have lj' : j < C[i].length := by simpa [filled] using lj
    simp only [filled, cells, List.getElem_map, List.getElem_mapIdx]
    rcases plain i lt' j lj' with e | ⟨b, e⟩ <;> rw [e] <;> rfl
  · have lt' : i < C.length := by simpa [filled] using lt
    simp only [filled, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt', Option.getD_some, List.getElem_map, List.getElem_mapIdx]
    refine ⟨by simp, fun j lj => ?_⟩
    have lj' : j < C[i].length := by simpa using lj
    rw [List.getElem?_eq_getElem lj', List.getElem_map, List.getElem_mapIdx]
    rcases plain i lt' j lj' with e | ⟨b, e⟩ <;> rw [e]
    · exact .inr rfl
    · exact .inl rfl

theorem Near.filled : ∀ {u h C C'}, Near h C C' → Near h (filled u C) (filled u C')
  | _, [], [], [], _ => trivial
  | u, _ :: _, _ :: _, _ :: _, k => by
    simp only [PQ.filled, List.mapIdx_cons]
    refine ⟨⟨fun i z => by simp only [List.getElem?_mapIdx, k.1.1 i z], fun n z => ⟨(k.1.2 n z).1, ?_⟩⟩, k.2.filled (u := fun j => u (j + 1))⟩
    rw [(k.1.2 n z).2]
    exact List.ext_getElem (by simp) fun _ _ _ => by simp [cells]

theorem Near.agree : ∀ {h C C'}, Near h C C' → h.length = C.length ∧ Agree (h.map (·.1)) (C.map (·.map byte)) (C'.map (·.map byte)) ∧
    ∀ (j : Nat) n, (h.map (·.2))[j]? = some (some n) → n < 2 ^ 64 ∧ Spec.Keccak.little ((C.map (·.map byte)).getD j []) = n
  | [], [], [], _ => ⟨rfl, fun _ _ _ => rfl, by simp⟩
  | a :: _, c :: _, _ :: _, k => by
    obtain ⟨i1, i2, i3⟩ := k.2.agree
    refine ⟨by simp [i1], fun j i z => ?_, fun j n z => ?_⟩ <;> cases j
    · simp only [List.map_cons, List.getD_cons_zero, List.getElem?_map] at z ⊢
      rw [k.1.1 i z]
    · exact i2 _ i z
    · obtain ⟨lt, rfl⟩ := k.1.2 n (by simpa using z)
      refine ⟨lt, ?_⟩
      have : (cells (Top.word n)).map byte = Top.word n := by simp [cells, Function.comp_def, byte]
      simp only [List.map_cons, List.getD_cons_zero, this]
      exact Top.little_of_word lt
    · exact i3 _ n z

theorem fine_agree {all} : ∀ {o u u'}, o.length = u.length → u'.length = u.length → Agree o u u' → Fine all o (u.map cells) (u'.map cells)
  | [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, a, b, h => ⟨fun k z => by simp only [cells, List.getElem?_map]; exact congrArg _ (h 0 k z),
      fine_agree (by simpa using a) (by simpa using b) fun j => h (j + 1)⟩

theorem fine_nil {all} : ∀ {C C'}, (all = false → C = C') → Fine all [] C C'
  | _ :: _, _ :: _, h => ⟨fun z => (List.cons.inj (h z)).1, fine_nil fun z => (List.cons.inj (h z)).2⟩
  | [], _, _ | _ :: _, [], _ => by simp [Fine]

/-! ## A call -/

/-- What `Obeys` says of the result of a call. -/
structure Result (μ : Meaning) (x : List Val) (M : Mem) (y : Val) (N : Mem) : Prop where
  fits : μ.sig.Fits M x true
  fills : ∃ ins, Fills (μ.sig.inCells M x) ins
  pre : ∀ ins, Fills (μ.sig.inCells M x) ins → μ.pre ins
  value : if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ y = .int n else y = .unset
  size : N.size = M.size
  extent : N.extent = M.extent
  cell : ∀ b o, N.cell b o = M.cell b o ∨ μ.sig.Writes x b o ∧ ∃ c, N.cell b o = .byte c

theorem result {R X f x y} (tame : Tame R X) (q : X f x M = some (y, N)) : ∃ μ, R f μ ∧ Result μ x M y N := by
  obtain ⟨μ, r, fits, a, b⟩ := tame.only f x M _ q
  obtain ⟨_, _, _, _, -, e, -, -, st, sz, fm, c⟩ := (tame.obeys f μ r).1 M x fits a b
  cases q.symm.trans e
  refine ⟨μ, r, fits, a, b, st, sz, funext fun b => ?_, c⟩
  have := congrArg (Option.map (·.1)) (fm b)
  simp only [form, Option.map_map] at this
  exact congrArg (·.getD 0) this

variable {μ μ' : Meaning} {x x' : List Val} {y y' : Val}

theorem Result.fit (h : Result μ x M y N) : Fit M μ.sig.params x := let ⟨l, _, e, _⟩ := h.fits; fit_of l e

theorem Result.inside (h : Result μ x M y N) : Inside (view M) (view N) := fun b o => (h.cell b o).imp_right fun ⟨_, c, e⟩ => by
  show o < M.extent b
  rw [← h.extent]
  refine Nat.lt_of_not_le fun le => ?_
  simp only [Mem.cell, Mem.extent] at e le
  cases z : N[b]? <;> simp only [z, Option.bind_none, Option.getD_none, reduceCtorEq, Option.bind_some, Option.map_some, Option.getD_some] at e le
  rw [Array.getElem?_eq_none le] at e; cases e

theorem mix_nil : mix m n [] = m := by simp [mix, Done.Has]

theorem Result.all (h : Result μ x M y N) (j : Covers (fun _ j => j) μ.sig.params x D) (d : ∀ e ∈ D, e ∈ E) (o : Covers (fun o _ => o) μ.sig.params x E) :
    mix (view M) (view N) E = view N := by
  simp only [mix, view, View.mk.injEq, h.size, h.extent, true_and]
  funext b i
  split
  · rfl
  rename_i c
  refine (h.cell b i).elim Eq.symm fun ⟨⟨_, _, _, _, _, _, p, s, w, hs, k⟩, _⟩ => absurd ⟨(p, s), ?_, k⟩ c
  exact (List.mem_append.1 hs).elim (o _ _ _ _ _ _ _ w s) fun z => d _ (j _ _ _ _ _ _ _ w s z)

theorem same_args {a} (v : Vals Γ a x) (v' : Vals Γ a x') (h : Same a x x') (z : a.any V.isHigh = false) : x = x' :=
  List.ext_getElem? fun i => by
    by_cases c : i < a.length
    · exact h i a[i] (List.getElem?_eq_getElem c) (by simpa using List.any_eq_false.1 z _ (List.getElem_mem c))
    · rw [List.getElem?_eq_none (by have := v.1; omega), List.getElem?_eq_none (by have := v'.1; omega)]

theorem run_sound {X f} {g : Row} {a z} (e : g.run a s = some z) (gp : g.params = μ.sig.params) (gs : g.status = μ.sig.status) (flow : g.flow.Ok μ)
    (loc : Local X f μ) (q : X f x M = some (y, N)) (q' : X f x' M' = some (y', N')) (r : Result μ x M y N) (r' : Result μ x' M' y' N')
    (h : Holds Γ s (view M)) (h' : Holds Γ s (view M')) (v : Vals Γ a x) (v' : Vals Γ a x') :
    z.2.vars = s.vars ∧ (∀ w, z.1.Is Γ w) ∧ (a.any V.isHigh = true → μ.sig.status = true → z.1 = .high) ∧
      Moves Γ s (view M) (view M') z.2 (view N) (view N') (Same a x x') (z.1.isHigh = false → y = y') ∧
      Keeps Γ (a.any V.isHigh = true) s (view M) z.2 (view N) := by
  obtain ⟨fill, loc⟩ := loc
  simp only [Row.run, gp, gs] at e
  generalize hs : (!a.any V.isHigh && sameLists s μ.sig.params a) = same at e
  generalize ha : (!(same && (inputs s (μ.sig.params.map Param.core) a).all (Nat.beq ·.1 0))) = all at e
  generalize hh : (bif all && same then _ else []) = hm at e
  obtain ⟨t, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e0
  have high : a.any V.isHigh = true → all = true ∧ hm = [] := fun c => by
    simp only [c, Bool.not_true, Bool.false_and] at hs
    subst hs; exact ⟨ha.symm, by simpa using hh.symm⟩
  let A := Equal Γ s (view M) (view M') ∧ Same a x x'
  have args : A → same = true → x = x' ∧ sameLists s μ.sig.params a = true := fun w c => by
    simp only [c, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact ⟨same_args v v' w.2 hs.1, hs.2⟩
  have calm : A → all = false → μ.sig.outCells N x y = μ.sig.outCells N' x' y' ∧ Evenly (view M) (view N) (view M') (view N') := fun w c => by
    simp only [c, Bool.not_eq_false', Bool.and_eq_true] at ha
    obtain ⟨rfl, lists⟩ := args w ha.1
    refine (loc M x y N r.fits q).2 M' y' N' r'.fits q' ?_ ((inputs_near w.1 h h' (fit_core r.fit) v (lists_core.trans lists)).1.eq ha.2)
    simp only [Sig.touched, (inputs_near w.1 h h' r.fit v lists).2]
  have fine : A → Fine all hm (μ.sig.outCells N x y) (μ.sig.outCells N' x' y') := fun w => by
    cases c : all && same <;> simp only [c, Bool.cond_true, Bool.cond_false] at hh <;> subst hh
    · exact fine_nil fun c => (calm w c).1
    simp only [Bool.and_eq_true] at c
    cases fl : g.flow _ _ with
    | none => exact fine_nil fun z => nomatch z.symm.trans c.1
    | some o =>
      obtain ⟨rfl, lists⟩ := args w c.2
      obtain ⟨k1, k2, k3⟩ := ((inputs_near w.1 h h' r.fit v lists).1.filled (u := fill x)).agree
      have ⟨_, f⟩ := r.fills
      have ⟨_, f'⟩ := r'.fills
      have f := filled_fill (u := fill x) f
      have f' := filled_fill (u := fill x) f'
      obtain ⟨b, p, l, c⟩ := (loc M x y N r.fits q).1 _ f.1 (r.pre _ f.2)
      obtain ⟨b', p', l', c'⟩ := (loc M' x y' N' r'.fits q').1 _ f'.1 (r'.pre _ f'.2)
      have sz := fills_sizes r.fits f.2
      have := flow _ _ o _ _ b b' fl (by rw [← sz, List.length_map, List.length_map, List.length_map]; exact k1) sz (fills_sizes r'.fits f'.2) k2 k3 p p' l l'
      rw [c, c']
      exact fine_agree (by rw [Option.getD_some, this.1, ← l, List.length_map]) (by simpa using congrArg List.length (l'.trans l.symm)) this.2
  obtain ⟨D, D', k1, c1, c1'⟩ := clobber_adv (Γ := Γ) (A := A) (D := []) (D' := []) r.inside r'.inside (fun c => (high c).1) (fun w c => (calm w c).2)
    e1 r.fit r'.fit v v' (·.2) (mix_nil ▸ h) (mix_nil ▸ h') fun _ => rfl
  obtain ⟨E, E', k2, c2, c2'⟩ := results_adv r.inside r'.inside e2 r.fit r'.fit v v' (·.2) k1.moves.one k1.moves.two high fine
  have k := k1.trans k2
  have mv := k.moves
  have kp := k.keeps
  rw [mix_nil, r.all c1 k2.sub c2] at mv kp
  rw [mix_nil, r'.all c1' k2.sub' c2'] at mv
  refine ⟨k.vars, fun _ => by cases all && μ.sig.status <;> trivial, fun c st => by simp [(high c).1, st],
    ⟨mv.one, mv.two, mv.top, mv.bad, fun e w => (mv.eq e ⟨e, w⟩).imp_right fun z => ⟨z.1, fun low => ?_⟩⟩, kp⟩
  have a := r.value
  have a' := r'.value
  cases st : μ.sig.status <;> simp only [st, ite_true, Bool.false_eq_true, ite_false] at a a'
  · rw [a, a']
  obtain ⟨n, lt, rfl⟩ := a
  obtain ⟨n', lt', rfl⟩ := a'
  have := (calm ⟨e, w⟩ (by cases all; rfl; simp [st, V.isHigh] at low)).1
  simp only [Sig.outCells, st, ite_true, Top.encode_word] at this
  have := congrArg Spec.Keccak.little (Top.cells_inj (List.cons.inj (List.append_inj' this rfl).2).1)
  rw [Top.little_of_word lt, Top.little_of_word lt'] at this
  rw [this]

/-- Two runs that follow different rows. -/
theorem apart_moves (k : Keeps Γ Hi s m t n) (k' : Keeps Γ Hi s m' t n') (a : Holds Γ t n) (a' : Holds Γ t n') (top : t.locs.length = s.locs.length) :
    Moves Γ s m m' t n n' Hi True := by
  refine ⟨a, a', top, fun ⟨j, o, i, h, real, f, ne⟩ => ?_, fun e hi => ?_⟩
  · obtain ⟨e, o', h', f'⟩ := k.fixed j o i h real f
    exact ⟨j, o', i, h', real, f', by rwa [e, (k'.fixed j o i h real f).1]⟩
  · refine (Classical.em _).imp_right fun good => ⟨⟨fun r o i h real d => ?_, fun x hx => ?_⟩, trivial⟩
    · have fixed : ∀ j, r = .arg j → o.fixed.testBit i = true → n.cell (Γ.at r) i = n'.cell (Γ.at r) i := fun j c f => by
        subst c; exact Classical.byContradiction fun ne => good ⟨j, o, i, h, real, f, ne⟩
      rcases k.low hi r o i h real d with ⟨j, c, f⟩ | ⟨o1, h1, d1, e1⟩
      · exact fixed j c f
      rcases k'.low hi r o i h real d with ⟨j, c, f⟩ | ⟨_, _, _, e2⟩
      · exact fixed j c f
      · exact e1.trans ((e.cells r o1 i h1 real d1).trans e2.symm)
    · exact (k.facts x hx).2.trans ((e.facts x (k.facts x hx).1).trans (k'.facts x hx).2.symm)

end Call
open Call

theorem rows_sound {R X rows f a l s outs x x' v m v' m' y n y' n'} (tame : Tame R X) (ok : Lists R rows) (hl : rows f a = some l)
    (h : runRows a s l none = some outs) (b : Both Γ s ⟨v, m⟩ ⟨v', m'⟩) (ha : Vals Γ a x) (ha' : Vals Γ a x')
    (q : X f x m = some (y, n)) (q' : X f x' m' = some (y', n')) :
    ∃ o ∈ outs, o.1.Is Γ (.ok [y]) ∧ o.1.Is Γ (.ok [y']) ∧
      Steps Γ s ⟨v, m⟩ ⟨v', m'⟩ o.2 ⟨v, n⟩ ⟨v', n'⟩ (Same a x x') (o.1.Same (.ok [y]) (.ok [y'])) := by
  obtain ⟨μ, hμ, r⟩ := result tame q
  obtain ⟨μ', hμ', r'⟩ := result tame q'
  obtain ⟨g, hg, gp, gs, fl⟩ := ok f a l μ hl hμ (admits_of r.fit ha)
  obtain ⟨g', hg', gp', gs', fl'⟩ := ok f a l μ' hl hμ' (admits_of r'.fit ha')
  obtain ⟨z1, z, e, rfl, w⟩ := (run_rows h).2 g hg (gp ▸ admits_of r.fit ha)
  obtain ⟨z2, z', e', c, w'⟩ := (run_rows h).2 g' hg' (gp' ▸ admits_of r'.fit ha')
  obtain rfl : z = z' := by simp only [List.cons.injEq, Prod.mk.injEq, Res.ok.injEq, and_true] at c; exact Prod.ext c.1 c.2
  obtain ⟨k1, k2, k3, k4, k5⟩ := run_sound e gp gs fl (tame.obeys f μ hμ).2 q q r r b.one b.one ha ha
  obtain ⟨j1, -, j3, j4, j5⟩ := run_sound e' gp' gs' fl' (tame.obeys f μ' hμ').2 q' q' r' r' b.two b.two ha' ha'
  have is : ∀ u, Res.Is Γ (.ok [z.1]) (.ok [u]) := fun u => ⟨_, rfl, rfl, fun i _ _ c d => by
    cases i <;> simp at c d; subst c d; exact w.1.1 _ (k2 _)⟩
  have one : ∀ {u u'}, (z.1.isHigh = false → u = u') → Same [z.1] [u] [u'] := fun k i _ c d => by
    cases i <;> simp at c ⊢; subst c; exact k d
  refine ⟨_, List.mem_singleton_self _, is y, is y', ?_⟩
  by_cases c : x = x'
  · subst c
    cases tame.one f μ μ' m m' x hμ hμ' r.fits r'.fits
    obtain ⟨-, -, -, k, -⟩ := run_sound e gp gs fl (tame.obeys f μ hμ).2 q q' r r' b.one b.two ha ha'
    have st : Steps Γ s ⟨v, m⟩ ⟨v', m'⟩ z1.2 ⟨v, n⟩ ⟨v', n'⟩ (Same a x x) (z1.1.isHigh = false → y = y') :=
      ⟨k.mono (·.2) fun u d => ⟨k1 ▸ u.1, d⟩, k1 ▸ b.vars, k1 ▸ b.vars'⟩
    exact (st.trans (w.2.1 _ _ st.both) fun _ _ => trivial).mono id fun _ d => one fun u => d.1 (w.1.2 u)
  · have s1 := w.2.1 ⟨v, n⟩ ⟨v, n⟩ ⟨k4.one, k4.one, k1 ▸ b.vars, k1 ▸ b.vars⟩
    have s2 := w'.2.1 ⟨v', n'⟩ ⟨v', n'⟩ ⟨j4.one, j4.one, j1 ▸ b.vars', j1 ▸ b.vars'⟩
    have high : Same a x x' → a.any V.isHigh = true := fun u => by
      cases d : a.any V.isHigh
      · exact absurd (same_args ha ha' u d) c
      · rfl
    refine ⟨(apart_moves (k5.trans (w.2.2.2 _ _)) (j5.trans (w'.2.2.2 _ _)) s1.mem.one s2.mem.one (s1.mem.top.trans k4.top)).mono (fun u => high u.2)
      fun u _ => ⟨(k1 ▸ u.1 : Same z1.2.vars _ _).le w.2.2.1, one fun d => ?_⟩, s1.vars, s2.vars⟩
    have t := r.value
    have t' := r'.value
    cases p : μ.sig.status
    · cases p' : μ'.sig.status
      · simp only [p, p', Bool.false_eq_true, ite_false] at t t'; rw [t, t']
      · have := w'.1.2 d; rw [j3 (high u.2) p'] at this; cases this
    · have := w.1.2 d; rw [k3 (high u.2) p] at this; cases this

end PQ.Left
