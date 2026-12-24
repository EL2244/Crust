import NistP.Small.Step.Seg
/-! # The operations of Check/Step do what those of the language do, in two runs -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint
variable {α β : Type} {st : Bool} {nD : ℕ}

/-! ## Numbers -/

theorem slowly_eq {ρ} (o t a b) (k : ℕ → Option ρ) : slowly o t a b k = (o.eval t a b).bind k := by unfold slowly; cases o.eval t a b <;> simp [force_eq]
theorem val_plain {t : Ty} {a : ℕ} (h : t.signed = false ∨ 2 * a < 2 ^ t.bits) : t.val a = a := by
  unfold Ty.val; rw [if_neg]; rintro ⟨c, d⟩; rcases h with h | h <;> [simp [h] at c; omega]
theorem pat_nat (t : Ty) (a : ℕ) : t.pat a = a % 2 ^ t.bits := by unfold Ty.pat; norm_cast
theorem two_pred {n : ℕ} (h : n ≠ 0) : 2 ^ n = 2 * 2 ^ n.pred := by cases n <;> [omega; simp [Nat.pow_succ, Nat.mul_comm]]

theorem fitting_eq {ρ} {o t f a b} {k : ℕ → Option ρ} (n : t.bits ≠ 0) (h : o.eval t a b = t.fit (f a b : ℕ)) : (fitting o t f).run a b k = (o.eval t a b).bind k := by
  unfold fitting
  cases w : t.wraps <;> simp only [cond_true, cond_false, force_eq]
  · plainly
    split
    · rename_i c
      have c : f a b < 2 ^ t.bits.pred := c
      have := two_pred n
      rw [h, Ty.fit, pat_nat, Nat.mod_eq_of_lt (by omega), val_plain (.inr (by omega)), if_pos (.inr rfl)]; rfl
    · exact slowly_eq ..
  · rw [h, Ty.fit, if_pos (.inl w), pat_nat]; rfl

theorem plainOp_eq {ρ} {o} {t : Ty} {a b : ℕ} {k : ℕ → Option ρ} (n : t.bits ≠ 0) (ha : t.val a = a) (hb : t.val b = b) : (plainOp o t).run a b k = (o.eval t a b).bind k := by
  cases o <;> simp only [plainOp, slowly_eq]
  · exact fitting_eq n (by simp [Op.eval, ha, hb])
  · plainly; split
    · exact fitting_eq n (by simp only [Op.eval, ha, hb]; congr 1; show _ = ((a - b : ℕ) : Int); omega)
    · rfl
  · exact fitting_eq n (by simp [Op.eval, ha, hb])
  · plainly; split
    · exact fitting_eq n (by simp only [Op.eval, ha]; rw [if_pos ⟨‹_›, .inr (by omega)⟩]; congr 1; show _ = ((a <<< b : ℕ) : Int); simp [Nat.shiftLeft_eq])
    · simp [Op.eval, *]
  · plainly; split
    · simp only [Op.eval, ha, force_eq, if_pos ‹_›, Option.bind_some]; rw [show (a : Int) >>> b = (a >>> b : ℕ) from rfl, pat_nat]; rfl
    · simp [Op.eval, *]
  all_goals plainly; simp only [Op.eval, ha, hb, Option.bind_some]; split <;> simp [*]

theorem opOf_eq {ρ} (o t a b) (k : ℕ → Option ρ) : (opOf o t).run a b k = (o.eval t a b).bind k := by
  have main : (bif Nat.beq t.bits 0 then (⟨slowly o t⟩ : Once _) else bif t.signed then ⟨fun a b k => bif Nat.blt (Nat.lor a b) (Nat.pow 2 (Nat.pred t.bits)) then (plainOp o t).run a b k else slowly o t a b k⟩
      else plainOp o t).run a b k = (o.eval t a b).bind k := by
    plainly
    split <;> [exact slowly_eq ..; rename_i n]
    split
    · dsimp only; split <;> [rename_i c; exact slowly_eq ..]
      have c : a ||| b < 2 ^ t.bits.pred := c
      have := two_pred n
      have := @Nat.left_le_or a b; have := @Nat.right_le_or a b
      exact plainOp_eq n (val_plain (.inr (by omega))) (val_plain (.inr (by omega)))
    · exact plainOp_eq n (val_plain (.inl (by simp_all))) (val_plain (.inl (by simp_all)))
  cases o <;> simp only [opOf] <;> first | exact main | rfl | (plainly; simp only [Op.eval, Option.bind_some]; clear main; split <;> rename_i c <;> first | (subst c; simp) | (rw [beq_false_of_ne c]; rfl) | (rw [bne, beq_false_of_ne c]; rfl))

theorem opBy_eq {ρ} (o t a b) (k : ℕ → Option ρ) : (opBy o t b).run a k = (opOf o t).run a b k := by
  unfold opBy
  split <;> [skip; skip; rfl] <;> plainly <;> split <;> try rfl
  all_goals rename_i h; have : t.bits ≠ 0 := by omega
  all_goals simp_all [opOf, plainOp, fitting]

theorem castOf_eq (s t a) : (castOf s t).run a = t.pat (s.val a) := by
  unfold castOf; plainly
  split
  · dsimp only; split
    · rw [val_plain (.inr ‹_›), pat_nat]; rfl
    · rfl
  · rw [val_plain (.inl (by simp_all)), pat_nat]; rfl

theorem stepOf_some {ρ} {size t o i} {k : ℕ → Option ρ} {g} (h : (stepOf size t).run o i k = some g) : ∃ r : ℕ, o + size * t.val i = r ∧ k r = some g := by
  have far (h : farther size t o i k = some g) : ∃ r : ℕ, o + size * t.val i = r ∧ k r = some g := by
    unfold farther at h; split at h <;> [exact ⟨_, ‹_›, force_eq .. ▸ h⟩; cases h]
  unfold stepOf at h
  split at h <;> [plainly at h; exact far h]
  rename_i n
  split at h <;> dsimp only at h
  · split at h <;> [rw [force_eq] at h; exact far h]
    exact ⟨_, by rw [val_plain (.inr ‹_›)]; simp, h⟩
  · rw [force_eq] at h; exact ⟨_, by rw [val_plain (.inl (by simp_all))]; simp, h⟩

/-! ## Variables -/

namespace Oct
variable {ρ : Type}
theorem get_all (x : α) (i) : (get i).run (all x) = x := by unfold get; split <;> rfl
theorem get_map (k : α → α) (i t) : (get i).run (map k t) = k ((get i).run t) := by unfold get; split <;> rfl
def put (i : ℕ) (x : α) (t : Oct α) : Oct α := (set i).run x t id
theorem set_eq (i x) (t : Oct α) (k : Oct α → ρ) : (set i).run x t k = k (put i x t) := by unfold put set; split <;> rfl
theorem change_eq {i} {m : α → (α → ρ) → ρ} {f : α → α} (h : ∀ x k, m x k = k (f x)) (t k) : (change i).run m t k = k (put i (f ((get i).run t)) t) := by
  unfold put change set get; split <;> exact h ..
theorem get_set {i j} (hi : i < 8) (hj : j < 8) (x) (t : Oct α) : (get j).run (put i x t) = if j = i then x else (get j).run t := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals (obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega) <;> rfl
end Oct
theorem digit_eq (k i : ℕ) : digit k i = k / 2 ^ (3 * i) % 8 := by unfold digit; rw [low]; exact congrArg (· % 8) (Nat.shiftRight_eq_div_pow ..)

theorem getter_nil [Inhabited α] (x) : (getter x).run (.nil : Many α) = default := by
  unfold getter; plainly; repeat' split
  all_goals simp only [Many.nil, Oct.get_all]
theorem setter_eq {ρ} (x v) (t : Many α) (k : Many α → ρ) : (setter x).run v t k = k (t.set x v) := by
  unfold Many.set setter; plainly
  repeat' split
  · simp only [Oct.set_eq, id]
  · simp only [Oct.change_eq (Oct.set_eq _ v), id]
  · simp only [Oct.change_eq (Oct.change_eq (Oct.set_eq _ v)), id]
  · simp only [Oct.change_eq (Oct.change_eq (Oct.change_eq (Oct.set_eq _ v))), id]
  · rfl
theorem Many.get_set [Inhabited α] (t : Many α) {x} (j v) (h : x < 4680) : (t.set x v).get j = if j = x then v else t.get j := by
  have d (k i) : digit k i < 8 := by rw [digit_eq]; omega
  unfold Many.get Many.set getter setter; plainly
  by_cases x < 8 <;> by_cases x < 72 <;> by_cases x < 584 <;> by_cases j < 8 <;> by_cases j < 72 <;> by_cases j < 584 <;> by_cases j < 4680 <;> try omega
  all_goals simp only [*, if_true, if_false, Oct.change_eq (Oct.change_eq (Oct.change_eq (Oct.set_eq _ v))), Oct.change_eq (Oct.change_eq (Oct.set_eq _ v)), Oct.change_eq (Oct.set_eq _ v), Oct.set_eq, id]
  all_goals first | (rw [if_neg (by omega)]; done) | (rw [Oct.get_set ‹_› ‹_›]) | skip
  all_goals
    simp only [Oct.get_set (d ..) (d ..), apply_ite (Oct.get _).run]
    repeat' split
    all_goals first | (simp only [digit_eq] at *; omega) | (simp only [*]; done) | (with_reducible rfl)
theorem get_map {f : V → V} (h : f default = default) (n t i) : (Many.map f n t).get i = f (t.get i) ∨ n ≤ i ∧ (Many.map f n t).get i = t.get i := by
  unfold Many.get getter Many.map; plainly
  repeat' split
  all_goals first | (refine .inr ⟨?_, rfl⟩; omega) | (left; simp only [Oct.get_map, h])

/-! ## The relation between a state and two runs -/

def V.R (v : V) (x y : Val) : Prop := v.toA.R x y
def Fit (m : Mem) (b : ℕ) (B : Blk) : Prop := m.extent b = B.size ∧ m.opened b = B.writable ∧ ∀ o al, B.align % al = 0 → o % al = 0 → m.aligned b o al = true

structure Mems (st : Bool) (nD : ℕ) (h : Heap) (x y : Mem) : Prop where
  size : h.top = x.size ∧ h.top = y.size
  room : h.top ≤ room
  low : nD ≤ h.top
  cells : ∀ b < h.top, ∀ o, ((h.t.get b).cell o).R (x.cell b o) (y.cell b o)
  fixed : ∀ b < nD, x.opened b = false ∧ y.opened b = false ∧ x.extent b = (h.t.get b).size ∧ y.extent b = (h.t.get b).size
  shape : st = true → ∀ b < h.top, Fit x b (h.t.get b) ∧ Fit y b (h.t.get b)

def Holds (nv : ℕ) (t : Vars) (x y : Array Val) : Prop := x.size = nv ∧ y.size = nv ∧ nv ≤ 4680 ∧ ∀ i, (t.get i).R (x.getD i .unset) (y.getD i .unset)

structure Rel (st : Bool) (nD : ℕ) (s : S) (x y : State) : Prop where
  vars : Holds s.nv s.vars x.vars y.vars
  mem : Mems st nD s.heap x.mem y.mem
  seen : x.seen = y.seen

abbrev Result (α : Type) := Option (Except Jump α × State)
/-- Both runs end with values; or one is stuck, if not strict. -/
def Ends (st : Bool) (Q : α → State → α → State → Prop) (rx ry : Result α) : Prop :=
  st = false ∧ (rx = none ∨ ry = none) ∨ ∃ u x v y, rx = some (.ok u, x) ∧ ry = some (.ok v, y) ∧ Q u x v y

namespace Ends
variable {Q : α → State → α → State → Prop} {Q' : β → State → β → State → Prop} {x y : State}
theorem ok {u v} (h : Q u x v y) : Ends st Q (some (.ok u, x)) (some (.ok v, y)) := .inr ⟨_, _, _, _, rfl, rfl, h⟩
theorem mono {Q2 rx ry} (h : Ends st Q rx ry) (k : ∀ u x v y, Q u x v y → Q2 u x v y) : Ends st Q2 rx ry := h.imp id fun ⟨u, x, v, y, a, b, c⟩ => ⟨u, x, v, y, a, b, k _ _ _ _ c⟩
theorem bind {m m' : M α} {f g : α → M β} (h : Ends st Q (m x) (m' y)) (k : ∀ u x v y, Q u x v y → Ends st Q' (f u x) (g v y)) : Ends st Q' ((m >>= f) x) ((m' >>= g) y) := by
  rw [bind_run, bind_run]
  rcases h with ⟨a, e | e⟩ | ⟨u, x', v, y', e1, e2, q⟩
  · rw [e]; exact .inl ⟨a, .inl rfl⟩
  · rw [e]; exact .inl ⟨a, .inr rfl⟩
  · rw [e1, e2]; exact k _ _ _ _ q
theorem must {o p : Option α} {f g : α → M β} (h : st = true → o.isSome ∧ p.isSome) (k : ∀ a b, o = some a → p = some b → Ends st Q' (f a x) (g b y)) :
    Ends st Q' ((Edge.must o >>= f) x) ((Edge.must p >>= g) y) := by
  rw [bind_run, bind_run]
  cases o
  · exact .inl ⟨by cases st <;> simp_all, .inl rfl⟩
  cases p
  · exact .inl ⟨by cases st <;> simp_all, .inr rfl⟩
  exact k _ _ rfl rfl
theorem some' {a b : α} {f g : α → M β} (k : Ends st Q' (f a x) (g b y)) : Ends st Q' ((Edge.must (some a) >>= f) x) ((Edge.must (some b) >>= g) y) := by rw [bind_run, bind_run]; exact k
theorem need {c d : Mem → Bool} {f g : Unit → M β} (h : st = true → c x.mem = true ∧ d y.mem = true) (k : c x.mem = true → d y.mem = true → Ends st Q' (f () x) (g () y)) :
    Ends st Q' ((Edge.need c >>= f) x) ((Edge.need d >>= g) y) := by
  rw [bind_run, bind_run]
  simp only [Edge.need, act_run]
  by_cases a : c x.mem = true
  · by_cases b : d y.mem = true
    · simpa only [a, b, if_true, Option.map_some] using k a b
    · exact .inl ⟨by cases st <;> simp_all, .inr (by simp [b])⟩
  · exact .inl ⟨by cases st <;> simp_all, .inl (by simp [a])⟩
theorem see {l l'} {f g : Unit → M β} (k : Ends st Q' (f () { x with seen := l.reverse ++ x.seen }) (g () { y with seen := l'.reverse ++ y.seen })) :
    Ends st Q' ((Edge.see l >>= f) x) ((Edge.see l' >>= g) y) := by rw [bind_run, bind_run]; exact k
end Ends

theorem Rel.see {s x y} (h : Rel st nD s x y) (l : List Event) : Rel st nD s { x with seen := l ++ x.seen } { y with seen := l ++ y.seen } := ⟨h.vars, h.mem, by rw [h.seen]⟩

/-- What the continuation is given stands for the results. -/
def After (st : Bool) (nD : ℕ) (go : Go) (g : Next) (u : Val) (x : State) (v : Val) (y : State) : Prop := ∃ r s, go r s = some g ∧ r.R u v ∧ Rel st nD s x y
def Does (st : Bool) (nD : ℕ) (c : S → R) (m m' : M Val) : Prop := ∀ s go g x y, Rel st nD s x y → c s go = some g → Ends st (After st nD go g) (m x) (m' y)

theorem V.R.int {n x y} (h : (V.int n).R x y) : x = .int n ∧ y = .int n := h
theorem V.R.ptr {n x y} (h : (V.ptr n).R x y) : x = .ptr n ∧ y = .ptr n := h
theorem of_toA (v : Val) : (V.of v).toA = .known v := by cases v <;> rfl
theorem ofA_toA (v : A Val) : (V.ofA v).toA = v := by cases v <;> first | rfl | exact of_toA _
theorem open_toA (v : V) : v.toA.open = v.open := by cases v <;> rfl
theorem level_toA (c : Bool) : (V.level c).toA = level c := by cases c <;> rfl
theorem outlive_toA (b) (v : V) : (v.outlive b).toA = outlive b v.toA := by
  cases v <;> try rfl
  rename_i p
  by_cases h : p.blk < b
  · simp [V.outlive, V.toA, outlive, Val.outlive, Val.before, h, show Nat.blt p.blk b = true by simpa using h]
  · simp [V.outlive, V.toA, outlive, Val.outlive, Val.before, h, show Nat.blt p.blk b = false by simpa [← Nat.blt_eq] using h]
theorem V.R.outlive {v : V} {x y} (h : v.R x y) (b) : (v.outlive b).R (x.outlive b) (y.outlive b) := by unfold V.R; rw [outlive_toA]; exact outlive_R h

theorem get_some {h : Heap} {b B} (e : h.get b = some B) : b < h.top ∧ B = h.t.get b := by
  unfold Heap.get at e; plainly at e; split at e <;> cases e; exact ⟨‹_›, rfl⟩
theorem set_get {h : Heap} {b c B} (hb : b < room) (_ : c < room) : (h.set b B).t.get c = if c = b then B else h.t.get c :=
  Many.get_set _ _ _ hb

theorem ok_iff {B : Blk} {p n al} (h : B.ok p n al = true) : p.lo ≤ p.off ∧ p.off + n ≤ p.hi ∧ p.hi ≤ B.size ∧ B.align % al = 0 ∧ p.off % al = 0 := by
  unfold Blk.ok at h; plainly at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem ok_of_ok8 {B : Blk} {p} (h : B.ok8 p = true) : B.ok p 8 8 = true := by
  unfold Blk.ok8 at h; unfold Blk.ok; plainly at h; plainly
  split at h <;> [split at h <;> [split at h <;> [skip; cases h]; cases h]; cases h]
  have e : (B.align ||| p.off) % 2 ^ 3 = 0 := Nat.eq_of_beq_eq_true h
  rw [Nat.or_mod_two_pow] at e
  exact ⟨⟨⟨⟨‹_›, ‹_›⟩, ‹_›⟩, (Nat.or_eq_zero_iff.1 e).1⟩, (Nat.or_eq_zero_iff.1 e).2⟩
theorem Mems.ok {h x y} (M : Mems st nD h x y) {p n al} (hb : p.blk < h.top) (o : (h.t.get p.blk).ok p n al = true) (s : st = true) : x.ok p n al = true ∧ y.ok p n al = true := by
  obtain ⟨a, b, c, d, e⟩ := ok_iff o
  obtain ⟨f, g⟩ := M.shape s _ hb
  exact ⟨(Mem.ok_iff ..).2 ⟨M.size.1 ▸ hb, a, b, f.1 ▸ c, f.2.2 _ _ d e⟩, (Mem.ok_iff ..).2 ⟨M.size.2 ▸ hb, a, b, g.1 ▸ c, g.2.2 _ _ d e⟩⟩

theorem Mems.read {h x y} (M : Mems st nD h x y) {p : Ptr} (hb : p.blk < h.top) (n) : Lists .unset ((h.t.get p.blk).read p.off n) (x.read p n) (y.read p n) :=
  ⟨by simp, by simp, fun i => by
    by_cases c : i < n
    · rw [Blk.getD_read _ _ _ _ c]; simpa [Mem.read, c] using M.cells _ hb (p.off + i)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; trivial⟩

theorem Mems.wrote {h x y} (M : Mems st nD h x y) {p : Ptr} (hb : p.blk < h.top) {C f} {lx ly : List Cell} {n} (w : (h.t.get p.blk).Wrote C p.off (p.off + n) f) (h1 : lx.length = n) (h2 : ly.length = n)
    (r : ∀ i < n, (f (p.off + i)).R (lx.getD i .unset) (ly.getD i .unset)) (ex : p.off + n ≤ x.extent p.blk) (ey : p.off + n ≤ y.extent p.blk) :
    Mems st nD (h.set p.blk C) (x.write p lx) (y.write p ly) := by
  have rm := M.room
  have g {c} (hc : c < h.top) := set_get (h := h) (b := p.blk) (c := c) (B := C) (by omega) (by omega)
  have like {c} (hc : c < h.top) : (h.t.get c).Like ((h.set p.blk C).t.get c) := by rw [g hc]; split <;> [subst_vars; exact ⟨rfl, rfl, rfl⟩]; exact w.1
  refine ⟨by simpa [Heap.set] using M.size, rm, M.low, fun b hb' o => ?_, fun b hb' => ?_, fun s b hb' => ?_⟩
  · rw [g hb', Mem.cell_write, Mem.cell_write, h1, h2]
    split
    · subst b
      rw [w.2]
      by_cases k : p.off ≤ o ∧ o < p.off + n
      · rw [if_pos (c := _ ∧ _ ∧ _ ∧ o < x.extent _) ⟨rfl, k.1, by omega, by omega⟩, if_pos (c := _ ∧ _ ∧ _ ∧ o < y.extent _) ⟨rfl, k.1, by omega, by omega⟩]
        split
        · simpa [show p.off + (o - p.off) = o by omega] using r (o - p.off) (by omega)
        · rw [Blk.cell_eq, if_neg (by omega)]; trivial
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact M.cells _ hb o
    · rw [if_neg (by tauto), if_neg (by tauto)]; exact M.cells _ hb' o
  · simpa only [Mem.opened_write, Mem.extent_write, (like (Nat.lt_of_lt_of_le hb' M.low)).1] using M.fixed b hb'
  · obtain ⟨a, c, d⟩ := like hb'
    simpa only [Fit, Mem.opened_write, Mem.extent_write, Mem.aligned_write, a, c, d] using M.shape s b hb'

theorem fetch_ends {s x y} (R : Rel st nD s x y) {p n al} (hb : p.blk < s.heap.top) (o : (s.heap.t.get p.blk).ok p n al = true) {Q : β → State → β → State → Prop} {f g : List Cell → M β}
    (k : ∀ x' y', Rel st nD s x' y' → x'.mem = x.mem → y'.mem = y.mem → Ends st Q (f (x.mem.read p n) x') (g (y.mem.read p n) y')) : Ends st Q ((fetch p n al >>= f) x) ((fetch p n al >>= g) y) := by
  simp only [fetch, bind_assoc]
  refine .need (R.mem.ok hb o) fun _ _ => .see ?_
  rw [bind_run, bind_run]
  exact k _ _ (R.see _) rfl rfl

theorem put_ends {s x y} (R : Rel st nD s x y) {p n al C f} {lx ly : List Cell} (hb : p.blk < s.heap.top) (o : (s.heap.t.get p.blk).ok p n al = true) (wr : (s.heap.t.get p.blk).writable = true)
    (w : (s.heap.t.get p.blk).Wrote C p.off (p.off + n) f) (h1 : lx.length = n) (h2 : ly.length = n) (r : ∀ i < n, (f (p.off + i)).R (lx.getD i .unset) (ly.getD i .unset))
    (old : st = true → lx.all (·.before (p.blk + 1)) = true ∧ ly.all (·.before (p.blk + 1)) = true) {Q : β → State → β → State → Prop} {f g : Unit → M β}
    (k : ∀ x' y', Rel st nD { s with heap := s.heap.set p.blk C } x' y' → Ends st Q (f () x') (g () y')) : Ends st Q ((Edge.put p lx al >>= f) x) ((Edge.put p ly al >>= g) y) := by
  simp only [Edge.put, bind_assoc, h1, h2]
  refine .need (fun c => ?_) fun a b => .see ?_
  · have := R.mem.ok hb o c; have := R.mem.shape c _ hb; have := old c
    simp_all [Mem.room_iff, Fit]
  rw [bind_run, bind_run]
  simp only [Bool.and_eq_true, Mem.room_iff, Mem.ok_iff] at a b
  exact k _ _ ⟨R.vars, R.mem.wrote hb w h1 h2 r (by omega) (by omega), by simp [R.seen]⟩

/-! ## Loads and stores -/

theorem loaded_R {l x y r} (L : Lists .unset l x y) (e : loaded l = some r) :
    (∀ v, r = .known v → decode x = some v ∧ decode y = some v) ∧ ∀ u w, decode x = some u → decode y = some w → r.R u w := by
  unfold loaded at e
  split at e
  · obtain ⟨rfl, rfl⟩ := lists_known L ‹_›
    obtain ⟨v, d, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨fun _ h => by cases h; exact ⟨d, d⟩, fun u w a b => by rw [d] at a b; cases a; cases b; exact ⟨rfl, rfl⟩⟩
  · cases e; exact ⟨fun _ h => by revert h; cases l.all A.open <;> simp [level], fun u w a b => level_R fun o => by have := lists_open L o; simp_all⟩

/-- r is what the n cells say. -/
def Loads (n : ℕ) (c : ℕ → A Cell) (r : V) : Prop := ∀ x y : List Cell, x.length = n → y.length = n → (∀ i < n, (c i).R (x.getD i .unset) (y.getD i .unset)) →
  (∀ v, r.toA = .known v → decode x = some v ∧ decode y = some v) ∧ ∀ u w, decode x = some u → decode y = some w → r.R u w

theorem Loads.known {n c} {r : V} {v l} (hr : r.toA = .known v) (hl : l.length = n) (d : decode l = some v) (h : ∀ i < n, c i = .known (l.getD i .unset)) : Loads n c r := fun x y hx hy k => by
  obtain rfl : x = l := Mem.list_ext_getD (by omega) fun i hi => by have := k i (by omega); rw [h i (by omega)] at this; exact this.1
  obtain rfl : y = x := Mem.list_ext_getD (by omega) fun i hi => by have := k i (by omega); rw [h i (by omega)] at this; exact this.2
  exact ⟨fun u e => by rw [hr] at e; cases e; exact ⟨d, d⟩, fun u w a b => by rw [d] at a b; cases a; cases b; unfold V.R; rw [hr]; exact ⟨rfl, rfl⟩⟩
theorem Loads.pub {n c} (h : ∀ i < n, c i = .pub) : Loads n c .pub := fun x y hx hy k => by
  obtain rfl : x = y := Mem.list_ext_getD (by omega) fun i hi => by have := k i (by omega); rw [h i (by omega)] at this; exact this
  exact ⟨nofun, fun u w a b => by rw [a] at b; cases b; rfl⟩
theorem Loads.sec {n c} : Loads n c .sec := fun _ _ _ _ _ => ⟨nofun, fun _ _ _ _ => trivial⟩
theorem Loads.slow {B : Blk} {o n r} (e : (loaded (B.read o n)).map V.ofA = some r) : Loads n (fun i => B.cell (o + i)) r := fun x y hx hy k => by
  obtain ⟨a, e', rfl⟩ := Option.map_eq_some_iff.1 e
  unfold V.R; rw [ofA_toA]
  refine loaded_R ⟨by simp [hx], by simp [hy], fun i => ?_⟩ e'
  by_cases c : i < n
  · rw [Blk.getD_read _ _ _ _ c]; exact k i c
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; trivial
theorem Loads.num {n c z} (h : ∀ i < n, c i = .known (.byte (UInt8.ofNat (z >>> (8 * i))))) : Loads n c (.int (z % 256 ^ n)) :=
  .known (l := bytes (le n z)) rfl (by simp) (by rw [decode_bytes, unle_le]) fun i hi => by rw [h i hi]; simp [bytes, le, hi]

theorem load_spec {B : Blk} {o n r} (e : B.load o n = some r) (h : o + n ≤ B.size) : Loads n (fun i => B.cell (o + i)) r := by
  unfold Blk.load at e; plainly at e
  split at e <;> [rename_i c; exact .slow e]
  have at' (i) (hi : i < n) : B.cell (o + i) = (B.t.get (o / 8)).cell (o % 8 + i) := by rw [Blk.cell_eq, if_pos (by omega), show (o + i) / 8 = o / 8 by omega, show (o + i) % 8 = o % 8 + i by omega]
  split at e <;> rename_i w <;> [cases e; cases e; cases e; skip; exact .slow e]
  · exact .num fun i hi => by rw [at' i hi, w, Word.cell, Nat.mul_add, Nat.shiftRight_add]; rfl
  · exact .pub fun i hi => by rw [at' i hi, w]; rfl
  · exact .sec
  · split at e <;> cases e
    rename_i mask k
    refine .num fun i hi => ?_
    have k : (mask >>> (o % 8)) &&& (2 ^ n - 1) = 2 ^ n - 1 := k
    have := congrArg (·.testBit i) k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true] at this
    rw [at' i hi, w, Word.cell, this, Nat.mul_add, Nat.shiftRight_add]; rfl
theorem load8_spec {B : Blk} {o r} (e : B.load8 o = some r) (h : o + 8 ≤ B.size) (a : o % 8 = 0) : Loads 8 (fun i => B.cell (o + i)) r := by
  unfold Blk.load8 at e; plainly at e
  have at' (i) (hi : i < 8) : B.cell (o + i) = (B.t.get (o / 8)).cell i := by rw [Blk.cell_eq, if_pos (by omega), show (o + i) / 8 = o / 8 by omega, show (o + i) % 8 = i by omega]
  split at e <;> rename_i w <;> [cases e; cases e; cases e; cases e; cases e; exact .slow e]
  · exact .num (n := 8) fun i hi => by rw [at' i hi, w]; rfl
  · rename_i v
    exact .known (l := Edge.parts v) (of_toA v) rfl (by simp [Edge.parts, decode, List.range_succ]) fun i hi => by rw [at' i hi, w]; simp [Edge.parts, hi, Word.cell]
  · exact .pub fun i hi => by rw [at' i hi, w]; rfl
  · exact .sec

/-- The cells f from o on stand for v, in n bytes. -/
def Stores (n o : ℕ) (f : ℕ → A Cell) (v : V) : Prop := ∀ u w, v.R u w →
  (∀ k, v.toA = .known k → (encode n k).isSome) ∧ ∀ lx ly, encode n u = some lx → encode n w = some ly → ∀ i < n, (f (o + i)).R (lx.getD i .unset) (ly.getD i .unset)

theorem store_slow {B C : Blk} {o n} {v : V} (e : (stored n v.toA).map (B.write o) = some C) : ∃ f, B.Wrote C o (o + n) f ∧ Stores n o f v := by
  obtain ⟨l, e', e⟩ := Option.map_eq_some_iff.1 e
  subst e
  have main : l.length = n ∧ Stores n o (fun j => l.getD (j - o) .sec) v := by
    unfold Stores V.R
    generalize v.toA = a at e'
    cases a
    · obtain ⟨k, d, rfl⟩ := Option.map_eq_some_iff.1 e'
      refine ⟨by simp [length_encode d], ?_⟩
      rintro u w ⟨rfl, rfl⟩
      refine ⟨fun _ h => by cases h; simp [d], fun lx ly a b i hi => ?_⟩
      rw [d] at a b; cases a; cases b
      have := length_encode d
      simp [show i < k.length by omega, A.R]
    all_goals
      cases e'
      exact ⟨by simp, fun u w r => ⟨nofun, fun lx ly a b i hi => by simpa [hi] using level_R fun o => by have := r.eq o; simp_all⟩⟩
  exact ⟨_, main.1 ▸ Blk.write_wrote l B o, main.2⟩
theorem bit_splice (y x s n j : ℕ) : (Blk.splice y x s n).testBit j = if s ≤ j ∧ j < s + n then x.testBit (j - s) else y.testBit j := by
  show ((y % 2 ^ s ||| (x % 2 ^ n) <<< s) ||| (y >>> (s + n)) <<< (s + n)).testBit j = _
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases a : j < s <;> by_cases b : j < s + n <;> simp [a, b, show ∀ h : s + n ≤ j, s + n + (j - (s + n)) = j by omega, show s ≤ j ↔ ¬ j < s by omega, show s + n ≤ j ↔ ¬ j < s + n by omega,
    show ¬ j < s → (j - s < n ↔ j < s + n) by omega] <;> omega
theorem byte_splice (y x o n i : ℕ) : UInt8.ofNat (Blk.splice y x (8 * o) (8 * n) >>> (8 * i)) = if o ≤ i ∧ i < o + n then UInt8.ofNat (x >>> (8 * (i - o))) else UInt8.ofNat (y >>> (8 * i)) := by
  split <;> apply UInt8.toNat_inj.1 <;> simp only [UInt8.toNat_ofNat'] <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, bit_splice] <;> by_cases h : j < 8 <;> simp only [h, decide_true, decide_false, Bool.true_and, Bool.false_and]
  · rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg (by omega)]
theorem store_spec {B C : Blk} {o n v} (e : B.store o n v = some C) : ∃ f, B.Wrote C o (o + n) f ∧ Stores n o f v := by
  unfold Blk.store at e
  split at e <;> [rename_i x; exact store_slow e]
  plainly at e
  split at e <;> [rename_i c; exact store_slow (v := .int x) e]
  have main {y mask} (h : ∀ i < 8, (B.t.get (o / 8)).cell i = (Word.few y mask).cell i) : ∃ f, B.Wrote (B.into o n x y mask) o (o + n) f ∧ Stores n o f (.int x) := by
    refine ⟨fun j => .known (.byte (UInt8.ofNat (x >>> (8 * (j - o))))), ?_, fun u w r => ⟨fun k e => by cases e; rfl, fun lx ly a b i hi => by obtain ⟨rfl, rfl⟩ := r; cases a; cases b; simp [hi, A.R]⟩⟩
    simp only [Blk.into, force_eq, Blk.put]; plainly
    obtain ⟨l, w⟩ := B.word_set (o / 8) (if Blk.splice mask 255 (o % 8) n = 255 then .num (Blk.splice y x (8 * (o % 8)) (8 * n)) else .few (Blk.splice y x (8 * (o % 8)) (8 * n)) (Blk.splice mask 255 (o % 8) n)) (by omega)
    refine ⟨l, fun j => ?_⟩
    rw [w]; dsimp only
    split <;> [rename_i k; rw [if_neg (by omega)]]
    have full (i) (hi : i < 8) : Nat.testBit 255 i = true := by simpa using (Nat.testBit_two_pow_sub_one 8 i).trans (decide_eq_true hi)
    have : (if Blk.splice mask 255 (o % 8) n = 255 then Word.num (Blk.splice y x (8 * (o % 8)) (8 * n)) else .few (Blk.splice y x (8 * (o % 8)) (8 * n)) (Blk.splice mask 255 (o % 8) n)).cell (j % 8) =
        (Word.few (Blk.splice y x (8 * (o % 8)) (8 * n)) (Blk.splice mask 255 (o % 8) n)).cell (j % 8) := by
      split <;> [rename_i e; rfl]
      simp only [Word.cell, e, full _ (show j % 8 < 8 by omega), cond_true]
    rw [this, Word.cell, bit_splice, byte_splice]
    by_cases q : o ≤ j ∧ j < o + n
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), full _ (by omega), show j % 8 - o % 8 = j - o by omega]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Blk.cell_eq, if_pos k.2.2, show j / 8 = o / 8 by omega, h _ (by omega)]; rfl
  split at e <;> rename_i w <;> [cases e; cases e; cases e; exact store_slow (v := .int x) e] <;> refine main fun i hi => ?_ <;> rw [w]
  · simp only [Word.cell, show Nat.testBit 255 i = true by simpa using (Nat.testBit_two_pow_sub_one 8 i).trans (decide_eq_true hi), cond_true]
  · simp [Word.cell]
theorem store8_spec {B C : Blk} {o v} (e : B.store8 o v = some C) (h : o + 8 ≤ B.size) (a : o % 8 = 0) : ∃ f, B.Wrote C o (o + 8) f ∧ Stores 8 o f v := by
  have put (w : Word) : B.Wrote (B.put o w) o (o + 8) fun j => w.cell (j % 8) := by
    have := B.word_set (o / 8) w (by omega)
    rwa [show 8 * (o / 8) = o by omega, ← eighth] at this
  have m (i) (hi : i < 8) : (o + i) % 8 = i := by omega
  cases v <;> cases e <;> refine ⟨_, put _, fun u w r => ⟨fun k e => by cases e <;> rfl, fun lx ly a b i hi => ?_⟩⟩ <;> simp only [m i hi]
  iterate 3 obtain ⟨rfl, rfl⟩ := r; cases a; cases b; simp [hi, Word.cell, A.R]
  · cases (r : _ = _); rw [a] at b; cases b; rfl
  · trivial

theorem encode_before {n b v l} (e : encode n v = some l) (h : v.before b = true) : l.all (·.before b) = true := by
  cases v <;> simp only [encode] at e <;> (try split at e) <;> cases e <;> simp_all [Cell.before]

end NistP.Small.Step
