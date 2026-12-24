import Model.Program
/-! Parts of rounds at their places in a log: products, linear parts and results as values. -/
namespace Threshold.Moulin.Val
open Lean.Grind MM MM.Pg
variable {F : Type} [Field F] {α β : Type}

/-- A place in a log: relations, products, and masks of the three kinds before it. -/
@[ext] structure Cur where
  (t p w o x : Nat)
instance : Add Cur := ⟨fun a b => ⟨a.t + b.t, a.p + b.p, a.w + b.w, a.o + b.o, a.x + b.x⟩⟩
theorem Cur.add_def (a b : Cur) : a + b = ⟨a.t + b.t, a.p + b.p, a.w + b.w, a.o + b.o, a.x + b.x⟩ := rfl
def Cur.mul (n : Nat) (a : Cur) : Cur := ⟨n * a.t, n * a.p, n * a.w, n * a.o, n * a.x⟩
def Cur.cnt (u : Cur) : Cnt := cnt3 u.w u.o u.x
/-- n products under working masks. -/
def w1 (n : Nat) : Cur := ⟨n, n, n, 0, 0⟩
def szS (l : List Sh) : Cur :=
  ⟨l.length, (l.map (·.2)).sum, l.countP (·.1 = some .W), l.countP (·.1 = some .O), l.countP (·.1 = some .X)⟩
def sz (l : List (Req F)) : Cur := szS (l.map Req.sh)
theorem szS_append (l m : List Sh) : szS (l ++ m) = szS l + szS m := by simp [szS, Cur.add_def]
theorem sz_append (l m : List (Req F)) : sz (l ++ m) = sz l + sz m := by simp only [sz, List.map_append, szS_append]
theorem sz_t (l : List (Req F)) : (sz l).t = l.length := by simp [sz, szS]
theorem szS_rep (n m : Nat) (k : Option Kind) : szS (List.replicate n (k, m)) =
    ⟨n, n * m, if k = some .W then n else 0, if k = some .O then n else 0, if k = some .X then n else 0⟩ := by
  simp [szS, List.countP_replicate]
theorem after_cnt (u : Cur) (l : List (Req F)) : after u.cnt (l.map Req.sh) = (u + sz l).cnt := by
  funext k; cases k <;> rfl
theorem alloc_append (c : Cnt) (l m : List (Req F)) : alloc c (l ++ m) = alloc c l ++ alloc (after c (l.map Req.sh)) m := by
  induction l generalizing c with
  | nil => simp [alloc, after_nil]
  | cons r l ih =>
    obtain ⟨g, kd⟩ := r
    cases kd <;> simp [alloc, ih, Req.sh, after_none, after_some]
/-- The number of products of a list of entries. -/
def pc (L : List (Ent F)) : Nat := (L.map (·.gate.prods.length)).sum
theorem pc_append (L M : List (Ent F)) : pc (L ++ M) = pc L + pc M := by simp [pc]
theorem pc_alloc (c : Cnt) (l : List (Req F)) : pc (alloc c l) = (sz l).p := by
  have := congrArg (fun x => (x.map (·.2)).sum) (sh_alloc c l)
  simpa [pc, sz, szS, Ent.sh, Function.comp_def] using this

section
variable (L : List (Ent F)) (σ : Pl → F) (zp : Nat → F)
/-- Product n, and the linear part less the mask of relation t. -/
def pvs : List (F × F) := L.flatMap fun e => e.gate.prods.map fun p => (p.1.eval σ, p.2.eval σ)
def PV (n : Nat) : F × F := (pvs L σ).getD n (0, 0)
def LV (t : Nat) : F := match L[t]? with | some e => e.rel.lin.eval σ | none => 0
/-- The requests l stand at u, and w gives their results. -/
def At (l : List (Req F)) (u : Cur) (w : Nat → A F) : Prop := ∃ pre post, L = pre ++ (alloc u.cnt l ++ post) ∧ pre.length = u.t ∧
  pc pre = u.p ∧ ∀ j, j < l.length → w j = wires L zp 0 (u.t + j)
/-- The program P runs from u to the end of the log, with the result o. -/
def CAt (P : Circ F α) (u : Cur) (o : α) : Prop := ∃ pre, L = pre ++ (P.run zp u.t u.cnt).1.flatten ∧ pre.length = u.t ∧
  pc pre = u.p ∧ o = (P.run zp u.t u.cnt).2
end
theorem length_pvs (L : List (Ent F)) (σ : Pl → F) : (pvs L σ).length = pc L := by simp [pvs, pc, List.length_flatMap]

variable {L : List (Ent F)} {σ : Pl → F} {zp : Nat → F} {u u' : Cur} {w : Nat → A F}
theorem CAt.cast {P : Circ F α} {o : α} (h : CAt L zp P u o) (e : u = u') : CAt L zp P u' o := e ▸ h
theorem CAt.start (P : Circ F α) (zp : Nat → F) : CAt (P.log zp) zp P ⟨0, 0, 0, 0, 0⟩ (P.out zp) := ⟨[], rfl, rfl, rfl, rfl⟩
theorem CAt.done {a o : α} (h : CAt L zp (.done a) u o) : o = a := let ⟨_, _, _, _, e⟩ := h; e
theorem CAt.then {b : Rnd F β} {f : β → Circ F α} {o : α} (h : CAt L zp (b.then f) u o) :
    ∃ w, At L zp b.reqs u w ∧ CAt L zp (f (b.k w)) (u + sz b.reqs) o := by
  obtain ⟨pre, e, h1, h2, h3⟩ := h
  simp only [Rnd.then, Circ.run, List.flatten_cons] at e h3
  refine ⟨wires (alloc u.cnt b.reqs) zp u.t, ⟨pre, _, e, h1, h2, fun j hj => ?_⟩, pre ++ alloc u.cnt b.reqs, ?_, ?_, ?_, ?_⟩
  · have : L[u.t + j]? = (alloc u.cnt b.reqs)[j]? := by
      rw [e, List.getElem?_append_right (by omega), h1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [length_alloc]; exact hj)]
    simp only [wires, this, Nat.zero_add]
  · rw [List.append_assoc, ← after_cnt, show (u + sz b.reqs).t = u.t + b.reqs.length by simp [Cur.add_def, sz_t]]; exact e
  · simp [Cur.add_def, sz_t, h1, length_alloc]
  · simp [Cur.add_def, pc_append, pc_alloc, h2]
  · rw [← after_cnt, show (u + sz b.reqs).t = u.t + b.reqs.length by simp [Cur.add_def, sz_t]]; exact h3
theorem At.append {l m : List (Req F)} (h : At L zp (l ++ m) u w) :
    At L zp l u w ∧ At L zp m (u + sz l) fun j => w (l.length + j) := by
  obtain ⟨pre, post, e, h1, h2, h3⟩ := h
  rw [alloc_append, after_cnt, List.append_assoc] at e
  refine ⟨⟨pre, _, e, h1, h2, fun j hj => h3 j (by simp; omega)⟩, pre ++ alloc u.cnt l, post, by rw [e]; simp, ?_, ?_, fun j hj => ?_⟩
  · simp [Cur.add_def, sz_t, h1, length_alloc]
  · simp [Cur.add_def, pc_append, pc_alloc, h2]
  · refine (h3 (l.length + j) (by simp; omega)).trans ?_
    simp [Cur.add_def, sz_t, Nat.add_assoc]
theorem At.both {a : Rnd F α} {b : Rnd F β} (h : At L zp (a.both b).reqs u w) :
    At L zp a.reqs u w ∧ At L zp b.reqs (u + sz a.reqs) fun j => w (a.reqs.length + j) := At.append h
theorem both_k (a : Rnd F α) (b : Rnd F β) (w : Nat → A F) : (a.both b).k w = (a.k w, b.k fun j => w (a.reqs.length + j)) := rfl
theorem At.forN [Inhabited α] {n : Nat} {f : Nat → Rnd F α} (h : At L zp (forN n f).reqs u w) {i : Nat} (hi : i < n) :
    ∃ w', At L zp (f i).reqs (u + sz (forN i f).reqs) w' ∧ (forN n f).k w i = (f i).k w' := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := At.both (a := Pg.forN n f) (b := f n) h
    by_cases e : i = n
    · subst e; exact ⟨_, a.2, if_pos rfl⟩
    · obtain ⟨w', h1, h2⟩ := ih a.1 (by omega)
      exact ⟨w', h1, (if_neg e).trans h2⟩
theorem sz_forN [Inhabited α] {n : Nat} {f : Nat → Rnd F α} {a : Cur} (h : ∀ i, i < n → sz (f i).reqs = a) :
    sz (forN n f).reqs = a.mul n := by
  induction n with
  | zero => simp [forN, Rnd.pure, sz, szS, Cur.mul]
  | succ n ih =>
    show sz (_ ++ _) = _
    rw [sz_append, ih fun i hi => h i (by omega), h n (by omega)]
    simp [Cur.add_def, Cur.mul, Nat.succ_mul]
theorem sz_forN_w [Inhabited α] {n : Nat} {f : Nat → Rnd F α} {g : Nat → Nat} (h : ∀ i, i < n → sz (f i).reqs = w1 (g i)) :
    sz (forN n f).reqs = w1 ((List.range n).map g).sum := by
  induction n with
  | zero => simp [forN, Rnd.pure, sz, szS, w1]
  | succ n ih =>
    show sz (_ ++ _) = _
    rw [sz_append, ih fun i hi => h i (by omega), h n (by omega), List.range_succ]
    simp [Cur.add_def, w1]
/-- Part i of a loop whose parts all have the size a. -/
theorem At.forU [Inhabited α] {n : Nat} {f : Nat → Rnd F α} {a : Cur} (h : At L zp (Pg.forN n f).reqs u w)
    (ha : ∀ i, i < n → sz (f i).reqs = a) {i : Nat} (hi : i < n) :
    ∃ w', At L zp (f i).reqs (u + a.mul i) w' ∧ (Pg.forN n f).k w i = (f i).k w' := by
  have := h.forN hi
  rwa [sz_forN fun j hj => ha j (by omega)] at this
theorem sz_mul (k : Kind) (ps : List (A F × A F)) (l : A F) : sz (mul k ps l).reqs =
    ⟨1, ps.length, if k = .W then 1 else 0, if k = .O then 1 else 0, if k = .X then 1 else 0⟩ := by
  cases k <;> simp [mul, sz, szS, Req.sh]
theorem sz_times (x y : A F) : sz (times x y).reqs = w1 1 := sz_mul ..
theorem sz_reveal (ps : List (A F × A F)) (l : A F) : sz (reveal ps l).reqs = ⟨1, ps.length, 0, 0, 0⟩ := by
  simp [reveal, sz, szS, Req.sh]

theorem At.one {r : Req F} (h : At L zp [r] u w) : ∃ e : Ent F, e.gate = r.gate ∧ e.mask = r.kind.map (fun k => (k, u.cnt k)) ∧
    L[u.t]? = some e ∧ w 0 = e.wire (zp u.t) ∧ ∀ q, q < r.gate.prods.length →
      PV L σ (u.p + q) = ((r.gate.prods.getD q default).1.eval σ, (r.gate.prods.getD q default).2.eval σ) := by
  obtain ⟨pre, post, e, h1, h2, h3⟩ := h
  obtain ⟨x, e1, e2, e3⟩ : ∃ x : Ent F, alloc u.cnt [r] = [x] ∧ x.gate = r.gate ∧ x.mask = r.kind.map fun k => (k, u.cnt k) := by
    obtain ⟨g, kd⟩ := r
    cases kd <;> exact ⟨_, rfl, rfl, rfl⟩
  have g : L[u.t]? = some x := by rw [e, e1, List.getElem?_append_right (by omega), h1]; simp
  refine ⟨x, e2, e3, g, ?_, fun q hq => ?_⟩
  · rw [h3 0 (by simp)]; simp only [wires, Nat.add_zero, g, Nat.zero_add]
  · have l := length_pvs pre σ
    simp only [PV, e, e1, pvs, List.flatMap_append, List.getD_eq_getElem?_getD] at l ⊢
    rw [List.getElem?_append_right (by omega), l, h2, Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [e2, hq])]
    simp [e2, hq]
/-- One relation under a mask, and one without. -/
theorem At.mul {k : Kind} {ps : List (A F × A F)} {l : A F} (h : At L zp (mul k ps l).reqs u w) (σ : Pl → F) :
    LV L σ u.t = l.eval σ - σ (.msk k (u.cnt k)) ∧ ((mul k ps l).k w).eval σ = σ (.msk k (u.cnt k)) + zp u.t ∧
    ∀ q, q < ps.length → PV L σ (u.p + q) = ((ps.getD q default).1.eval σ, (ps.getD q default).2.eval σ) := by
  obtain ⟨⟨g, m⟩, e1, e2, e3, e4, e5⟩ := At.one (σ := σ) h
  cases e1; cases e2
  refine ⟨?_, ?_, e5⟩
  · simp only [LV, e3, Ent.rel, Option.map_some, eval_add, eval_smul, eval_var]; grind
  · show (w 0).eval σ = _
    simp only [e4, Ent.wire, Option.map_some, eval_add, eval_var, eval_cst]
theorem At.reveal {ps : List (A F × A F)} {l : A F} (h : At L zp (reveal ps l).reqs u w) (σ : Pl → F) :
    LV L σ u.t = l.eval σ ∧ (reveal ps l).k w = zp u.t ∧
    ∀ q, q < ps.length → PV L σ (u.p + q) = ((ps.getD q default).1.eval σ, (ps.getD q default).2.eval σ) := by
  obtain ⟨⟨g, m⟩, e1, e2, e3, e4, e5⟩ := At.one (σ := σ) h
  cases e1; cases e2
  refine ⟨by simp only [LV, e3, Ent.rel, Option.map_none], ?_, e5⟩
  show (w 0).c = _
  rw [e4]; rfl
theorem At.times {x y : A F} (h : At L zp (times x y).reqs u w) (σ : Pl → F) :
    LV L σ u.t = - σ (.msk .W u.w) ∧ ((times x y).k w).eval σ = σ (.msk .W u.w) + zp u.t ∧ PV L σ u.p = (x.eval σ, y.eval σ) := by
  obtain ⟨a, b, c⟩ := At.mul h σ
  exact ⟨by rw [a, eval_cst]; show _ - σ (.msk .W u.w) = _; grind, b, c 0 (by simp)⟩
/-- The n relations from u on are products under the next working masks, with no linear part. -/
def Run (L : List (Ent F)) (σ : Pl → F) (u : Cur) (n : Nat) : Prop := ∀ j, j < n → LV L σ (u.t + j) = - σ (.msk .W (u.w + j))
/-- Runs of m relations that follow each other. -/
theorem Run.blocks {n m : Nat} (h : ∀ i, i < n → Run L σ (u + (w1 m).mul i) m) : Run L σ u (n * m) := fun j hj => by
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hj
  have := h (j / m) ((Nat.div_lt_iff_lt_mul hm).2 hj) (j % m) (Nat.mod_lt _ hm)
  simp only [Cur.add_def, Cur.mul, w1, Nat.add_assoc, Nat.div_add_mod'] at this
  exact this
theorem Run.append {n m : Nat} (h : Run L σ u n) (h' : Run L σ (u + w1 n) m) : Run L σ u (n + m) := fun j hj => by
  by_cases c : j < n
  · exact h j c
  · have := h' (j - n) (by omega)
    simp only [Cur.add_def, w1, Nat.add_assoc, show n + (j - n) = j by omega] at this
    exact this
end Threshold.Moulin.Val
